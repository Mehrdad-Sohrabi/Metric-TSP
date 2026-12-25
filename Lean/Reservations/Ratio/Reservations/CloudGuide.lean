import Reservations.WallSwitchMean

/-! # No switch charge for the canonical pair schedule

Locations carrying positive remaining mass are preferred. Both
maximizations have exactly the same maximizers whenever the reference
child still carries positive mass. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadT1
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (root : Fin n)

private theorem same_winners {ι : Type} {p q : ι → Prop} (a : ∃ i, p i) (b : ∃ i, q i)
    (e : ∀ i, p i ↔ q i) : a.choose = b.choose := by
  have eq : p = q := funext fun i => propext (e i)
  subst q
  rfl

local notation "F" => ofBands d hn

theorem has_remaining_child (A : (F).Node) (h : ((F).children A).Nonempty) :
    ∃ B ∈ (F).children A, B.val ∉ L.removals := by
  obtain ⟨U,hU⟩ := h
  by_cases removed : U.val ∈ L.removals
  swap
  · exact ⟨U,hU,removed⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp removed
  let P := L.site i
  obtain ⟨U',hU',e⟩ := region_node_child hn P (L.removal_parent i hi)
  have same : U' = U := Subtype.ext e
  subst U'
  have parent := (F).parent_unique hU hU'
  obtain ⟨V,hv⟩ := (L.localPlan P).final_nonempty
  have hV := (L.localPlan P).final_sub hv
  obtain ⟨B,hB,hvB⟩ := region_node_child hn P hV
  rw [parent]
  exact ⟨B,hB,hvB.symm ▸ ((L.final_iff_not_removed hV).mp hv)⟩

theorem same_positive (A : (F).Node) (m : Piece n → ℝ)
    (nn : ∀ U, 0 ≤ m U) (w : Piece n → ℝ)
    (eq : ∀ U, w U = if U ∈ omittedChildren d then -1 else m U)
    (present : ∀ h : ((F).children A).Nonempty,
      ∃ B ∈ (F).children A, B.val ∉ omittedChildren d)
    (positive : 0 < m ((F).freeNext w A).val) :
    (F).freeNext w A = (F).freeNext (guide d m) A := by
  by_cases h : ((F).children A).Nonempty
  swap
  · simp [Family.freeNext,h]
  let V := (F).freeNext w A
  obtain ⟨B,hB,hb⟩ := present h
  have hv : V ∈ (F).children A := Family.freeNext_child h
  have best : ∀ i ∈ (F).children A, w i.val ≤ w V.val := Family.freeNext_max h
  have pos : 0 < m V.val := positive
  have kept : V.val ∉ omittedChildren d := by
    intro he
    have h₁ := best B hB
    rw [eq,eq,ite_eq_right hb,ite_eq_left he] at h₁
    linarith only [h₁,nn B.val]
  have wp : 0 < w V.val := by rw [eq,ite_eq_right kept]; exact pos
  have gp : 1 < guide d m V.val := by
    rw [guide,ite_eq_left pos,ite_eq_right kept]
    linarith only [pos]
  have compare (i j : (F).Node) (hi : 0 < w i.val ∨ 1 < guide d m i.val) :
      w j.val ≤ w i.val ↔ guide d m j.val ≤ guide d m i.val := by
    simp only [eq,guide] at hi ⊢
    split_ifs at hi ⊢ <;> rcases hi with a|a <;> constructor <;> intro <;> linarith
  rw [Family.freeNext,Family.freeNext,dite_eq_left h,dite_eq_left h]
  apply same_winners
  intro i
  constructor
  · rintro ⟨hi,win⟩
    exact ⟨hi,fun j hj => (compare i j (.inl (wp.trans_le (win _ hv)))).mp (win _ hj)⟩
  · rintro ⟨hi,win⟩
    exact ⟨hi,fun j hj => (compare i j (.inr (gp.trans_le (win _ hv)))).mpr (win _ hj)⟩

local notation "S" => Bands.Schedules.make d hx
local notation "E" => everyEdge d hx
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "W" => siteWeights C (S) hc ht (T:=T) root

theorem no_switch (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) :
    switchUnit hn C (S) hc ht (T:=T) root j b k = 0 := by
  rw [switchUnit]
  split
  swap
  · rfl
  rename_i hs
  obtain ⟨_,prior,different⟩ := hs
  rw [switchCap]
  apply mul_eq_zero.mpr
  right
  apply le_antisymm _ (shares_nn C (E) hc ht root j b _)
  by_contra! pos
  have eq : omittedChildren d = (S).removals := by rw [omittedChildren,dite_eq_left hx]
  have he := prior k le_rfl
  let A := cellOf hn C (W) j b k
  unfold cellOf at pos
  rw [Family.freeSeq_succ] at pos
  have win := same_positive hn A (M j b) (shares_nn C (E) hc ht root j b)
    (W j b) (fun U => by rw [eq]; rfl)
    (fun h => by rw [eq]; exact has_remaining_child hn (S) A h) pos
  apply different
  unfold cellOf at he ⊢
  rw [Family.freeSeq_succ,Family.freeSeq_succ,← he]
  exact win

theorem switch_free : switchMean hn C (S) hc ht (T:=T) root = 0 := by
  simp [switchMean,switchSum,no_switch]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.switch_free
