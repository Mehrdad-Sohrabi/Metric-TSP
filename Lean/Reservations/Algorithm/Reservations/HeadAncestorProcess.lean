import Reservations.HeadAncestorBound
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Lemma `head:ancestor` in the downward process

Eligibility now determines a witness at each selected split from failure
of rule (iii), even when the local payment happens to suffice. The nearest
eligible strict ancestor meeting the descendant's inner set is selected by
minimum cardinality, with all cities as the fallback. The two payment
bounds are proved for that same choice.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Witness
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SimpleGraph
open scoped Classical
set_option maxHeartbeats 500000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (R : d.Region)
variable (enable other : RetRule n)
  (pick : (Finset (Fin n) → Prop) → (P : d.Region) →
    Fin P.children.card → Fin P.children.card → Prop) (z : ℝ)

local notation "ℛ" => rule (T := T) hn C L hc hK root enable other pick
local notation "𝕡" => procKeep x root ℛ z
local notation "𝕂" => aboveKeep 𝕡 R.P
local notation "𝔓" => observed (T := T) hn C L hc hK root 𝕡 R
local notation "𝔊" => edgeGraph (C.tree R)
local notation "𝕄" => amount (T := T) hn C L hc hK root 𝕂 R

/-- The process data for an eligible discarded cell. Neither the witness
nor the loss bound is imposed. -/
def qualifies : Prop :=
  root ∉ R.P ∧ ¬ 𝕡 R.P ∧ enable 𝕂 R.P ∧
  ∃ v w, v ≠ w ∧ (𝔓).matrix.large = {v,w} ∧ (𝔓).matrix.Eligible (poleFee R) v w ∧
    ∃ a b, (𝔊).Adj a b ∧ pick 𝕂 R a b ∧
      ((𝔊).deleteEdges {s(a,b)}).Reachable a v ∧ ((𝔊).deleteEdges {s(a,b)}).Reachable b w

local notation "𝔈" => qualifies (T := T) hn C L hc hK root R enable other pick z

/-- Every eligible discarded cell admits an original-city witness. -/
theorem record (hr : root ∉ R.P) (hd : ¬ 𝕡 R.P)
    {v w : Fin R.children.card} (hvw : v ≠ w) (hl : (𝔓).matrix.large = {v,w})
    (el : (𝔓).matrix.Eligible (poleFee R) v w)
    {a b : Fin R.children.card} (hab : (𝔊).Adj a b) (hpick : pick 𝕂 R a b)
    (ha : ((𝔊).deleteEdges {s(a,b)}).Reachable a v)
    (hb : ((𝔊).deleteEdges {s(a,b)}).Reachable b w) :
    ∃ I, admissible (d := d) hn root 𝕡 R.P I ∧ shortfall (x := x) R.P (𝕄 a b) I := by
  have bad := failure (T := T) hn C L hc hK root R enable other pick z hr hd
  have nn : 0 ≤ (𝔓).matrix.e := by
    rw [observed_excess]
    exact sub_nonneg.mpr (Admissible.cut_ge hx R.upper.nonempty hr)
  have hp (u : Fin R.children.card) : u ∈ (𝔓).matrix.large ↔ u = v ∨ u = w := by
    rw [hl]
    simp
  have hf := ((𝔓).matrix.forced_flex hvw (by
      ext u
      simpa only [mem_insert,mem_singleton] using hp u)
      (poleFee R) (fun u _ => poleFee_nn R hx u) nn el ha hb).trans_le ((𝔓).split_le 𝔊 a b)
  rw [observed_excess,observed_flex] at hf
  have existsI : ∃ I, admissible (d := d) hn root 𝕂 R.P I ∧ shortfall (x := x) R.P (𝕄 a b) I := by
    by_contra h
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp hab
    exact bad (.inr (.inr ⟨⟨R,rfl,a,b,he,hne⟩,hpick,hf.le,h⟩))
  obtain ⟨I,hi,hs⟩ := existsI
  refine ⟨I,⟨hi.1,?_,hi.2.2⟩,hs⟩
  intro E hE hlt hkept
  exact hi.2.1 E hE hlt ((aboveKeep_above R.upper.nonempty hlt).mpr hkept)

theorem local_ancestor {D I : Finset (Fin n)} (hD : D ∈ (ofBands d hn).sets)
    (hsub : D ⊆ R.P) (hI : admissible (d := d) hn root 𝕡 D I)
    (he : cutSum x D - 2 ≤ 0.24) (hs : (R.P ∩ I).Nonempty) (hq : 𝔈) :
    pairSum x D (I \ R.P) ≤ 1.5 * (cutSum x I - 2) := by
  obtain ⟨hr,hd,hen,v,w,hvw,hl,el,a,b,hab,hpick,ha,hb⟩ := hq
  obtain ⟨J,hJ,hh⟩ := record (T := T) hn C L hc hK root R enable other pick z
    hr hd hvw hl el hab hpick ha hb
  have bad := failure (T := T) hn C L hc hK root R enable other pick z hr hd
  have no := (𝔓).noSplit 𝔊 (observed_noSplit (T := T) hn C L hc hK root 𝕡 R hr
    (fun h => bad (.inl ⟨hen,h⟩)))
  have hv : v ∈ (𝔓).rem := (𝔓).matrix.large_sub (by rw [hl]; simp)
  have hw : w ∈ (𝔓).rem := (𝔓).matrix.large_sub (by rw [hl]; simp)
  exact ancestor (T := T) hn C L hc hK root 𝕡 R a b hD hsub hI he hs hr hJ hh no hvw hv hw ha hb el

/-- The qualifying strict ancestors meeting I, with all cities adjoined. -/
def candidate (D I A : Finset (Fin n)) : Prop :=
  A = univ ∨ (D ⊂ A ∧ (A ∩ I).Nonempty ∧
    ∃ B : d.Region, B.P = A ∧ qualifies (T := T) hn C L hc hK root B enable other pick z)

local notation "𝔸" => candidate (T := T) hn C L hc hK root enable other pick z

/-- **Ancestor selection and both bounds of Lemma `head:ancestor`.**
Here P is the original parent of D. Every admissible I is allowed. -/
theorem nearest (P : d.Region) {D I : Finset (Fin n)} (hD : D ∈ P.children)
    (hI : admissible (d := d) hn root 𝕡 D I) :
    ∃ A, 𝔸 D I A ∧ (∀ B, 𝔸 D I B → A ⊆ B) ∧ P.P ⊆ A ∧
      pairSum x D (I \ A) ≤ P.outer D ∧
      (cutSum x D - 2 ≤ 0.24 → pairSum x D (I \ A) ≤ 1.5 * (cutSum x I - 2)) := by
  have memD : D ∈ (ofBands d hn).sets := (mem_ofBands d hn).mpr
    (.inl ⟨_,(P.mem_children.mp hD).1⟩)
  have valid (A) (h : 𝔸 D I A) : A ∈ (ofBands d hn).sets ∧ D ⊆ A := by
    rcases h with rfl|⟨hd,_,B,rfl,_⟩
    · exact ⟨(ofBands d hn).top,subset_univ _⟩
    · exact ⟨(mem_ofBands d hn).mpr (.inl ⟨_,B.upper⟩),hd.1⟩
  let F := univ.filter (𝔸 D I)
  have ht : univ ∈ F := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  obtain ⟨A,hA,hmin⟩ := F.exists_min_image Finset.card ⟨univ,ht⟩
  have good := (mem_filter.mp hA).2
  obtain ⟨ha,hda⟩ := valid A good
  have hp : P.P ⊆ A := by
    rcases good with rfl|⟨hlt,_,_⟩
    · exact subset_univ _
    · intro p h
      obtain ⟨U,hu,hp⟩ := P.children_cover h
      exact above_child d hn P hD hu ha hlt hp
  refine ⟨A,good,?_,hp,exterior_parent hx hp,?_⟩
  · intro B hB
    obtain ⟨hb,hdb⟩ := valid B hB
    rcases (ofBands d hn).laminar A ha B hb with h|h|h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmin B (mem_filter.mpr ⟨mem_univ _,hB⟩))).symm.subset
    · obtain ⟨u,hu⟩ := (ofBands d hn).ne D memD
      exact (disjoint_left.mp h (hda hu) (hdb hu)).elim
  · intro he
    rcases good with rfl|⟨hlt,hmeet,B,rfl,hq⟩
    · have nI := Admissible.cut_ge hx hI.1.ne hI.1.root
      have hzero : I \ univ = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ _)
      rw [hzero]
      simp only [pairSum,sum_empty,sum_const_zero]
      linarith only [nI]
    · exact local_ancestor (T := T) hn C L hc hK root B enable other pick z
        memD hlt.1 hI he hmeet hq

end Reservations.Laminar.HeadTripod.Witness
