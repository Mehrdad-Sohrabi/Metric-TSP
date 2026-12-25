import Reservations.RestoreGeometry

/-!
# The stopping inequality and the restored volume of one tail cell

Fix a positive restoration of a portion with original tail cell `U` at the
wall row `X = (W, W ∪ D)`, and put `B = W \ U`. Every initial contribution
from `B` to the complement of `U ∪ B` is present in the row, except the
portions lost by reclassification. Those have tail cells strictly larger
than `U`, so the ordered scan has already exhausted them. This is the
`floor` input of `Heads.Scan.discarded`, which then bounds the volume
restored from `U`.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)]
   (A : PrimaryFlow F x c s) (D : Diagram F H)

omit [DecidableEq I] in
/-- A positive label portion enters every test whose inner set contains its head
and whose outer set misses its tail. -/
theorem enters_of {q : P} (X : Test (V q)) {l : LabelPart n I} (pos : 0 < A.weight l)
    (hh : l.2.1 ∈ H.expand X.inside) (ht : l.2.2 ∉ H.expand X.outside) :
    Test.coeff (F.arcs H q (A.column l)) X = 1 := by
  obtain ⟨hs,he⟩ := A.column_eq pos
  simp only [arcs,Cells.arcs,hs,Scope.counts,↓reduceIte,he]
  rw [H.local_coeff]
  simp [Test.coeff,hh,ht]

omit [∀ q, DecidableEq (V q)] in
theorem contribution_mono (f : Flow n) (g : Dir I → Flow n) (ex : Finset (Dir I))
    (hf : ∀ h t, 0 ≤ f h t) (hg : ∀ d h t, 0 ≤ g d h t)
    {W W' O O' : Finset (Cities n)} (hW : W ⊆ W') (hO : O' ⊆ O) :
    contribution f g ex W O ≤ contribution f g ex W' O' := by
  unfold contribution
  have nn : ∀ h t, 0 ≤ f h t + ∑ i ∈ exᶜ, g i h t :=
    fun h t => add_nonneg (hf h t) (sum_nonneg fun i _ => hg i h t)
  refine (sum_le_sum fun h _ => sum_le_sum_of_subset_of_nonneg (compl_subset_compl.mpr hO)
    fun t _ _ => nn h t).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hW fun h _ _ => sum_nonneg fun t _ => nn h t

omit [∀ q, DecidableEq (V q)] in
/-- The portions owned by a node that run from `W` to the complement of `O` are
lost portions of any row whose inner set contains `W` and whose outer set lies in `O`. -/
theorem lost_le {q : P} (X : Test (V q)) {W O : Finset (Cities n)}
    (hW : W ⊆ H.expand X.inside) (hO : H.expand X.outside ⊆ O) :
    lost A.a (F.owned q) W O ≤
      ∑ l ∈ (A.losses H X).filter (fun l => l.2.1 ∈ W ∧ l.2.2 ∉ O), A.weight l := by
  set L := (A.losses H X).filter (fun l => l.2.1 ∈ W ∧ l.2.2 ∉ O)
  let g : Dir I → Cities n → Cities n → ℝ := fun d h t => if (d,(h,t)) ∈ L then A.a d h t else 0
  have gnn : ∀ d h t, 0 ≤ g d h t := by
    intro d h t
    unfold g
    split_ifs
    · exact A.nn d h t
    · exact le_rfl
  have rhs : (∑ l ∈ L, A.weight l) = ∑ h, ∑ t, ∑ d, g d h t := by
    calc (∑ l ∈ L, A.weight l) = ∑ l, if l ∈ L then A.weight l else 0 := by
          rw [sum_ite_mem,univ_inter]
      _ = ∑ d, ∑ h, ∑ t, g d h t := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun d _ => ?_
          rw [Fintype.sum_prod_type]
          rfl
      _ = ∑ h, ∑ d, ∑ t, g d h t := sum_comm
      _ = ∑ h, ∑ t, ∑ d, g d h t := sum_congr rfl fun h _ => sum_comm
  rw [rhs]
  unfold lost
  have key : ∀ h ∈ W, ∀ t ∈ Oᶜ, (∑ d ∈ F.owned q, A.a d h t) ≤ ∑ d, g d h t := by
    intro h hh t ht
    refine (sum_le_sum fun d hd => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ => gnn d h t)
    rcases (A.nn d h t).eq_or_lt with z|pos
    · rw [← z]
      exact gnn d h t
    · have mem : (d,(h,t)) ∈ L := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pos,hd,hW hh,?_⟩,hh,
          mem_compl.mp ht⟩
        exact fun h' => mem_compl.mp ht (hO h')
      change A.a d h t ≤ if (d,(h,t)) ∈ L then A.a d h t else 0
      rw [ite_eq_left mem]
  calc (∑ h ∈ W, ∑ t ∈ Oᶜ, ∑ d ∈ F.owned q, A.a d h t)
      ≤ ∑ h ∈ W, ∑ t ∈ Oᶜ, ∑ d, g d h t :=
        sum_le_sum fun h hh => sum_le_sum fun t ht => key h hh t ht
    _ ≤ ∑ h ∈ W, ∑ t, ∑ d, g d h t :=
        sum_le_sum fun h _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun t _ _ => sum_nonneg fun d _ => gnn d h t
    _ ≤ ∑ h, ∑ t, ∑ d, g d h t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun h _ _ => sum_nonneg fun t _ => sum_nonneg fun d _ => gnn d h t

namespace Program
variable {A} {S} {z : ℝ} {y : Rows S ⊕ Dir I → ℝ} [Fintype C] (Q : A.Program H S z y)

/-- The restoration tokens whose original tail cell is `U`. -/
def group (U : Finset (Cities n)) : Token n I C → Prop
  | .inl l => D.tail l.1 = U
  | .inr _ => False

variable [Fintype P]

/-- The stopping inequality: at a positive restoration from `U`, the scaled flow from
`B = W \ U` to the complement of `U ∪ B` is covered by the initial row and the
earlier restorations from other cells. -/
theorem floor (vir : D.Virtual) (lam : D.Nested) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    [LinearOrder Q.events] (ord : Q.Ordered D)
    {t : Q.events} {l : LabelPart n I} (hl : t.val.2 = .inl l) (pos : 0 < Q.scan.buy t) :
    factor z * pairSum (splitPoint x F.root) (inner H t.val.1 \ D.tail l.1)
        (D.tail l.1 ∪ (inner H t.val.1 \ D.tail l.1))ᶜ ≤
      Q.scan.initial (Q.scan.row t) +
        Q.scan.through Q.scan.buy t
          (fun b => ¬ group D (D.tail l.1) b ∧ Q.scan.enters (Q.scan.row t) b) := by
  obtain ⟨⟨⟨q,X⟩,b⟩,hy,one,off⟩ := t
  simp only at hl
  subst hl
  have hl : l ∈ A.losses H X.val := off
  have valid : X.val.Valid (D.adj q) := (ok q X.val).mp X.property
  set U := D.tail l.1 with hU
  set B := inner H (⟨q,X⟩ : Rows S) \ U with hB
  have hBin : B ⊆ H.expand X.val.inside := sdiff_subset
  have hOut : H.expand X.val.outside ⊆ U ∪ B := by
    intro v hv
    by_cases hi : v ∈ H.expand X.val.inside
    · by_cases hu : v ∈ U
      · exact mem_union_left _ hu
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hu⟩)
    · exact mem_union_left _ (Set.mem_toFinset.mpr (A.outer_inside D vir valid one hl hv hi))
  have last : Fin.last n ∉ B := fun h =>
    (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below q) (H.expand_sub (hBin h)))
  rw [← incoming_eq x F.root (factor z) last (U ∪ B)]
  have s2 := contribution_after x F.root (factor z) A.a A.vol A.u A.v (F.owned q) B (U ∪ B)
  have s3 : contribution (residual x F.root (factor z) A.a)
      (fun d => finish (A.a d) (A.u d) (A.v d)) (F.owned q) B (U ∪ B) ≤
      (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) := by
    rw [start,booked_test (A.remnant hx hz) A.main]
    exact contribution_mono _ _ _ (residual_nonneg hx F.root (scale hz) A.split)
      (fun d h t => (A.nn d h t).trans (finish_ge _ (A.vol d) _ _ h t)) hBin hOut
  have s4 : (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) ≤
      A.baseRow H S z Q.initial (.inl ⟨q,X⟩) := by
    rw [baseRow,mulVec_add,Pi.add_apply]
    exact le_add_of_nonneg_right (nonneg_row S F H Q.nn _)
  have s5 := A.lost_le X.val hBin hOut
  set L := (A.losses H X.val).filter (fun k => k.2.1 ∈ B ∧ k.2.2 ∉ U ∪ B) with hL
  have s6 : (∑ k ∈ L, A.weight k) ≤
      Q.scan.through Q.scan.buy ⟨(⟨q,X⟩,.inl l),hy,one,off⟩
        (fun b => ¬ group D U b ∧
          Q.scan.enters (Q.scan.row ⟨(⟨q,X⟩,.inl l),hy,one,off⟩) b) := by
    have e := Q.scan.earlier_sum pos (L.map ⟨Sum.inl,Sum.inl_injective⟩)
      (fun b => ¬ group D U b ∧
        Q.scan.enters (Q.scan.row ⟨(⟨q,X⟩,.inl l),hy,one,off⟩) b) ?_
    · rw [sum_map] at e
      exact e
    intro b hb
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hb
    obtain ⟨hkl,hkB,hkU⟩ := mem_filter.mp hk
    have kpos : 0 < A.weight k := (mem_filter.mp hkl).2.1
    have ksup := A.support D (ne_of_gt kpos)
    have kt : k.2.2 ∉ U := fun h => hkU (mem_union_left _ h)
    refine ⟨⟨?_,?_⟩,⟨⟨(⟨q,X⟩,.inl k),hy,one,hkl⟩,?_,rfl,rfl⟩⟩
    · intro hg
      change D.tail k.1 = U at hg
      exact kt (hg ▸ Set.mem_toFinset.mpr ksup.2)
    · exact A.entry H X.val hkl
    · have sub : D.tail l.1 ⊂ D.tail k.1 := by
        rcases A.tails_nested D vir lam valid one hl hkl with h|h
        · exact ⟨Set.toFinset_subset_toFinset.mpr h,
            fun h' => kt (h' (Set.mem_toFinset.mpr ksup.2))⟩
        · exact absurd (h ksup.2) (fun h' => kt (Set.mem_toFinset.mpr h'))
      exact ord.labels ⟨(⟨q,X⟩,.inl k),hy,one,hkl⟩ ⟨(⟨q,X⟩,.inl l),hy,one,off⟩ rfl sub
  change _ ≤ A.baseRow H S z Q.initial (.inl ⟨q,X⟩) + _
  linarith only [s2,s3,s4,s5,s6]

omit [DecidableEq I] [∀ q, DecidableEq (V q)] [Fintype C] [Fintype P] in
theorem head_out {l : LabelPart n I} (pos : 0 < A.weight l) : l.2.1 ∉ D.tail l.1 := by
  intro h
  have hd := (A.support D (ne_of_gt pos)).1
  exact Set.disjoint_left.mp (D.sides l.1.1 l.1.2) (D.contained _ _ _ hd) (Set.mem_toFinset.mp h)

/-- The head of a restoration token outside its tail cell, with the twin as default. -/
def headOut (U : Finset (Cities n)) (twin : Heads.Outside U) : Token n I C → Heads.Outside U
  | .inl l => if h : l.2.1 ∈ Uᶜ then ⟨l.2.1,h⟩ else twin
  | .inr _ => twin

/-- The cities of an inner set outside the tail cell. -/
def shore (U : Finset (Cities n)) (t : Q.events) : Finset (Heads.Outside U) :=
  univ.filter fun v => v.val ∈ inner H t.val.1

omit [Fintype P] in
theorem ground_shore (U : Finset (Cities n)) (t : Q.events) :
    Heads.ground U (Q.shore U t) = inner H t.val.1 \ U := by
  ext v
  rw [Heads.ground_mem,mem_sdiff]
  constructor
  · rintro ⟨hv,hm⟩
    exact ⟨(mem_filter.mp hm).2,mem_compl.mp hv⟩
  · rintro ⟨hi,hu⟩
    exact ⟨mem_compl.mpr hu,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

omit [Fintype P] in
theorem ground_rest (U : Finset (Cities n)) (t : Q.events) :
    Heads.ground U (Q.shore U t)ᶜ = (U ∪ (inner H t.val.1 \ U))ᶜ := by
  ext v
  rw [Heads.ground_mem]
  constructor
  · rintro ⟨hv,hm⟩
    rw [mem_compl,mem_union,mem_sdiff]
    intro h
    rcases h with h|h
    · exact mem_compl.mp hv h
    · exact mem_compl.mp hm (mem_filter.mpr ⟨mem_univ _,h.1⟩)
  · intro h
    rw [mem_compl,mem_union,mem_sdiff] at h
    exact ⟨mem_compl.mpr fun hu => h (.inl hu),
      mem_compl.mpr fun hm => h (.inr ⟨(mem_filter.mp hm).2,fun hu => h (.inl hu)⟩)⟩

/-- The volume restored from one original tail cell `U`: at most `e(U)/2`, and at most
`(e(U)-η)₊/(2-η)`, where `e(U)` is the excess of the cut of `U` in the split point. -/
theorem restored_volume (vir : D.Virtual) (lam : D.Nested)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    [LinearOrder Q.events] (ord : Q.Ordered D) (d : Dir I) :
    Q.scan.total Q.scan.buy (group D (D.tail d)) ≤
      min ((cutSum (splitPoint x F.root) (D.tail d) - 2) / 2)
        (max 0 (cutSum (splitPoint x F.root) (D.tail d) - 2 - Retention.eta z) /
          (2 - Retention.eta z)) := by
  set U := D.tail d with hU
  have hUlast : Fin.last n ∉ U := fun h => (D.exterior _).mpr rfl
    ((H.order _ _).mpr (D.below _) (D.within _ _ _ (Set.mem_toFinset.mp h)))
  let twin : Heads.Outside U := ⟨Fin.last n,mem_compl.mpr hUlast⟩
  have he : 0 < Retention.eta z := by rw [Retention.threshold]; linarith [hz.1]
  have he' : Retention.eta z < 2 := by rw [Retention.threshold]; linarith [hz.2]
  have selected : ∀ t, Q.scan.selected (group D U) t →
      ∃ l, t.val.2 = .inl l ∧ D.tail l.1 = U ∧ l ∈ A.losses H t.val.1.snd.val := by
    rintro ⟨⟨r,b⟩,hy,one,off⟩ ⟨hg,_⟩
    cases b with
    | inr j => exact hg.elim
    | inl l => exact ⟨l,rfl,hg,off⟩
  have headv : ∀ l, D.tail l.1 = U → 0 < A.weight l →
      (headOut (C := C) U twin (.inl l)).val = l.2.1 := by
    intro l hl pos
    have h : l.2.1 ∈ Uᶜ := mem_compl.mpr (hl ▸ head_out D pos)
    simp only [headOut,dite_eq_left h]
  have lpos : ∀ {r : Rows S} {l}, l ∈ A.losses H r.snd.val → 0 < A.weight l :=
    fun hl => (mem_filter.mp hl).2.1
  refine Heads.Scan.discarded U Q.scan (group D U) (headOut U twin) (Q.shore U)
    (split_feasible hx F.root) (Diagram.tail_ne D d) twin ?_ he.le he' ?_ ?_ ?_
  · intro t h
    have := (mem_filter.mp h).2
    exact (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below _) (H.expand_sub this))
  · intro t ht
    obtain ⟨l,hb,hl,mem⟩ := selected t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (headOut U twin t.val.2).val ∈ inner H t.val.1
    rw [hb,headv l hl (lpos mem)]
    exact (mem_filter.mp mem).2.2.2.1
  · intro t ht u hut hu hm
    obtain ⟨l,hb,hl,mem⟩ := selected t ht
    obtain ⟨k,hk,hkU,kmem⟩ := selected u hu
    have hm' := (mem_filter.mp hm).2
    change (headOut U twin u.val.2).val ∈ inner H t.val.1 at hm'
    rw [hk,headv k hkU (lpos kmem)] at hm'
    have back := back_tail D ok (by convert la) u.2.1 t.2.1 (ord.rows u t hut)
      (mem_filter.mp kmem).2.2.2.1 (mem_filter.mp kmem).2.2.2.2 hm'
    change incidence S (F.arcs H) F.target (.inl t.val.1) (A.label u.val.2) = 1
    rw [hk]
    exact A.enters_of t.val.1.snd.val (lpos kmem) hm' back
  · intro t ht
    obtain ⟨l,hb,hl,mem⟩ := selected t ht
    have f := Q.floor D vir lam ok hx hz ord hb ht.2
    rw [hl] at f
    rw [ground_shore,ground_rest]
    have eq : 2 / (2 - Retention.eta z) = factor z := by
      unfold factor
      field_simp
    rw [eq]
    exact f

end Program
end Reservations.Purchase.Offer.PrimaryFlow
