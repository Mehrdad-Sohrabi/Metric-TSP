import RecursiveTSP.Pricing
noncomputable section
namespace Reservations.Cover
open Finset

/-! ## Uncrossing the positive wall and full tests at a fixed node

The height of a test is the sum of the cardinalities of its two sets.
The directed entering coefficient is submodular. If the union becomes
a full test, its demand is two and the intersection is dropped.
-/

section Uncrossing

variable {D : Type} [DecidableEq D] [Fintype D]

structure Test (D : Type) where
  inside : Finset D
  outside : Finset D
deriving DecidableEq, Fintype

namespace Test

def Below (X Y : Test D) : Prop := X.inside ⊆ Y.inside ∧ X.outside ⊆ Y.outside

def meet (X Y : Test D) : Test D := ⟨X.inside ∩ Y.inside, X.outside ∩ Y.outside⟩
def join (X Y : Test D) : Test D := ⟨X.inside ∪ Y.inside, X.outside ∪ Y.outside⟩

def wallSize (X : Test D) := X.outside.card - X.inside.card
def size (X : Test D) : ℕ := X.inside.card + X.outside.card
def demand (X : Test D) : ℝ := 2 - (X.wallSize : ℝ)
def potential (X : Test D) : ℝ := X.demand * (X.size : ℝ)^2

structure Closed (adj : D → D → Prop) (X : Test D) : Prop where
  nonempty : X.inside.Nonempty
  sub : X.inside ⊆ X.outside
  near : ∀ d ∈ X.inside, ∀ e, adj d e → e ∈ X.outside

def Valid (adj : D → D → Prop) (X : Test D) : Prop :=
  X.Closed adj ∧ X.wallSize ≤ 1

variable {adj : D → D → Prop} {X Y : Test D}

omit [Fintype D] in
theorem closed_meet (a : X.Closed adj) (b : Y.Closed adj)
    (h : (X.inside ∩ Y.inside).Nonempty) : (X.meet Y).Closed adj := by
  refine ⟨h, fun _ hd => ?_, fun d hd e he => ?_⟩
  · obtain ⟨hl, hr⟩ := mem_inter.mp hd
    exact mem_inter.mpr ⟨a.sub hl, b.sub hr⟩
  · obtain ⟨hl, hr⟩ := mem_inter.mp hd
    exact mem_inter.mpr ⟨a.near d hl e he, b.near d hr e he⟩

omit [Fintype D] in
theorem closed_join (a : X.Closed adj) (b : Y.Closed adj) : (X.join Y).Closed adj := by
  refine ⟨a.nonempty.mono subset_union_left, fun _ hd => ?_, fun d hd e he => ?_⟩
  · exact mem_union.mpr ((mem_union.mp hd).imp (fun h => a.sub h) (fun h => b.sub h))
  · exact mem_union.mpr ((mem_union.mp hd).imp
      (fun h => a.near d h e he) (fun h => b.near d h e he))

omit [Fintype D] in
theorem wall_add (a : X.Closed adj) (b : Y.Closed adj)
    (h : (X.inside ∩ Y.inside).Nonempty) :
    (X.meet Y).wallSize + (X.join Y).wallSize = X.wallSize + Y.wallSize := by
  have hm := card_le_card (closed_meet a b h).sub
  have hj := card_le_card (closed_join a b).sub
  have ha := card_le_card a.sub
  have hb := card_le_card b.sub
  have hi := card_union_add_card_inter X.inside Y.inside
  have ho := card_union_add_card_inter X.outside Y.outside
  simp only [wallSize, meet, join] at hm hj ⊢
  omega

omit [Fintype D] in
theorem size_add (X Y : Test D) :
    (X.meet Y).size + (X.join Y).size = X.size + Y.size := by
  have hi := card_union_add_card_inter X.inside Y.inside
  have ho := card_union_add_card_inter X.outside Y.outside
  simp only [size, meet, join]
  omega

omit [Fintype D] in
theorem size_strict (h : ¬Y.Below X) : X.size < (X.join Y).size := by
  have hi := card_le_card (subset_union_left (s₁ := X.inside) (s₂ := Y.inside))
  have ho := card_le_card (subset_union_left (s₁ := X.outside) (s₂ := Y.outside))
  by_contra bad
  apply h
  simp only [size, join] at bad
  have ei : X.inside = X.inside ∪ Y.inside :=
    eq_of_subset_of_card_le subset_union_left (by omega)
  have eo : X.outside = X.outside ∪ Y.outside :=
    eq_of_subset_of_card_le subset_union_left (by omega)
  exact ⟨ei.symm ▸ (subset_union_right : Y.inside ⊆ X.inside ∪ Y.inside),
    eo.symm ▸ (subset_union_right : Y.outside ⊆ X.outside ∪ Y.outside)⟩

omit [Fintype D] [DecidableEq D] in
theorem full_of_zero (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (a : X.Closed adj) (h : X.wallSize = 0) : ∀ d, d ∈ X.inside := by
  have eq : X.inside = X.outside := eq_of_subset_of_card_le a.sub (Nat.sub_eq_zero_iff_le.mp h)
  obtain ⟨v, hv⟩ := a.nonempty
  intro d
  induction conn v d with
  | refl => exact hv
  | @tail u w _ edge ih => exact eq.symm ▸ a.near u ih w edge

omit [Fintype D] [DecidableEq D] in
theorem strict_wall (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (a : X.Closed adj) (h : ¬ Y.Below X) : 0 < X.wallSize := by
  by_contra! hz
  have hall := full_of_zero conn a (Nat.eq_zero_of_le_zero hz)
  exact h ⟨fun d _ => hall d, fun d _ => a.sub (hall d)⟩

/-- An exterior tail cannot belong to the outer set. A missing arc means
that the column is excluded from all tests at this node. -/
def coeff (arc : Option (D × Option D)) (X : Test D) : ℝ :=
  match arc with
  | none => 0
  | some (d, none) => if d ∈ X.inside then 1 else 0
  | some (d, some e) => if d ∈ X.inside ∧ e ∉ X.outside then 1 else 0

omit [Fintype D] in
theorem coeff_pos (arc : Option (D × Option D)) (X : Test D) : 0 ≤ coeff arc X := by
  rcases arc with _ | ⟨d, _ | e⟩
  · exact le_rfl
  · exact ite_nonneg (by norm_num) le_rfl
  · exact ite_nonneg (by norm_num) le_rfl

omit [Fintype D] in
theorem submodular (arc : Option (D × Option D)) (X Y : Test D) :
    coeff arc (X.join Y) + coeff arc (X.meet Y) ≤ coeff arc X + coeff arc Y := by
  rcases arc with _ | ⟨d, _ | e⟩
  · simp [coeff]
  · by_cases ha : d ∈ X.inside <;> by_cases hb : d ∈ Y.inside <;>
      norm_num [coeff, meet, join, ha, hb]
  · by_cases ha : d ∈ X.inside <;> by_cases hb : d ∈ Y.inside <;>
      by_cases hc : e ∈ X.outside <;> by_cases hd : e ∈ Y.outside <;>
      norm_num [coeff, meet, join, ha, hb, hc, hd]

def after (X Y : Test D) (f : Test D → ℝ) :=
  f (X.join Y) + if (X.join Y).wallSize = 0 then 0 else f (X.meet Y)

omit [Fintype D] in
theorem coeff_after (arc : Option (D × Option D)) (X Y : Test D) :
    X.after Y (coeff arc) ≤ coeff arc X + coeff arc Y := by
  refine le_trans ?_ (submodular arc X Y)
  unfold after
  apply add_le_add_right
  split
  · exact coeff_pos _ _
  · exact le_rfl

structure Crossing (adj : D → D → Prop) (X Y : Test D) : Prop where
  vx : X.Valid adj
  vy : Y.Valid adj
  overlap : (X.inside ∩ Y.inside).Nonempty
  xy : ¬X.Below Y
  yx : ¬Y.Below X

omit [Fintype D] in
theorem Crossing.walls (h : Crossing adj X Y)
    (conn : ∀ d e, Relation.ReflTransGen adj d e) :
    X.wallSize = 1 ∧ Y.wallSize = 1 ∧ (X.join Y).Valid adj ∧
    ((X.join Y).wallSize = 0 ∨
      ((X.join Y).wallSize = 1 ∧ (X.meet Y).wallSize = 1 ∧ (X.meet Y).Valid adj)) := by
  have hx := strict_wall conn h.vx.1 h.yx
  have hy := strict_wall conn h.vy.1 h.xy
  have hx' := h.vx.2
  have hy' := h.vy.2
  have hm := closed_meet h.vx.1 h.vy.1 h.overlap
  have hj := closed_join h.vx.1 h.vy.1
  have hsum := wall_add h.vx.1 h.vy.1 h.overlap
  have hs : 0 < (X.meet Y).wallSize := by
    apply strict_wall (Y := Y) conn hm
    intro hsub
    exact h.yx ⟨hsub.1.trans inter_subset_left, hsub.2.trans inter_subset_left⟩
  refine ⟨by omega, by omega, ⟨hj, by omega⟩, ?_⟩
  by_cases hz : (X.join Y).wallSize = 0
  · exact .inl hz
  exact .inr ⟨by omega, by omega, hm, by omega⟩

omit [Fintype D] in
theorem Crossing.improves (h : Crossing adj X Y)
    (conn : ∀ d e, Relation.ReflTransGen adj d e) :
    X.after Y demand = X.demand + Y.demand ∧
      X.potential + Y.potential < X.after Y potential := by
  have hx : (X.size : ℝ) < (X.join Y).size := by exact_mod_cast size_strict h.yx
  have hy : (Y.size : ℝ) < (X.join Y).size := by
    have h' := size_strict h.xy
    simpa only [join, union_comm, Nat.cast_lt] using h'
  have hsum : ((X.meet Y).size : ℝ) + (X.join Y).size = X.size + (Y.size : ℝ) := by
    exact_mod_cast size_add X Y
  obtain ⟨ha, hb, _, hcase⟩ := h.walls conn
  rcases hcase with hz | ⟨hj, hm, _⟩
  · norm_num [after, potential, demand, ha, hb, hz]
    have h1 := pow_lt_pow_left₀ hx (Nat.cast_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    have h2 := pow_lt_pow_left₀ hy (Nat.cast_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    linarith only [h1, h2]
  · norm_num [after, potential, demand, ha, hb, hj, hm]
    have h1 := mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
    rw [show ((X.meet Y).size : ℝ) = X.size + (Y.size : ℝ) - (X.join Y).size
      from eq_sub_of_add_eq hsum]
    linarith only [h1]

def pair (z f : Test D → ℝ) := ∑ A, z A * f A

def bump (X : Test D) (a : ℝ) (A : Test D) := if X = A then a else 0

def transfer (X Y : Test D) (z : Test D → ℝ) (a : ℝ) (A : Test D) :=
  z A - X.bump a A - Y.bump a A + (X.join Y).bump a A +
    (X.meet Y).bump (if (X.join Y).wallSize = 0 then 0 else a) A

def Supported (adj : D → D → Prop) (z : Test D → ℝ) :=
  ∀ A, 0 ≤ z A ∧ (¬ A.Valid adj → z A = 0)

theorem pair_transfer (X Y : Test D) (z : Test D → ℝ) (a : ℝ) (f : Test D → ℝ) :
    pair (X.transfer Y z a) f = pair z f +
      a * (X.after Y f - (f X + f Y)) := by
  simp only [pair, transfer, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  simp [bump, ite_mul, after]
  split <;> ring

omit [Fintype D] in
theorem Crossing.supported (h : Crossing adj X Y)
    (conn : ∀ d e, Relation.ReflTransGen adj d e) {z : Test D → ℝ}
    (hz : Supported adj z) {a : ℝ} (ha : 0 ≤ a) (haX : a ≤ z X) (haY : a ≤ z Y) :
    Supported adj (X.transfer Y z a) := by
  have hj := (h.walls conn).2.2.1
  have hm := (h.walls conn).2.2.2
  have hne : X ≠ Y := by
    rintro rfl
    exact h.xy ⟨Subset.rfl, Subset.rfl⟩
  intro A
  constructor
  · have h0 : 0 ≤ z A - X.bump a A - Y.bump a A := by
      by_cases hX : X = A
      · subst A
        simpa [bump, Ne.symm hne] using sub_nonneg.mpr haX
      by_cases hY : Y = A
      · subst A
        simpa [bump, hne] using sub_nonneg.mpr haY
      simpa [bump, hX, hY] using (hz A).1
    exact add_nonneg (add_nonneg h0 (ite_nonneg ha le_rfl))
      (ite_nonneg (ite_nonneg le_rfl ha) le_rfl)
  · intro hbad
    have hX : X ≠ A := fun eq => hbad (eq ▸ h.vx)
    have hY : Y ≠ A := fun eq => hbad (eq ▸ h.vy)
    have hJ : X.join Y ≠ A := fun eq => hbad (eq ▸ hj)
    rcases hm with hw | ⟨_, _, hv⟩
    · simp [transfer, bump, (hz A).2 hbad, hX, hY, hJ, hw]
    have hM : X.meet Y ≠ A := fun eq => hbad (eq ▸ hv)
    simp [transfer, bump, (hz A).2 hbad, hX, hY, hJ, hM]

/-- Only the potential maximum among objective-preserving changes at this
one retained node is needed. Every nonnegative dual packing that maximizes
the manuscript's potential on its optimal face has this property. -/
def LocallyMaximal (adj : D → D → Prop) (z : Test D → ℝ) : Prop :=
  ∀ z', Supported adj z' →
    (∀ arc, pair z' (coeff arc) ≤ pair z (coeff arc)) →
    pair z' demand = pair z demand → pair z' potential ≤ pair z potential

/-- Positive tests with intersecting inner sets must be comparable.
This proves the local uncrossing step, including the demand-two case. -/
theorem laminar (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (z : Test D → ℝ) (hz : Supported adj z) (opt : LocallyMaximal adj z)
    (hx : 0 < z X) (hy : 0 < z Y) (inter : (X.inside ∩ Y.inside).Nonempty) :
    X.Below Y ∨ Y.Below X := by
  classical
  by_contra hn
  have vx : X.Valid adj := by
    by_contra h
    exact hx.ne' ((hz X).2 h)
  have vy : Y.Valid adj := by
    by_contra h
    exact hy.ne' ((hz Y).2 h)
  have h : Crossing adj X Y :=
    ⟨vx, vy, inter, fun h => hn (.inl h), fun h => hn (.inr h)⟩
  let a := min (z X) (z Y)
  have ha : 0 < a := lt_min hx hy
  have hu := h.supported conn hz ha.le (min_le_left _ _) (min_le_right _ _)
  have hd := h.improves conn
  have hb : pair (X.transfer Y z a) potential ≤ pair z potential := by
    apply opt _ hu
    · intro arc
      rw [pair_transfer]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le
        (sub_nonpos.mpr (coeff_after arc X Y)))
    · rw [pair_transfer, hd.1, sub_self, mul_zero, add_zero]
  rw [pair_transfer] at hb
  exact (lt_add_of_pos_right _ (mul_pos ha (sub_pos.mpr hd.2))).not_ge hb


omit [DecidableEq D] [Fintype D] in
/-- Every nonzero supported coordinate carries demand at least one. -/
theorem term_lower {z : Test D → ℝ} (hz : Supported adj z) (A : Test D) :
    z A ≤ z A * A.demand := by
  by_cases h : A.Valid adj
  · have ha : (A.wallSize : ℝ) ≤ 1 := by exact_mod_cast h.2
    exact le_mul_of_one_le_right (hz A).1 (by unfold demand; linarith)
  rw [(hz A).2 h, zero_mul]

omit [DecidableEq D] in
theorem coord_bound {z : Test D → ℝ} (hz : Supported adj z) (A : Test D) :
    z A ≤ pair z demand := by
  exact (term_lower hz A).trans (single_le_sum
    (fun B _ => (hz B).1.trans (term_lower hz B)) (mem_univ A))

omit [DecidableEq D] in
theorem pair_continuous (f : Test D → ℝ) : Continuous (fun z => pair z f) := by
  unfold pair
  apply continuous_finsetSum
  intro X _
  exact (continuous_apply X).mul continuous_const

/-- Keep the objective and impose the old entering-column loads as caps. -/
def face (adj : D → D → Prop) (z : Test D → ℝ) : Set (Test D → ℝ) :=
  {y | Supported adj y ∧
      (∀ arc, pair y (coeff arc) ≤ pair z (coeff arc)) ∧
      pair y demand = pair z demand}

theorem face_closed (adj : D → D → Prop) (z : Test D → ℝ) : IsClosed (face adj z) := by
  unfold face Supported
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun A => ?_) (IsClosed.inter ?_ ?_)
  · exact (isClosed_le continuous_const (continuous_apply A)).inter
      (isClosed_iInter fun _ => isClosed_eq (continuous_apply A) continuous_const)
  · exact isClosed_iInter fun a => isClosed_le (pair_continuous (coeff a)) continuous_const
  · exact isClosed_eq (pair_continuous demand) continuous_const

theorem face_compact (adj : D → D → Prop) (z : Test D → ℝ) : IsCompact (face adj z) := by
  have h : face adj z ⊆ Set.Icc (fun _ => 0) (fun _ => pair z demand) := by
    intro y hy
    exact ⟨fun A => (hy.1 A).1, fun A => (coord_bound hy.1 A).trans_eq hy.2.2⟩
  exact isCompact_Icc.of_isClosed_subset (face_closed adj z) h

/-- The local dual uncrossing theorem. Any packing can be replaced, at
unchanged objective and without increasing any directed-column load, by one
whose intersecting positive tests are comparable. -/
theorem uncross (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (z : Test D → ℝ) (hz : Supported adj z) :
    ∃ y : Test D → ℝ, Supported adj y ∧
      (∀ arc, pair y (coeff arc) ≤ pair z (coeff arc)) ∧
      pair y demand = pair z demand ∧
      ∀ X Y, 0 < y X → 0 < y Y → (X.inside ∩ Y.inside).Nonempty →
        X.Below Y ∨ Y.Below X := by
  have hn : (face adj z).Nonempty := ⟨z, hz, fun _ => le_rfl, rfl⟩
  obtain ⟨y, hy, hmax⟩ := (face_compact adj z).exists_isMaxOn hn
    (pair_continuous potential).continuousOn
  have hop : LocallyMaximal adj y := by
    intro w hw hwc hwe
    exact hmax (show w ∈ face adj z from
      ⟨hw, fun a => (hwc a).trans (hy.2.1 a), hwe.trans hy.2.2⟩)
  exact ⟨y, hy.1, hy.2.1, hy.2.2, fun _ _ => laminar conn y hy.1 hop⟩


/-- The abstract validity predicate creates only the prescribed full test
and the single-wall tests. Adjacency closure off the wall means precisely that
the inner set is a union of components after deleting the wall. -/
theorem valid_shape (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (h : X.Valid adj) :
    (X.inside = univ ∧ X.outside = univ ∧ X.demand = 2) ∨
    (∃ w, w ∉ X.inside ∧ X.outside = insert w X.inside ∧ X.demand = 1 ∧
      X.inside.Nonempty ∧ ∀ d ∈ X.inside, ∀ e, adj d e → e ≠ w → e ∈ X.inside) := by
  by_cases h0 : X.wallSize = 0
  · have hall := full_of_zero conn h.1 h0
    exact .inl ⟨eq_univ_of_forall hall, eq_univ_of_forall (fun d => h.1.sub (hall d)),
      by simp [demand, h0]⟩
  have h1 : X.wallSize = 1 := by have := h.2; omega
  have hs : (X.outside \ X.inside).card = 1 := by
    rw [card_sdiff_of_subset h.1.sub]
    exact h1
  obtain ⟨w, hw⟩ := card_eq_one.mp hs
  have hm : w ∈ X.outside \ X.inside := by rw [hw]; exact mem_singleton_self _
  have he : X.outside = insert w X.inside := by
    ext d
    rw [mem_insert]
    constructor
    · intro hd
      by_cases h' : d ∈ X.inside
      · exact .inr h'
      · have hd' := mem_sdiff.mpr ⟨hd, h'⟩
        rw [hw] at hd'
        exact .inl (mem_singleton.mp hd')
    · rintro (rfl | hx)
      · exact (mem_sdiff.mp hm).1
      · exact h.1.sub hx
  refine .inr ⟨w, (mem_sdiff.mp hm).2, he, by norm_num [demand, h1], h.1.nonempty, ?_⟩
  intro d hd e ha hne
  have hout := h.1.near d hd e ha
  rw [he, mem_insert] at hout
  exact hout.resolve_left hne

omit [Fintype D] in
theorem consecutive (arc : Option (D × Option D)) {A B C : Test D}
    (hab : A.Below B) (hbc : B.Below C)
    (ha : coeff arc A = 1) (hc : coeff arc C = 1) : coeff arc B = 1 := by
  rcases arc with _ | ⟨d, _ | e⟩
  · simp [coeff] at ha
  · simp [coeff] at ha ⊢
    exact hab.1 ha
  · simp [coeff] at ha hc ⊢
    exact ⟨hab.1 ha.1, fun h => hc.2 (hbc.2 h)⟩

end Test
end Uncrossing
end Reservations.Cover
#print axioms Reservations.Cover.Test.uncross
