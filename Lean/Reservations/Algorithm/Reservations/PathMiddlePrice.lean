import Reservations.PathMiddleLines

/-!
# Lemma 6.3, paying the middle of each packed triangle

Use the same common portions as the directed cover. The conditions below
express retention of an actual predecessor in the covering tree. Neither
an injection, an estimate of the common mass nor a separate bound for the
middle term is needed as an input.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Grid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {P : Problem} {L : Layout P} {n : ℕ} {B : Line L n} {g : Tags L}
  {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n} {S : D.Schedules hx}
  {K : Labels n} {s : ℝ} {a : CommonLinks S K}

def RetainedAt (B : Line L n) (g : Tags L) (s : ℝ)
    (a : CommonLinks S K) (i : P.Vertex) (k : Fin a.count) : Prop :=
  Links (B.cell i.val) (B.cell (L.back i.val)) (a.least k) ∧
  a.bundle k ⊆ betweenEdges (B.cell i.val) (B.cell (L.back i.val)) ∧
  a.s k = s ∧ a.π k ≤ g.geometry.pre i

def portionMargin (a : CommonLinks S K) (k : Fin a.count) :=
  a.s k * (1-a.ledger.m k) * (ρ-a.π k)

theorem portionMargin_nn (a : CommonLinks S K) (k : Fin a.count) :
    0 ≤ portionMargin a k :=
  mul_nonneg (mul_nonneg (a.pos k) (sub_nonneg.mpr (a.ledger.each k))) (sub_nonneg.mpr (a.cap k))

theorem retained_unique {i j : P.Vertex} {k : Fin a.count}
    (hi : i ∈ L.middles) (hj : j ∈ L.middles)
    (h₁ : RetainedAt B g s a i k) (h₂ : RetainedAt B g s a j k) : i = j := by
  apply Layout.prev_inj_middles B hi hj
  change L.prev i.val = L.prev j.val
  unfold Layout.prev
  rcases B.edge_cells h₁.1 h₂.1 with ⟨h,h'⟩|⟨h,h'⟩
  · exact congrArg₂ min h h'
  omega

theorem retained_mass (H : Prices B g.geometry s c x) {i : P.Vertex} {k : Fin a.count}
    (h : RetainedAt B g s a i k) :
    g.geometry.w i ≤ 1 - a.ledger.m k := by
  have hs : a.lowSet k ⊆ cutEdges (B.cell i.val) \ B.linksTo i.val (L.targets i.val) :=
    (show a.lowSet k ⊆ a.bundle k from filter_subset _ _).trans (h.2.1.trans (B.predecessor_forbidden i))
  have hm : a.lowMass k ≤ forbidden B x i.val (L.targets i.val) :=
    sum_le_sum_of_subset_of_nonneg hs fun e _ _ => hx.1 e
  have he : a.ledger.m k = min 1 (a.lowMass k) := a.total k
  linarith only [he,min_le_right (1:ℝ) (a.lowMass k),hm,H.excluded i]

theorem retained_charge (H : Prices B g.geometry s c x) {i : P.Vertex} {k : Fin a.count}
    (h : RetainedAt B g s a i k) :
    s * α * g.geometry.w i * (ρ - g.geometry.pre i) ≤
      ((Column.v:ℝ)*Column.b/Column.t) * portionMargin a k := by
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Price.triangle.1
  have he : α ≤ (Column.v:ℝ)*Column.b/Column.t := by
    have hh := (Rat.cast_le (K := ℝ)).mpr Price.triangle.2.1
    push_cast at hh
    exact hh
  have h₁ := mul_le_mul (retained_mass H h) (sub_le_sub_left h.2.2.2 ρ)
    (sub_nonneg.mpr (g.geometry.pre_range i).2) (sub_nonneg.mpr (a.ledger.each k))
  have h₂ := mul_le_mul h₁ he hα
    (mul_nonneg (sub_nonneg.mpr (a.ledger.each k))
      (sub_nonneg.mpr (show a.π k ≤ ρ from a.cap k)))
  rw [portionMargin,h.2.2.1]
  linarith only [mul_le_mul_of_nonneg_left h₂ H.positive.le]

theorem middle_cost (H : Prices B g.geometry s c x) (M : Finset (Fin a.count))
    (retained : ∀ i ∈ L.middles, ∃ k ∈ M, RetainedAt B g s a i k) :
    (∑ i ∈ L.middles, s * α * g.geometry.w i * (ρ - g.geometry.pre i)) ≤
      ((Column.v:ℝ)*Column.b/Column.t) * ∑ k ∈ M, portionMargin a k := by
  classical
  let J := ↥L.middles
  choose f hf using (show ∀ i : J, ∃ k ∈ M, RetainedAt B g s a i.val k from
    fun i => retained i.val i.property)
  have hin : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    exact retained_unique i.property j.property (hf i).2 (he.symm ▸ (hf j).2)
  have hs : univ.image f ⊆ M := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact (hf i).1
  have nn : 0 ≤ (Column.v:ℝ)*Column.b/Column.t := by
    have h := (Rat.cast_nonneg (K := ℝ)).mpr (Price.triangle.1.trans Price.triangle.2.1)
    push_cast at h
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => portionMargin_nn a _)) nn)
  rw [sum_image hin.injOn,mul_sum,← sum_coe_sort]
  exact sum_le_sum fun i _ => retained_charge H (hf i).2

theorem reserve_paid (H : Prices B g.geometry s c x)
    (retained : ∀ i ∈ L.middles, ∃ k ∈ a.mid, RetainedAt B g s a i k) :
    s * (∑ i, g.geometry.reserve i) ≤
      s * (∑ i, g.geometry.w i * (ρ - g.geometry.pre i)) +
      (Column.v:ℝ) * Global.middle a := by
  have h₁ := middle_cost H a.mid retained
  have h₂ : s * (∑ i, g.geometry.reserve i) =
      s * (∑ i, g.geometry.w i * (ρ - g.geometry.pre i)) +
      (∑ i ∈ L.middles, s * α * g.geometry.w i * (ρ - g.geometry.pre i)) := by
    rw [mul_sum,mul_sum,Layout.middles,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Geometry.reserve]
    change s * ((if ∃ t, (L.role t).middle = i then A₀ else 1) * _ * _) = _
    unfold A₀
    split <;> ring
  rw [h₂]
  refine add_le_add le_rfl (h₁.trans_eq ?_)
  rw [Global.middle]
  change _ = (Column.v:ℝ) * ((Column.b:ℝ)/Column.t * ∑ k ∈ a.mid, portionMargin a k)
  ring

end Reservations.Paths.Polygon.Problem
