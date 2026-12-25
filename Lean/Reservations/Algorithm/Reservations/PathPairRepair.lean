import Reservations.PathOriginalCost

/-!
# Section 6.3, the principal repair in both parities

After an odd earlier count, the allowed set is enlarged to include
all mate labels. The original U-to-cell repair remains valid. This
makes the extra x credit explicit through the reduction of the mass
of misses from x+b to b.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region Region.Step Region.Schedule Grid Paths.Global Route Residual
set_option maxHeartbeats 2900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {R : d.Region} {s : Region.Step n}

theorem Region.Step.odd_repair {t b : Label n} {G : Edges n} (a : s.Available R)
    (hb : b ∈ offers s.U s.C) (ht : t ∈ offers s.V s.C)
    (hp : Odd (crossings s.U G)) :
    ∃ K : Kit n, MainKit R s G K ∧ Charge c c x K = c t + c b * (s.trial x).b := by
  refine ⟨({t},{⟨s.U,offers s.U s.C ∪ betweenEdges s.U s.V,b⟩}),?_,?_⟩
  · refine main_kit a (a.C_internal s.on_right ht)
      (a.C_internal s.on_left hb) (mem_union_left _ hb) ?_ ?_
    · have hh := absent (disjoint_uv a) a.leftC (show t ∈ betweenEdges s.V (s.C.biUnion id) from ht)
      rw [crossed,quiet (G:={t}) (by simpa using hh),add_zero]
      exact hp
    intro A hw hf hk i hi hn U hu V hv
    have h := a.uniform hw hf s.on_right ht hk _ hv
    rcases mem_insert.mp hu with rfl|h'
    · rcases mem_union.mp hi with he|he
      · exact a.uniform hw hf s.on_left he hn _ hv
      exact ((hw _ a.left).equal (hw _ a.right) he hn).trans h
    rw [mem_singleton.mp h']
    exact h
  have eq : cutEdges s.U \ (offers s.U s.C ∪ betweenEdges s.U s.V) =
      s.forbidden \ betweenEdges s.U s.V := by
    ext e
    rw [mem_sdiff,mem_union,mem_sdiff,forbidden,mem_sdiff,offers]
    tauto
  rw [charged_link,a.trial_fields.2,eq]
  rfl

namespace Schedules
variable (L : d.Schedules hx)

def repairFunds (s : Region.Step n) := ∑ e ∈ offers s.U s.C, L.exactFunds e

theorem exact_above (hc : IsMetric c) {e} (hi : Internal R.children e) :
    c e-R.price ≤ L.exactPremium e := by
  have h : 0 ≤ 1/Paths.Search.threshold-1 := sub_nonneg.mpr
    ((one_le_div Paths.Search.threshold_pos).mpr
      (Paths.Search.threshold_gap.trans (sub_le_self _ Paths.Search.eta_nn)))
  rw [exactPremium,(mem_filter.mp (Schedules.owner hc hi)).2.1]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg h (le_max_left _ _)))
    (mul_nonneg (one_div_nonneg.mpr Paths.Search.threshold_pos.le) (L.incidenceFee_nn e))

theorem exact_repair (hc : IsMetric c) (a : s.Choice R) :
    ∃ b ∈ offers s.U s.C, R.price ≤ c b ∧
      c b*((s.trial x).x+(s.trial x).b) ≤ R.price*((s.trial x).x+(s.trial x).b) +
        L.repairFunds s := by
  obtain ⟨p,hp,_⟩ := to_cell a.toAvailable s.on_left
  obtain ⟨b,hb,hm⟩ := (offers s.U s.C).exists_min_image c ⟨p,hp⟩
  have hi : ∀ e ∈ offers s.U s.C, Internal R.children e :=
    fun _ he => (a.toAvailable.C_internal s.on_left he).weaken a.sub
  have h₀ := least_label hi ⟨b,hb⟩
  rw [Bands.least_eq hb hm] at h₀
  refine ⟨b,hb,h₀,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left ((a.admissible hx).2.1.trans
    (a.admissible hx).2.2) (sub_nonneg.mpr h₀)
  rw [mul_sum] at h₁
  have h₂ : (∑ e ∈ offers s.U s.C, (c b-R.price)*x e) ≤ L.repairFunds s :=
    sum_le_sum fun e he => mul_le_mul_of_nonneg_right
      ((sub_le_sub (hm e he) le_rfl).trans (L.exact_above hc (hi e he))) (hx.1 e)
  linarith only [h₁,h₂]

end Schedules
end Reservations.Bands
