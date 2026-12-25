import Reservations.SiteHighCounts
import Reservations.SiteHighExterior
/-! # A large mate difference leaves room for at most one principal small assignment -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Bands.Region.Schedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {i : Fin L.m}

theorem fee_first_count (full : (L.localPlan (L.site i)).Full) (hi : highSingle L i)
    (hd : (L.trial i).z < mateDifference x (L.step i)) (hs : highSecond L i = false)
    (hv : smallerEnd L i = (L.step i).V) : highCount L i ≤ 1 := by
  let s := L.step i
  let Q := L.localPlan (L.site i)
  let F := Q.highAssigned s (largerEnd L i)
  have a : (F.card:ℝ) * (Sites.aStar:ℝ) ≤ ∑ B ∈ F, (L.site i).link (smallerEnd L i) B := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun v h => ?_
    have hh := Q.high_pool_floor hx full (L.in_plan i) (high_pair L i hi) h
    exact hh.1.le.trans hh.2.2
  have sub : F ⊆ s.C := by
    have hc : Q.highPositive s ⊆ s.C := by
      by_contra hn
      have he : highSecond L i = true := decide_eq_true hn
      exact Bool.false_ne_true (hs.symm.trans he)
    exact (filter_subset _ _).trans hc
  have b : (F.card:ℝ) * (Sites.aStar:ℝ) ≤ pairSum x s.V (s.C.biUnion id) := by
    rw [hv] at a
    refine a.trans (le_trans ?_ (Q.principal_links hx (L.in_plan i)
      (show s.V ∈ s.ends from mem_insert_of_mem (mem_singleton_self _))))
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (L.site i).link_nn hx _ _)
  have he := (smallerEnd_spec L i).2
  rw [hv] at he
  have limit : pairSum x s.V (s.C.biUnion id) < 1 + (y:ℝ) := by
    change 1 - pairSum x s.U s.V - (s.trial x).b <
      cutSum x s.V - pairSum x s.U s.V - (s.trial x).b - pairSum x s.V (s.C.biUnion id) at hd
    change cutSum x s.V - 2 = smallEx L i at he
    linarith only [hd,he,high_small_bound L i]
  have hn : 0 ≤ (Sites.aStar:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ Sites.aStar)
  have rate : 1+(y:ℝ) ≤ 2 * (Sites.aStar:ℝ) := by
    exact_mod_cast (by decide +kernel : 1+y ≤ 2*Sites.aStar)
  by_contra h
  have many : 2 ≤ F.card := Nat.lt_of_not_ge h
  have cast : 2 ≤ (F.card:ℝ) := by exact_mod_cast many
  exact limit.not_ge (rate.trans ((mul_le_mul_of_nonneg_right cast hn).trans b))

end Reservations.Assembly
