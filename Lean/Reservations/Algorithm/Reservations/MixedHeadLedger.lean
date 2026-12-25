import Reservations.MixedHeadTariff
import Reservations.CertificateAssembly
import Reservations.GridLedger

/-!
# The mixed exterior score on any eligible schedule
Both parts of the half-assignment use one common max-entropy limit.
A positive mixed award need not imply a positive plain award, so
the two tests are proved at the tested region itself.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap Exchange Trees Trees.RegionList Score
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4600
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
  (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

theorem dense_of_bin {s : Stage} (hν : IsMaxEntropyLimit ν) {P : Shore n}
    (hD : castShore P ∈ D) (hP : P.Nonempty) (he : excess x P < 2)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (test : TestBin L hx ν s P hp) :
    DenseTest L hx ν s P hp := by
  have h4 := fourLayer_of_pairLaws L hx ν hν hD hP hp
    (pairLaws_of_two L hx ν hν hP hp (pairTwo_proved L hx ν hν hP hp))
  exact dense_of_trials L hx ν hp ((by norm_num : (0:ℝ) ≤ 2).trans (p_bounds hx ν hν hP he).1)
    (trialInputs_of_testBin L hx ν hν hD hP he hp h4 test)

end Reservations.Exterior.Controls.Region.Stage
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

theorem needs_of_both (plain : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (M : d.Region → Stage.Split) (ok : EligibleSplit M) : H.Needs ν M := by
  intro R hR _ hp
  obtain ⟨he,hne,hE,hlt⟩ := scheduled_P R hR
  have hD : Stage.castShore (rootFree R.P) ∈ d.nodes := he.symm ▸ node_region R
  have np := Stage.dense_of_bin H.regionList hx ν hν hD hne hlt hp
    (Stage.testBin_of_endpoints H.regionList hx ν plain hν hD hne hlt hp)
  have mc (hk : Exterior.Trees.excess x (rootFree R.P) ≤ 0.4) :=
    Stage.dense_of_bin H.regionList hx ν hν hD hne hlt hp
      (Stage.mixed_testBin_of_endpoints H.regionList hx ν mixed hν hD hne hk hp)
  have ho := (ok R).1 hR
  rw [hE] at ho
  cases hm : M R with
  | plain => exact np
  | full =>
    rw [hm] at ho
    exact mc ho
  | half =>
    rw [hm] at ho
    change Exterior.Trees.excess x (rootFree R.P) ≤ (Column.y:ℝ)+0.0735 at ho
    have hk := ho.trans (show (Column.y:ℝ)+0.0735 ≤ (0.4:ℝ) by norm_num [Column.y])
    have hk1 := hk.trans (show (0.4:ℝ) ≤ 1 by norm_num)
    rw [Stage.nonmixed,ite_eq_left hk1] at np
    exact ⟨mc hk,np⟩

theorem mixed_priced_of_endpoints (plain : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (hn : 2 ≤ n)
    (M : d.Region → Stage.Split) (ok : EligibleSplit M) : H.Priced (H.mixedScore M) := by
  obtain ⟨ν₀⟩ := exists_treeDist_of_inTreePolytope hn (Exterior.Trees.internal_polytope hx)
  obtain ⟨ν,hν⟩ := exists_maxEntropyLimit hn ν₀
  exact H.mixed_priced ν hν M ok (H.needs_of_both plain mixed ν hν M ok)

end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.mixed_priced_of_endpoints
