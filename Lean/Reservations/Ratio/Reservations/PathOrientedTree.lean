import Reservations.PathRegionalDebits

/-!
# Section 6.4, the covering-tree inequality (path:tree)

Each prescription, test, blocked witness and untested edge is charged
in its own region at the original price. The ledger uses the exact
d_* - Q_test + f B_o and the actual decrease in deficit from the
covering-tree exchanges. No tour or local rank inequality is needed
for the covering-tree comparison.
-/
noncomputable section
namespace Reservations.Grid.Blocks
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K T : Labels n} (B : Blocks L)

/-- The fixed edges G are the previously unreserved edges at this level. -/
structure DirectionPlan (B : Blocks L) where
  pathTrees : L.ForestList
  assign : ∀ R, RegionalDirections (B R) (pathTrees R)
  fixed : d.Region → Edges n

theorem plans_exist (hp : L.FirstPlan B) (T : L.ForestList) (ht : L.Uses B T)
    (G : d.Region → Edges n)
    (main : d.Region → Finset (Piece n) → Piece n → Finset (Piece n))
    (bypass : d.Region → Finset (Piece n) → Finset (Piece n)) :
    ∃ A : DirectionPlan B, A.pathTrees = T ∧ A.fixed = G := by
  let a := fun R => Classical.choice (RegionalDirections.exists_of_priority
    (hp R) (ht.spans R) (ht.contains R) (main R) (bypass R))
  exact ⟨⟨T,a,G⟩,rfl,rfl⟩

theorem default_plan (B : Blocks L) (hp : L.FirstPlan B) (G : d.Region → Edges n) :
    Nonempty (DirectionPlan B) := by
  let T : L.ForestList := fun R => (B R).all
  have ht : L.Uses B T := ⟨fun R => (B R).forest, fun R => (B R).fixed_sub⟩
  exact ⟨(B.plans_exist hp T ht G (fun _ _ _ => ∅) (fun _ _ => ∅)).choose⟩

namespace DirectionPlan
variable {B} (A : DirectionPlan B)

def bill := TestBill.total univ (fun R : d.Region =>
  ((A.assign R).regionBill (A.fixed R)).scale R.price)

def ledger (g : Ledger) :=
  B.ledgerFor {g with W := A.bill.shared, U := A.bill.beyond, Dplus := A.bill.dPlus}

def terms (u : TourTerms) :=
  {u with test := A.bill.unblocked, blocked := A.bill.blocked}

theorem unblocked_eq :
    A.bill.unblocked = ∑ R, R.price * ((A.assign R).regionBill (A.fixed R)).unblocked := by
  simp only [bill,TestBill.total,TestBill.scale,TestBill.unblocked,sum_sub_distrib,mul_sub]

theorem charged (full : ∀ R, (L.localPlan R).Full) :
    L.fixedLoss B ≤ A.bill.shared + (L.QO + L.QC) + A.bill.beyond + L.HO - A.bill.dPlus +
      2*(Column.f:ℝ)*B.totalSkipped := by
  have h := sum_le_sum (s := univ) fun R _ => mul_le_mul_of_nonneg_left
    ((A.assign R).region_cost (A.fixed R) hx (full R)) (show 0 ≤ R.price from (d.positive R.level).le)
  have hn : A.bill.net = ∑ R, R.price*((A.assign R).regionBill (A.fixed R)).net := by
    simp only [bill,TestBill.net_total,TestBill.net_scale]
  have hs : (∑ R, R.price * (2*(Column.f:ℝ)*(B R).skipCount)) =
      2*(Column.f:ℝ)*B.totalSkipped := by
    rw [totalSkipped,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_add,sum_add_distrib] at h
  rw [hs,← hn,TestBill.net] at h
  unfold Schedules.fixedLoss Schedules.specified Schedules.QO Schedules.QC Schedules.HO
    Schedules.sumFinal
  linarith only [h]

/-- The displayed inequality (path:tree), for every extending attachment
tree and every admissible collection of marked link indices. -/
theorem tree (full : ∀ R, (L.localPlan R).Full) (C : ChildTrees d)
    (sub : ∀ R, (B.optimized R).lift ⊆ C.tree R)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) (M : Finset (Fin (C.fullPrescription K).count)) :
    (((C.fullPrescription K).withMid M).links L hc ht).path ≤
      2*Nsites L + L.missing/2 + A.bill.shared + (L.QO + L.QC) + A.bill.beyond +
        L.HO - A.bill.dPlus + B.rankCharge - B.exchangeGain := by
  exact B.path_tree B.optimized C sub hc ht M _ _ _ B.exchangeGain (A.charged full)
    (by rw [exchangeGain]; linarith)

end DirectionPlan
end Reservations.Grid.Blocks
#print axioms Reservations.Grid.Blocks.DirectionPlan.tree
