import Reservations.MenuChoice

/-!
# The three tariffs on the scheduled family

The fraction in each region can vary across the grid. The assignment
is chosen before drawing the tree, using the conditional means.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

def outsideD (R : Region d) :=
  ∑ U ∈ (H.localPlan R).candidates, min (R.outer U) (1-R.outer U)

def mixedTargets (R : Region d) :=
  ∑ U ∈ (H.localPlan R).candidates, Exterior.Controls.Region.surcharge (R.outer U)

def EligibleSplit (M : Region d → Stage.Split) : Prop :=
  ∀ R, (eligibleRegion R → (M R).allowed (Grid.excess x R.P)) ∧
    (¬eligibleRegion R → M R = .plain)

def splitBill (M : Region d → Stage.Split) (R : Region d) :=
  (M R).penalty (Grid.excess x R.P) (H.childToll false R)
    (H.childToll true R) (H.mixedTargets R)

def splitDemand (M : Region d → Stage.Split) (R : Region d) :=
  (Column.cQ:ℝ)*(H.localPlan R).componentFee +
    (M R).fraction*(Column.mu:ℝ)*(Column.gamma:ℝ)*H.outsideD R

def mixedAward (M : Region d → Stage.Split) (R : Region d) :=
  if eligibleRegion R then R.price*((H.splitDemand M R-H.splitBill M R)/(Column.extCost:ℝ))
  else 0

theorem scheduled_sum (R : Region d) (h : eligibleRegion R) (f : ℝ → ℝ) :
    (∑ U ∈ Stage.listAt H.regionList (rootFree R.P), f (Stage.share (rootFree R.P) x U)) =
      ∑ U ∈ (H.localPlan R).candidates, f (R.outer U) := by
  have hD := (H.scheduled_eligible R h).1
  have he := (scheduled_P R h).1
  have eq := Stage.list_image H.regionList hD
  rw [he] at eq
  change _ = H.tested R.P at eq
  rw [H.tested_eq R h.1] at eq
  rw [← eq,sum_image Stage.cast_inj.injOn]
  refine sum_congr rfl fun U _ => ?_
  rw [Stage.share_eq,he]
  rfl

theorem scheduled_demand (R : Region d) (h : eligibleRegion R) :
    (Column.cStar:ℝ)*Stage.demandAt H.regionList .combined (rootFree R.P) =
    (Column.cQ:ℝ)*(H.localPlan R).componentFee+(Column.mu:ℝ)*Column.gamma*H.outsideD R := by
  have ha := Stage.list_payment H.regionList (H.scheduled_eligible R h).1
  rw [H.scheduled_fee R h] at ha
  rw [← ha,Stage.demandAt,Stage.demandAt,H.scheduled_sum R h,H.scheduled_sum R h,
    outsideD,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  have hs : 0 < (Column.cStar:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) < Column.cStar)
  rw [Stage.priceAt,Stage.priceAt,mixed_weight,mul_div_cancel₀ _ hs.ne']

theorem scheduled_split (R : Region d) (h : eligibleRegion R) (M : Region d → Stage.Split) :
    (M R).liability (Stage.demandAt H.regionList .ordinary (rootFree R.P))
      (Stage.demandAt H.regionList .combined (rootFree R.P)) = H.splitDemand M R := by
  rw [Stage.list_payment H.regionList (H.scheduled_eligible R h).1,H.scheduled_fee R h,splitDemand]
  have hb := H.scheduled_demand R h
  cases M R <;> dsimp only [Stage.Split.liability,Stage.Split.fraction] <;> linarith only [hb]

theorem scheduled_award (R : Region d) (h : eligibleRegion R) (M : Region d → Stage.Split) :
    Stage.award H.regionList (M R) (rootFree R.P) = H.mixedAward M R := by
  obtain ⟨he,_,hE,_⟩ := scheduled_P R h
  have ha : Stage.added H.regionList (rootFree R.P) = H.mixedTargets R := H.scheduled_sum R h _
  rw [Stage.award,Stage.net,H.scheduled_split R h,H.scheduled_toll R h,H.scheduled_toll R h,
    ha,he,H.region_price,mixedAward,ite_eq_left h,splitBill,hE]

def Needs (ν : TreeDist n (internal x)) (M : Region d → Stage.Split) :=
  ∀ R, eligibleRegion R → 0 < H.mixedAward M R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
    Stage.Test H.regionList hx ν (M R) (rootFree R.P) hp

def mixedScore (M : Region d → Stage.Split) := ∑ R : Region d, H.mixedAward M R

theorem mixed_rows (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (M : Region d → Stage.Split) (ok : EligibleSplit M) (test : H.Needs ν M) (R : Region d) :
    H.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν R.P (H.mixedAward M R) := by
  by_cases hq : 0 < H.mixedAward M R
  swap
  · exact .inl (le_of_not_gt hq)
  have h : eligibleRegion R := by
    by_contra hn
    simp [mixedAward,hn] at hq
  obtain ⟨he,hP,hE,h2⟩ := scheduled_P R h
  have hp := tree_probability_pos hx ν _ hP h2
  have ha := (ok R).1 h
  rw [hE] at ha
  have hrow := Stage.paid_row H.regionList hx ν hν (H.scheduled_eligible R h)
    hP hp h2 ha (test R h hq hp)
  rw [H.scheduled_award R h M,he] at hrow
  have hΛ : Λ = lambdaExt := parameters.1
  have hδ : δ = (Column.delta:ℝ) := parameters.2.2.1
  have changeLam (z : ℝ) (hz : 0 ≤ z) (eq : Λ = z) :
      H.regionList.Row hx hz δ ν R.P (H.mixedAward M R) := by
    subst z; exact hrow
  rw [← hδ]
  exact changeLam _ lambdaExt_nonneg hΛ

theorem mixed_priced (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (M : Region d → Stage.Split) (ok : EligibleSplit M) (test : H.Needs ν M) :
    H.Priced (H.mixedScore M) :=
  ⟨ν,hν,H.mixedAward M,H.mixed_rows ν hν M ok test,le_rfl⟩

end Reservations.Bands.Schedules
