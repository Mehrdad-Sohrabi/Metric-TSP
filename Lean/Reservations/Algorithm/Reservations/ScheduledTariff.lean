import Reservations.SparseTariff

/-!
# Nonmixed rows attached to the removal schedule

Only a positive award at a tested region can require a dense sublist
estimate. The cutoff is automatic when its candidate mass is small.
All values are in the original unnormalized cost units.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

def eligibleRegion (R : Region d) : Prop :=
  Fin.last n ∉ R.P ∧ Grid.excess x R.P < 2

def childToll (mix : Bool) (R : Region d) :=
  if eligibleRegion R then
    ∑ U ∈ (H.localPlan R).candidates, fee mix (R.outer U) (Grid.excess x U)
  else 0

def plainAward (R : Region d) :=
  if eligibleRegion R then
    R.price*((Column.cQ:ℝ)/(Column.extCost:ℝ))*
      ((H.localPlan R).componentFee - phiBill (Grid.excess x R.P) - H.childToll false R)
  else 0

theorem scheduled_P (R : Region d) (h : eligibleRegion R) :
    Stage.castShore (rootFree R.P) = R.P ∧ (rootFree R.P).Nonempty ∧
    Grid.excess x R.P = Exterior.Trees.excess x (rootFree R.P) ∧ Exterior.Trees.excess x (rootFree R.P) < 2 := by
  have he : Stage.castShore (rootFree R.P) = R.P := lift_back h.1
  have hn : R.P ≠ univ := fun eq => h.1 (eq.symm ▸ mem_univ _)
  have he' : Grid.excess x R.P = Exterior.Trees.excess x (rootFree R.P) := by
    rw [Grid.excess,ite_eq_right hn,Exterior.Trees.excess,lift_back h.1]
  exact ⟨he,image_nonempty.mp (show (Stage.castShore (rootFree R.P)).Nonempty from
    he.symm ▸ R.upper.nonempty),he',he'.symm.trans_lt h.2⟩

theorem scheduled_eligible (R : Region d) (h : eligibleRegion R) :
    Stage.eligible H.regionList (rootFree R.P) := by
  obtain ⟨he,_,_,_⟩ := scheduled_P R h
  have hD : Stage.castShore (rootFree R.P) ∈ d.nodes := he.symm ▸ node_region R
  refine ⟨hD,?_,?_,?_⟩
  · rw [he,H.region_price]; exact d.positive _
  · exact parameters.2.1.symm
  · intro U hu
    have hv := (Stage.from_list H.regionList hD hu).1
    rw [he] at hv
    change Stage.castShore U ∈ H.tested R.P at hv
    rw [H.tested_eq R h.1] at hv
    exact (mem_filter.mp hv).2.2.1

theorem scheduled_toll (R : Region d) (h : eligibleRegion R) (mix : Bool) :
    Stage.tollAt H.regionList mix (rootFree R.P) = H.childToll mix R := by
  have hD := (H.scheduled_eligible R h).1
  have he := (scheduled_P R h).1
  have eq := Stage.list_image H.regionList hD
  rw [he] at eq
  change _ = H.tested R.P at eq
  rw [H.tested_eq R h.1] at eq
  rw [childToll,ite_eq_left h,← eq,sum_image Stage.cast_inj.injOn,Stage.tollAt]
  refine sum_congr rfl fun U _ => ?_
  have hn : Stage.castShore U ≠ univ :=
    fun e => last_not_mem U (show Fin.last n ∈ Stage.castShore U from e.symm ▸ mem_univ _)
  rw [Stage.share_eq,he,Grid.excess,ite_eq_right hn]
  rfl

theorem scheduled_fee (R : Region d) (h : eligibleRegion R) :
    H.regionList.fee (Stage.castShore (rootFree R.P)) = (H.localPlan R).componentFee := by
  rw [(scheduled_P R h).1,RegionList.fee]
  have eq : H.regionList.children R.P = (H.localPlan R).candidates := H.tested_eq R h.1
  rw [eq]
  rfl

theorem scheduled_required (R : Region d) (h : eligibleRegion R) :
    Stage.required H.regionList (rootFree R.P) = H.plainAward R := by
  obtain ⟨he,_,he',_⟩ := scheduled_P R h
  rw [Stage.required,H.scheduled_fee R h,H.scheduled_toll R h,he,
    H.region_price,plainAward,ite_eq_left h,he']

def NeededTest (ν : TreeDist n (internal x)) :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
    Stage.DenseTest H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

def plainScore := ∑ R : Region d, H.plainAward R

theorem all_nonmixed_rows (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (test : H.NeededTest ν) (R : Region d) :
    H.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν R.P (H.plainAward R) := by
  by_cases hq : 0 < H.plainAward R
  swap
  · exact .inl (le_of_not_gt hq)
  have h : eligibleRegion R := by
    by_contra hn
    simp [plainAward,hn] at hq
  obtain ⟨he,hP,hE,h2⟩ := scheduled_P R h
  let P := rootFree R.P
  have hp := tree_probability_pos hx ν P hP h2
  have el := H.scheduled_eligible R h
  have a : (Stage.nonmixed (Exterior.Trees.excess x P)).allowed (Exterior.Trees.excess x P) := by
    unfold Stage.nonmixed
    split
    · assumption
    · rename_i h1
      exact ⟨(lt_of_not_ge h1).le,h2.le⟩
  have t := test R h hq hp
  rw [hE] at t
  have hrow := Stage.tariff_claim H.regionList hx ν hν el hP hp h2
    (Stage.dense_suffices H.regionList hx ν hν el.1 hP hp h2 a t)
  rw [H.scheduled_required R h,he] at hrow
  have hΛ : Λ = lambdaExt := parameters.1
  have hδ : δ = (Column.delta:ℝ) := parameters.2.2.1
  have changeLam (z : ℝ) (hz : 0 ≤ z) (eq : Λ = z) : H.regionList.Row hx hz δ ν R.P (H.plainAward R) := by
    subst z; exact hrow
  rw [← hδ]
  exact changeLam _ lambdaExt_nonneg hΛ

theorem nonmixed_priced (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (test : H.NeededTest ν) : H.Priced H.plainScore :=
  ⟨ν,hν,H.plainAward,H.all_nonmixed_rows ν hν test,le_rfl⟩

end Reservations.Bands.Schedules
