import Reservations.CloudAcyclicBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The reversal set is a specific filter on the chosen portfolio.
Only tests on this set enter the price calculation. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker.Lifted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Reservations.Assembly.Discount.Cutoff.Route
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching hiding Scene chamber at_chamber
open Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

local notation "ℓ" => Orient.Timed.bandNum L
namespace Switch
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
  (F : Finset (Fin L.m))
local notation "D" => Orient.layout B full F

theorem exact_reversals (either : ∀ j, (B.family full).LowerCrossing (ℓ) W.plan.b j ∨ (Rotation.family B full).LowerCrossing (ℓ) W.plan.b j) :
    let F := reversals B full
    F ⊆ B.sites ∧ (∀ j, (B.family full).LowerCrossing (ℓ) W.plan.b j → B.pick j ∉ F) ∧ ∀ j, (Orient.layout B full F).LowerCrossing (ℓ) W.plan.b j := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact B.mem _
  · intro j good hit
    obtain ⟨l,hl,eq⟩ := mem_image.mp hit
    exact (mem_filter.mp hl).2 ((B.reverse.injective eq).symm ▸ good)
  intro j
  by_cases ok : (B.family full).LowerCrossing (ℓ) W.plan.b j
  · refine ordinary B full _ j ?_ ok
    intro h
    obtain ⟨l,hl,eq⟩ := mem_image.mp h
    exact (mem_filter.mp hl).2 ((B.reverse.injective eq).symm ▸ ok)
  exact swapped B full _ j (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ok⟩,rfl⟩)
    ((either j).resolve_left ok)


end Switch

namespace Picked
variable {R : Portfolio W S 0.025 path} (P : Picked R Aset edge)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)


local notation "flip" => Switch.reversals P.selection full
variable (fit : ∀ i ∈ Aset, Exclusive path S i → Route.Fits L i (Route.lifted W i 0.025) (path i) (edge i))

include hT fit in
theorem reversal_spec :
    (flip) ⊆ Aset ∧ (∀ j, Exclusive path S (P.selection.pick j) → P.selection.pick j ∉ (flip)) ∧
      (Orient.layout P.selection full (flip)).Staged (ℓ) W.plan.b := by
  obtain ⟨sub,no,ok⟩ := Switch.exact_reversals P.selection full (P.either hT full)
  have price : ∀ j, d.s (L.site (P.selection.pick j)).level ≤ c (P.selection.displaced j) := by
    intro j
    have hi : P.selection.pick j ∈ Aset := P.selection.mem j
    have band := (R.obs _ (P.subset hi)).band
    exact (window _ _ band).1.le.trans (mem_filter.mp (P.costly_mem hi)).2

  exact ⟨sub,fun j he => no j (P.left_cross hT full fit j he),
    Orient.Timed.staged P.selection full (flip) hT price ok⟩

open Reservations.Manuscript.Sparse
variable {pay : Fin L.m → ℝ}

include hT in
theorem paid_selection (hc : IsMetric c)
    (pr : ∀ i ∈ S, Mate.Tight W pay i) (pos : ∀ i ∈ S, 0 ≤ pay i)
    (size : (∑ i ∈ S, L.price i) ≤ ∑ i ∈ Aset, (units path S i:ℝ) * L.price i)
    (F : Finset (Fin L.m))
    (avoid : ∀ j, Exclusive path S (P.selection.pick j) → P.selection.pick j ∉ F) :
    (∑ i ∈ S, pay i) ≤ 5.70 * ∑ j, (Orient.rates P.selection full F).gain j := by
  let Q := P.selection
  let quote := fun i => pay i + 0.062563 * (((units path S i:ℝ) - 1) * L.price i)
  have keep : (∑ i ∈ S, pay i) ≤ ∑ i ∈ Aset, quote i :=
    replace_discarded pay L.price (units path S) P.subset
      (fun i hi => upper_bound hc hT (pr i hi).1) size
  have eq : (∑ i ∈ Aset, quote i) = ∑ j, quote (Q.pick j) := by
    change (∑ i ∈ Q.sites, quote i) = _
    conv_lhs => rw [← Q.image]
    exact sum_image Q.reverse.injective.injOn
  refine keep.trans ?_
  rw [eq,mul_sum]
  refine sum_le_sum fun j _ => ?_
  let i := Q.pick j
  have hs : i ∈ S := P.subset (Q.mem j)
  have nn := sitePrice_nonneg L i
  by_cases yes : i ∈ F
  · have no : ¬ Exclusive path S i := fun solo => avoid j solo yes
    have one : (units path S i:ℝ) = 1 := by simp [units,no]
    change quote i ≤ _
    rw [show quote i = pay i by simp only [quote,one,sub_self,zero_mul,mul_zero,add_zero]]
    exact next_charge (pos i hs) nn (P.reversed full hT pr hc F j yes)
  have rate : (units path S i:ℝ) ≤ 2 := by
    unfold units
    split <;> norm_num
  have h : ((units path S i:ℝ) - 1) * L.price i ≤ L.price i :=
    mul_le_of_le_one_left nn (by linarith only [rate])
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.062563))).trans
    (first_charge (pos i hs) nn (P.direct full hT pr hc F j yes))


end Picked
end Reservations.Assembly.Discount.Cutoff.Marker.Lifted
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Picked.reversal_spec
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Picked.paid_selection
