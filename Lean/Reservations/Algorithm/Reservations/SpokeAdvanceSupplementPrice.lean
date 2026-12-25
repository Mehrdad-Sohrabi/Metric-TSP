import Reservations.SpokeAdvanceSupplement
import Reservations.ProposalNextPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The optional witness payment does not activate a restoration cost

Both sources have already been enabled by the reserved pair. Neither the
restoration bill nor the initial credit changes on adding the direction.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

theorem side_labels (rx : RationalData x) (hs : sideSharing L i)
    (hu : U ∈ (L.step i).ends) : (supplement L rx).en rx i U := by
  have hk : keepMate L i := ⟨L.U i,mem_insert_self ..,hs.2.1.1,hs.2.2.1 _⟩
  have hm (V) (hv : V ∈ (L.step i).ends) : 0 < (supplement L rx).mate i V :=
    hs.2.2.2.trans_eq (keep_volume L rx i hs.1 hk hv).symm
  rcases mem_insert.mp hu with rfl|hv
  · exact .inr (.inl ⟨rfl,hm _ (mem_insert_of_mem (mem_singleton_self _))⟩)
  exact .inr (.inr ⟨mem_singleton.mp hv,hm _ (mem_insert_self ..)⟩)

theorem side_far (rx : RationalData x) (far : Fin L.m → ℝ)
    (i : Fin L.m) (U : Piece (n+1)) :
    (fundedSupplement L rx).far far i U = (supplement L rx).far far i U + sideOutput L i U :=
  (add_assoc _ _ _).symm

theorem side_flags (rx : RationalData x) (H : (𝒵).Selection)
    (far : Fin L.m → ℝ) (pair : Fin L.m → Piece (n+1) → ℝ)
    (i : Fin L.m) (U : Piece (n+1)) :
    let B := supplement L rx
    let B' := fundedSupplement L rx
    H.enabledAdd (B'.far far) (B.en rx) pair i U = H.enabledAdd (B.far far) (B.en rx) pair i U ∧
    H.lowAt (B'.far far) (B.en rx) i U = H.lowAt (B.far far) (B.en rx) i U := by
  dsimp only
  rcases (side_output_nn L i U).eq_or_lt with hz|hp
  · simp [enabledAdd,lowAt,side_far,← hz]
  obtain ⟨hs,rfl⟩ := side_output_pos hp
  have h := side_labels rx hs.1 (side_source_spec hs).1
  simp [enabledAdd,lowAt,h]

theorem fundedSupplement_exact (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (far : Fin L.m → ℝ) (i : Fin L.m) :
    revisedPrice rx H E far (fundedSupplement L rx) i +
      (gamma:ℝ) * (sideOutput L i (L.U i) + sideOutput L i (L.V i)) =
      revisedPrice rx H E far (supplement L rx) i := by
  let B := supplement L rx
  let pair := fun j U => B.inc j U + B.pair rx j U
  have hu := side_flags rx H far pair i (L.U i)
  have hv := side_flags rx H far pair i (L.V i)
  obtain ⟨hi,hp,he⟩ := side_supplement_head L rx
  unfold revisedPrice
  rw [hi,hp,he]
  unfold enabledNet lowRefund
  dsimp only [pair,B] at hu hv
  rw [hu.1,hu.2,hv.1,hv.2,side_far,side_far]
  ring

theorem fundedSupplement_price (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (far : Fin L.m → ℝ) (i : Fin L.m) :
    revisedPrice rx H E far (fundedSupplement L rx) i ≤
      revisedPrice rx H E far (supplement L rx) i :=
  (le_add_of_nonneg_right (mul_nonneg gamma_nn
    (add_nonneg (side_output_nn L i _) (side_output_nn L i _)))).trans_eq
      (fundedSupplement_exact rx H E far i)

variable {T : Finset (Label (n+1))}

theorem fundedSupplement_rest (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (far : Fin L.m → ℝ) (W : Realized L T) (i : Fin L.m) :
    Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i + sideReceipt L i =
      Discount.rest rx W (revisedPrice rx H E far (supplement L rx)) i := by
  rw [Discount.rest,Discount.rest,sideReceipt,sideRefund]
  linear_combination (L.price i) * fundedSupplement_exact rx H E far i

theorem fundedSupplement_sum (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (far : Fin L.m → ℝ) (W : Realized L T) :
    (∑ i, Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i) +
       (∑ i, sideReceipt L i) =
      ∑ i, Discount.rest rx W (revisedPrice rx H E far (supplement L rx)) i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => fundedSupplement_rest rx H E far W i

end Reservations.Assembly
