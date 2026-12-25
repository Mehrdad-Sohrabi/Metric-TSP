import Reservations.UltraPanels
import Reservations.UltraRaw

/-!
# Combining scalar and packed checks for the exterior endpoint estimate

Each mean coordinate may have been certified by either checker.
Both validators prove the same statement against the original real
endpoint, including the reduction for inactive rows.
-/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset PanelChart MatrixLaw
set_option maxHeartbeats 380000
set_option maxRecDepth 8500
set_option exponentiation.threshold 20000

abbrev core := run

def Ready (E : Endpoint) (T : Packed) : Prop :=
  ∀ (r : Count.Row), 0 < r.total → ∀ fl,
    Represents (em0 (choose fl T.first T.rest) r.bands)
      (emK 0 (pick fl E.tab0 E.tabs) r.bands)

theorem sampled {E : Endpoint} {v : Knot} {T : Packed} (ok : ValidInput E v)
    (hv : Mean.Safe v) (hs : Count.SafePrice v) (hl : Count.Low v)
    (tables : Ready E T)
    (h : ∀ s : Fin 301, Count.core E s = true ∨ core E T s = true) : Count.Sampled v := by
  intro s M d q₂ q₃ adm z hz hz1 w hw
  obtain ⟨r,hr,q,hq,he⟩ := Count.row_of_ray (s:=s) hw
  have h₁ : 0 ≤ r.real.dot (Count.payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z) := by
    by_cases hk : Count.active r = true
    · have hr' := List.mem_filter.mpr ⟨hr,hk⟩
      rcases h ⟨s,Nat.lt_succ_of_le adm.le⟩ with sc | fast
      · exact Count.check_implies ok adm z hz hz1 (List.all_eq_true.mp sc r hr')
      · have ch : check E T s r = true := List.all_eq_true.mp fast r hr'
        have ht : 0 < r.total := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ch).1
        exact check_implies raw_sound ok adm z hz hz1 (tables r ht) ch
    · exact Count.inactive (Count.tail_payoff hv hs adm z hz hz1) (Count.two_payoff hv hs hl adm z hz hz1) hk
  rw [he] at h₁
  apply nonneg_of_mul_nonneg_right _ hq
  simp only [Count.Vector.scale,Count.Vector.dot] at h₁ ⊢
  linarith only [h₁]

theorem endpoints (floors : FrozenFloors)
    (h : ∀ a ∈ frozen, ∃ T : Packed, Ready a.2 T ∧
      ∀ s : Fin 301, Count.core a.2 s = true ∨ core a.2 T s = true) : Endpoints := by
  apply Count.endpoints_of_samples
  intro t ht
  have hv := Mean.safe_spec ht
  have hs := Count.prices ht
  have hl := Count.all_low ht
  rw [← frozen_order] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hdr,low,hb,ha⟩ := frozen_metadata p hp
  obtain ⟨T,ready,computed⟩ := h p hp
  exact sampled ⟨hdr,low,hb,ha,floors p hp⟩ hv hs hl ready computed

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.sampled
#print axioms Reservations.Exterior.CertKernel.Ultra.endpoints
