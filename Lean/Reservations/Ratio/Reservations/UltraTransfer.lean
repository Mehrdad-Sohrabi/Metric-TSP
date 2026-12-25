import Reservations.UltraSegments

/-!
# Per-mean transfer between the two checked arithmetic evaluators

Both validators imply the same analytic estimate for an active row.
The choice of evaluator and, on the packed branch, the checked table
witness may vary by integer mean. Old scalar segments can therefore be
combined with new proofs without checking their arithmetic again.
-/
namespace Reservations.Manuscript
open Exterior Exterior.CertKernel Exterior.PanelChart
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
set_option exponentiation.threshold 20000

def MixedCheck (E : Endpoint) (s : ℕ) : Prop :=
  Count.core E s = true ∨ ∃ T, Ultra.Tables E T ∧ Ultra.core E T s = true

def MixedSegment (E : Endpoint) (lo len : ℕ) : Prop :=
  ∀ s : ℕ, lo ≤ s → s < lo + len → MixedCheck E s

namespace MixedSegment
variable {E : Endpoint} {lo len : ℕ}

theorem scalar (h : Count.Focus.Segment E lo len) : MixedSegment E lo len :=
  fun s hs ht => Or.inl (h s hs ht)

theorem packed {T : Ultra.Packed} (ht : Ultra.Tables E T)
    (h : ∀ s, lo ≤ s → s < lo + len → Ultra.core E T s = true) : MixedSegment E lo len :=
  fun s ha hb => Or.inr ⟨T,ht,h s ha hb⟩

theorem mixed {T : Ultra.Packed} (ht : Ultra.Tables E T) (h : Ultra.Segment E T lo len) :
    MixedSegment E lo len := by
  intro s ha hb
  exact (h s ha hb).imp_right fun hs => ⟨T,ht,hs⟩

theorem join (start a b : ℕ) (ha : MixedSegment E start a)
    (hb : MixedSegment E (start+a) b) : MixedSegment E start (a+b) := by
  intro t ht ht'
  by_cases h : t < start+a
  · exact ha t ht h
  · exact hb t (by omega) (by omega)

theorem single {s : ℕ} (h : MixedCheck E s) : MixedSegment E s 1 := by
  intro t ha hb
  exact (show s = t by omega) ▸ h

theorem part (start n : ℕ) (h : MixedSegment E lo len)
    (ha : lo ≤ start) (hb : start+n ≤ lo+len) : MixedSegment E start n :=
  fun s hs ht => h s (ha.trans hs) (ht.trans_le hb)

theorem split (start a b : ℕ) :
    MixedSegment E start (a+b) ↔ MixedSegment E start a ∧ MixedSegment E (start+a) b := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => join start a b h.1 h.2⟩
  · exact fun t hlo hhi => h t hlo (by omega)
  · exact fun t hlo hhi => h t (by omega) (by omega)
end MixedSegment

def MixedRows : Prop := ∀ a ∈ frozen, ∀ s : Fin 301, MixedCheck a.2 s

theorem mixed_sampled {E : Endpoint} {v : Knot} (ok : ValidInput E v)
    (hv : Mean.Safe v) (hs : Count.SafePrice v) (hl : Count.Low v)
    (h : ∀ s : Fin 301, MixedCheck E s) : Count.Sampled v := by
  intro s M d q₂ q₃ adm z hz hz1 w hw
  obtain ⟨r,hr,q,hq,he⟩ := Count.row_of_ray (s:=s) hw
  have h₁ : 0 ≤ r.real.dot (Count.payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z) := by
    by_cases hk : Count.active r = true
    · have hr' := List.mem_filter.mpr ⟨hr,hk⟩
      rcases h ⟨s,Nat.lt_succ_of_le adm.le⟩ with sc | ⟨T,tables,fast⟩
      · exact Count.check_implies ok adm z hz hz1 (List.all_eq_true.mp sc r hr')
      · have ch : Ultra.check E T s r = true := List.all_eq_true.mp fast r hr'
        have ht : 0 < r.total := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ch).1
        exact Ultra.check_implies Ultra.raw_sound ok adm z hz hz1 (tables.rep r ht) ch
    · exact Count.inactive (Count.tail_payoff hv hs adm z hz hz1) (Count.two_payoff hv hs hl adm z hz hz1) hk
  rw [he] at h₁
  apply nonneg_of_mul_nonneg_right _ hq
  simp only [Count.Vector.scale,Count.Vector.dot] at h₁ ⊢
  linarith only [h₁]

theorem MixedRows.endpoints (h : MixedRows) (floors : FrozenFloors) : Endpoints := by
  apply Count.endpoints_of_samples
  intro t ht
  have hv := Mean.safe_spec ht
  have hs := Count.prices ht
  have hl := Count.all_low ht
  rw [← frozen_order] at ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hdr,low,hb,ha⟩ := frozen_metadata p hp
  exact mixed_sampled ⟨hdr,low,hb,ha,floors p hp⟩ hv hs hl (h p hp)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.MixedRows.endpoints
