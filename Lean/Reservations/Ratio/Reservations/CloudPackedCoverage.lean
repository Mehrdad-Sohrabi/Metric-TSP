import Reservations.UltraPairing
import Reservations.UltraFixed

/-!
The historical scalar jobs used every row for E03, and the original
`Count.keep` filter for E00 and E04. Preserve those exact row sets,
including the 33 rows outside the smaller active set. The packed checker
uses the same endpoint and derives the same analytical conclusion.
-/
namespace Reservations.Exterior.CertKernel.Ultra
open PanelChart Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000

def retainedRows (full : Bool) (s : ℕ) : List Count.Row :=
  if full then Count.rows s else (Count.rows s).filter Count.keep

def Retained (E : Endpoint) (T : Packed) (full : Bool) (s : ℕ) : Prop :=
  ∀ r ∈ retainedRows full s, check E T s r = true

def RetainedSegment (E : Endpoint) (T : Packed) (full : Bool) (lo len : ℕ) : Prop :=
  ∀ s : ℕ, lo ≤ s → s < lo + len → Retained E T full s

variable {E : Endpoint} {T : Packed} {full : Bool} {s lo len : ℕ}

theorem Retained.payoff (h : Retained E T full s) (tables : Tables E T)
    {v : Knot} (ok : ValidInput E v)
    {M d q₂ q₃ : ℝ} (adm : Sample 0 s M d q₂ q₃)
    (z : Fin 8 → ℝ) (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i,z i = 1)
    {r : Count.Row} (hr : r ∈ retainedRows full s) :
    0 ≤ r.real.dot (Count.payoff v M (meshExit 0 s q₂ q₃) (meshMean 0 s d q₂ q₃) d q₂ q₃ z) := by
  have ch := h r hr
  have ht : 0 < r.total := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ch).1
  exact check_implies raw_sound ok adm z hz hz1 (tables.rep r ht) ch

theorem Retained.core (h : Retained E T full s) : Ultra.core E T s = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨hr,ha⟩ := List.mem_filter.mp hr
  apply h r
  unfold retainedRows
  split
  · exact hr
  · refine List.mem_filter.mpr ⟨hr,?_⟩
    exact Nat.blt_eq.mpr (lt_of_lt_of_le (Nat.blt_eq.mp ha) (Nat.le_add_right _ _))

theorem RetainedSegment.single (h : Retained E T full s) :
    RetainedSegment E T full s 1 := by
  intro t ht hb
  exact (show s = t by omega) ▸ h

theorem RetainedSegment.join (lo a b : ℕ) (ha : RetainedSegment E T full lo a)
    (hb : RetainedSegment E T full (lo+a) b) : RetainedSegment E T full lo (a+b) := by
  intro t ht ht'
  by_cases h : t < lo+a
  · exact ha t ht h
  · exact hb t (by omega) (by omega)

theorem RetainedSegment.segment (h : RetainedSegment E T full lo len) :
    Segment E T lo len := fun t ha hb => Or.inr (h t ha hb).core

theorem fast_check (r : Count.Row) (ht : 0 < r.total)
    (h : Quick.pointCheck E T s r.bands = true) : check E T s r = true :=
  numeric_to_check r (Quick.yes h) ht rfl

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.Retained.payoff
#print axioms Reservations.Exterior.CertKernel.Ultra.RetainedSegment.segment
