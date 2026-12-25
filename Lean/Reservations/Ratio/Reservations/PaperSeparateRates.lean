import Reservations.TransferSeparateRates
import Reservations.PaperSeparateDouble

/-!
# Checking the double rates against the actual negative entries

All 128 double readouts are covered by the 54 keys listed below.
The integer tests use the original table entries on both states
and orientations. The 33x layouts include the small downward
roundings of negative entries at nominally full keys.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 2400000

def panelKeysD : List ℕ :=
  [1122,1123,1124,1522,1523,1524,1622,1623,1624,2211,2215,2216,2311,2315,
   2316,2411,2415,2416,3242,3243,3244,3342,3343,3344,3442,3443,3444,4232,
   4233,4234,4332,4333,4334,4432,4433,4434,5161,5165,5166,5561,5565,5566,
   5661,5665,5666,6151,6155,6156,6551,6555,6556,6651,6655,6656]

theorem dKeys_listed : ∀ (c f h k : F) (v l r : Bool),
    dKey c f h k v l r ∈ panelKeysD := by decide +kernel

def rateChecks (L : Layout) (C t : Bool) :=
  panelKeysD.all fun k => decide
    (((group L C t).rate k : ℤ) * 50000000000 ≤
      1024 * (if C then probe L t k else probeB L t k))

theorem rates_valid (L : Layout) (C t : Bool) (L3 : 300 ≤ number L) :
    rateChecks L C t = true := by
  cases L <;> first | exact (absurd L3 (by decide)) | cases C <;> cases t <;> decide +kernel

theorem table_rate (L : Layout) (C t : Bool) (L3 : 300 ≤ number L) :
    ∀ k, IsDKey k → ((group L C t).rate k : ℝ) / 1024 ≤
      tableSource L ⟨if C then 0 else 1,0,t,k⟩ := by
  intro k isKey
  have mem : k ∈ panelKeysD := by
    obtain ⟨c,f,h,k,v,l,r,rfl⟩ := isKey
    exact dKeys_listed _ _ _ _ _ _ _
  have h := of_decide_eq_true (List.all_eq_true.mp (rates_valid L C t L3) k mem)
  cases C
  · simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
    rw [table_B_probeB,div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm _ (1024:ℝ)]
    exact_mod_cast h
  simp only [↓reduceIte] at h ⊢
  rw [table_C_probe,div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm _ (1024:ℝ)]
  exact_mod_cast h

end Reservations.Selection.System.Transfer.Separate
#print axioms Reservations.Selection.System.Transfer.Separate.table_rate
