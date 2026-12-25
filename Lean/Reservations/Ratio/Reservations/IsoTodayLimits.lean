import Reservations.IsoTodayLink
import Reservations.IsoTodayCosts
import Reservations.PaperZeroPath
/-!
# §13, isolated owner limits for the first Hall flow

All three bounds are uniform in the endpoint at the other side of a
type-zero boundary. The first two bounds use the given owner prices.
The last uses the actual primary count, while the nominal count and
the source allocations conditional on it remain unchanged.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {q : D.SinglePair j}
    (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q) (hp : ¬D.pairedChild j)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)

include reg hh hz hp hg

theorem once (lo : D.ht q.i < D.height (D.mark q.k)) (off : ¬ paired q)
    (B : LowerPair q) (anomaly : D.mark B.u = D.value q.i (!q.b) + D.mark B.t) :
    ZeroData.Limit Z j 640 := by
  rintro y ⟨i,b⟩ bd
  exact (mul_le_mul_of_nonneg_left (mass_le_charge reg hh hz hp bd)
    (by norm_num : (0:ℝ) ≤ 16384)).trans
    (once_estimate reg hh hg (boundary_actual reg hh bd q) lo off B anomaly)

theorem unrepresented (tw : twice D (row q)) (hi : D.height (D.mark q.k) = D.ht q.i)
    (un : ¬D.Represented (D.mark q.k)) (off : ¬D.Represented (D.mark q.i)) :
    ZeroData.Limit Z j 640 := by
  rintro y ⟨i,b⟩ bd
  exact (mul_le_mul_of_nonneg_left (mass_le_charge reg hh hz hp bd)
    (by norm_num : (0:ℝ) ≤ 16384)).trans
    (unrepresented_estimate reg hh hg (boundary_actual reg hh bd q) tw hi un off)

theorem represented (tw : twice D (row q)) (hi : D.height (D.mark q.k) = D.ht q.i)
    (yes : D.Represented (D.mark q.k)) {N L : ℝ} (allow : 720 ≤ L)
    (cap : counted D j (promoted q (primary Z j)) ≤ N) :
    ZeroData.Limit Z j (L + (N - primaryCount Z j) / 2) := by
  rintro y ⟨i,b⟩ bd
  exact effective_limit allow
    ((live_joint reg hh hz hp bd hg tw hi yes).trans (add_le_add_left cap _))

theorem represented_without_partner (tw : twice D (row q))
    (hi : D.height (D.mark q.k) = D.ht q.i) (yes : D.Represented (D.mark q.k))
    (off : ∀ y i b, ZeroData.boundary D j y (i,b) → W q ≠ D.value i (!b)) :
    ZeroData.Limit Z j 640 := by
  rintro y ⟨i,b⟩ bd
  exact live_off reg hh hz hp bd hg tw hi yes (off _ _ _ bd)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.once
#print axioms Reservations.Selection.System.Transfer.Isolated.unrepresented
#print axioms Reservations.Selection.System.Transfer.Isolated.represented
