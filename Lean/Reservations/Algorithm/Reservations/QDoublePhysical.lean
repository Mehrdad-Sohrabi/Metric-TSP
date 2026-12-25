import Reservations.QDoubleCombine
import Reservations.PrimaryLocalLow
/-! # §13. The owner's count and the cost of the exceptional Q incidences on the same coordinates -/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel FixedShares
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht P.k) (no : ¬ paired q) (hz : Z j = .single q)


    {k idx : J} {side : Bool} {q' : D.SinglePair k}
    (adj : Adj Z j k) (hk : Z k = .single q')
    (qi : q'.i = idx) (edge : D.mark j = D.mark k + D.value idx side)
    (lo : D.ht q.i < D.height (D.mark q.k))
open QDouble FixedShares PartnerCharge SharedBits
def FitsCharge (Z : D.Family) (q : D.SinglePair j) (k idx : J) (side : Bool) : Prop :=
  ticks D (QSingle.excessEvent Z q k idx side) ≤ 48 ∨
  remainingCount Z q + ticks D (QSingle.excessEvent Z q k idx side) ≤ 1792
theorem fits_physical {m n : ℕ} (u : remainingCount Z q ≤ (m:ℝ))
    (v : ticks D (QSingle.excessEvent Z q k idx side) ≤ (n:ℝ)) (c : fits m n) :
    FitsCharge Z q k idx side := by
  rcases c.2 with a|a
  · exact .inl (v.trans (by exact_mod_cast a))
  exact .inr ((add_le_add u v).trans (by exact_mod_cast a))
include reg hh adj hk qi edge lo lt no hz
theorem fits_aligned (a b : Slot)
    (e : D.value q.i q.b = X P a) (e' : D.value q.i (!q.b) = X P b) :
    FitsCharge Z q k idx side := by
  refine fits_physical (bound_aligned P reg hh lt no hz a b e e') ?_ (match_aligned a b)
  exact QDouble.bound P reg hh adj hz hk qi edge lo (fresh_base P hh) (below_base P) id a.read
    (fun z => a.read z + b.read z) (fun _ => rfl)
    (fun x => by rw [e,read_X]) (fun x => by rw [←D.partner q.i q.b,map_add,e,e',read_X,read_X]) 8 (by norm_num)

theorem fits_one (a : Slot) (opp : Bool)
    (e : D.value q.i (if opp then !q.b else q.b) = X P a)
    (fr : D.Fresh (adjoin (D.mark q.i) (base P))) :
    FitsCharge Z q k idx side := by
  refine fits_physical (bound_one P reg hh lt no hz a opp e fr) ?_ (match_one a opp)
  exact QDouble.bound P reg hh adj hz hk qi edge lo fr (mark_low P lt) (fun z => z ∘ some)
    (fun z => a.read (z ∘ some) + if opp then z none else 0) (fun z => z none)
    (fun _ => rfl) (fun x => by
      change a.read (observe (base P) x) + (if opp then x (D.mark q.i) else 0) = _
      rw [←read_X,←e]
      cases opp
      · simp
      simp only [ite_true,←map_add,D.mark_partner,Bool.not_not]) (fun _ => rfl) 4 (by norm_num)

theorem fits_marked (m : Mark) (e : D.mark q.i = M P m)
    (fr : D.Fresh (adjoin (D.value q.i q.b) (base P))) :
    FitsCharge Z q k idx side := by
  refine fits_physical (bound_marked P reg hh lt no hz m e fr) ?_ (match_mark m)
  exact QDouble.bound P reg hh adj hz hk qi edge lo fr (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact below_base P i)
    (fun z => z ∘ some) (fun z => z none) (fun z => m.read (z ∘ some))
    (fun _ => rfl) (fun _ => rfl) (fun x => by rw [e,read_M]; rfl) 4 (by norm_num)

theorem fits_both (fr : D.Fresh (adjoin (D.value q.i q.b) (adjoin (D.mark q.i) (base P)))) :
    FitsCharge Z q k idx side := by
  refine fits_physical (bound_both P reg hh lt no hz fr) ?_ (match_both)
  exact QDouble.bound P reg hh adj hz hk qi edge lo fr (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact mark_low P lt i)
    (fun z => z ∘ some ∘ some) (fun z => z none) (fun z => z (some none))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 2 (by norm_num)


end Reservations.Selection.System.Transfer.LowerPanel
#print axioms Reservations.Selection.System.Transfer.LowerPanel.fits_one
