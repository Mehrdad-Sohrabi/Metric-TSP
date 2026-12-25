import Reservations.QDoubleTrace
import Reservations.QSingleUse
import Reservations.DonorNextDoubleRated
/-!
# §13. Lower paired doubles, with both orientations of the full incidence

After the opposite edge is assigned, the extra charge uses exactly
the additional 32 counts above the common inactive budget.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.QDouble
open Finset Parity Classical LocalBits UpperPanel LowerPanel FixedShares SharedBits PartnerCharge
set_option maxHeartbeats 4000000
set_option maxRecDepth 19000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)
    (h : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (lo : D.ht p.i < D.height (D.mark p.k))

include reg hh h hp hq eq e lo
theorem partner_bound (tw : twice D (row p)) (mate : paired p) :
    ticks D (remainder Z (omitAt Z) j k i b) ≤ 1056 := by
  obtain ⟨S⟩ := tw.pair
  have lt := lo.trans_eq (D.unique_top (PortLaw.low_exact reg hh (p:=p) lo) S.top)
  obtain ⟨B,l,s,t⟩ := LowerPanel.Mate.choose_side S hh lt mate
  have u : ticks D (QSingle.excessEvent Z p k i b) ≤ (partner:ℝ) :=
    bound B reg hh h hp hq eq e lo (fresh_base B hh) (below_base B) id
      (fun z => z 0 + z 1) (fun z => z 1)
      (fun _ => rfl) (fun x => by rw [s,t,← D.mark_partner,map_add];rfl)
      (fun x => by rw [s];rfl) 8 (by norm_num)
  rw [partner_value] at u
  norm_num at u
  have a := QSingle.charge_split reg hh h e p
  linarith only [a,u]

open PortLaw
theorem both_sides {M : J → Menu (A:=A)} {raw : J → ℕ} (v : LocalMenus Z raw M)
    (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (tw : twice D (row p)) (mate : paired p)
    (pricedQ : DoubleSheet.Rate p (M j) 1056) :
    PortLaw.priced Z M j k i b ∧ PortLaw.priced Z M k j i b := by
  have E := PortLaw.edge reg hh h p q e
  have mark := E.flip.owner hh eq
  rw [eq] at mark
  obtain ⟨m,r,y⟩ := v.partner reg hh h e hp hq rp rq eq
  obtain ⟨a,b'⟩ := pricedQ mark ⟨k,e⟩ _ m r y
  have u := partner_bound reg hh h hp hq eq e lo tw mate
  unfold PortLaw.priced PortLaw.quote
  exact ⟨u.trans (by exact_mod_cast b'),flip_price.trans (u.trans (by exact_mod_cast a))⟩

end Reservations.Selection.System.Transfer.QDouble
#print axioms Reservations.Selection.System.Transfer.QDouble.both_sides
