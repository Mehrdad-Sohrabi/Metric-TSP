import Reservations.PaperRuleEntry

/-!
# Both upper entries fund the omitted triples of primary rule 3

The hypothesis that the residual row has an owner is used to
deduce layout 200. Its selected ordered representation is identified
with the pair of lower witness slots before inspecting the table.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ResidualPair
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1400000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {r : A} (P : ResidualPair D r) {i : J}

theorem rule_three_funded (hh : D.Distinct) (Z : D.Family) (rest : D.ChildRestriction)
    (low : D.mark i = D.value P.k P.d + D.value P.z P.f)
    (own : ∃ y, D.mark y = r)
    (x : Mask A) (s : J → Bool)
    (active : x (D.mark P.k) = 0)
    (hC : x (D.mark P.t) = 0) (hF : x (D.mark P.z) = 0)
    (same : decide (s P.t = P.e) = decide (s P.z = P.f))
    (opp : x (D.value P.k P.d) ≠ x (D.value P.t P.e))
    (b : Bool) : funded Z P.k b x s := by
  obtain ⟨nd,paired⟩ := P.rule_three_kind hh rest low own
  obtain ⟨v,hv⟩ : ∃ v : D.SinglePair P.k, Z P.k = .single v := by
    cases Z P.k with
    | empty no => exact (no (D.paired_repr _ paired)).elim
    | single v => exact ⟨v,rfl⟩
    | double h => exact (nd h.double).elim
  have code : (Z P.k).code = .l200 := by rw [hv,Profile.code,ite_eq_left paired]
  have equal : x (D.value P.z P.f) = x (D.value P.t P.e) := by
    apply add_left_cancel (a:=x (D.value P.t P.e))
    rw [← map_add,←P.owner,active,double_zero]
  let n := decide (s P.t = P.e)
  let u := x (D.value P.t P.e)
  have symT : D.symbol x s P.t P.e = digit u 0 n := by rw [symbol,hC]
  have symZ : D.symbol x s P.z P.f = digit u 0 n := by rw [symbol,hF,equal,←same]
  have read : (Z P.k).read x s =
      ⟨x (D.value P.k P.d),0,decide (s P.k = v.zero),ruleKey u n⟩ := by
    rw [hv,Profile.read,singlePanel,active,active_bit v.zero P.d active]
    have ne : D.ht P.t ≠ D.ht P.z := fun e => P.distinct hh (D.inj e)
    rcases lt_or_gt_of_ne ne with lt|lt
    · obtain ⟨a,b,c,d⟩ := D.one_unique hh nd v.earlier lt
        (v.pair.trans (add_comm _ _)) (P.owner.trans (add_comm _ _))
      rw [a,b,c,d,symT,symZ]
      rfl
    obtain ⟨a,b,c,d⟩ := D.one_unique hh nd v.earlier lt
      (v.pair.trans (add_comm _ _)) P.owner
    rw [a,b,c,d,symT,symZ]
    rfl
  exact funded_read Z active code read opp b

end Reservations.Selection.System.Transfer.ResidualPair
#print axioms Reservations.Selection.System.Transfer.ResidualPair.rule_three_layout
#print axioms Reservations.Selection.System.Transfer.ResidualPair.rule_three_funded
