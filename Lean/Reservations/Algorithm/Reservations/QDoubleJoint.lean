import Reservations.QDoublePhysical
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
include reg hh adj hk qi edge lo no hz
theorem joint_counts (tw : twice D (row q)) : FitsCharge Z q k idx side := by
  obtain ⟨P⟩ := tw.pair
  have top : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (below_of_top_lt (D.top _ _) lo)
  have lt : D.ht q.i < D.ht P.k := lo.trans_eq (D.unique_top top P.top)
  rcases span_or_fresh (fresh_base P hh) (D.mark_below q.i) with ⟨w,e⟩|fr
  · rcases span_or_fresh (fresh_base P hh) (D.value_below q.i q.b) with ⟨v,h⟩|fx
    · have h' : D.value q.i (!q.b) = combination (base P) (v + w) := by
        rw [map_add,←e,←h,D.mark_partner]
      obtain ⟨a,eq⟩ := slot_span P hh lt no _ v h
      obtain ⟨b,eq'⟩ := slot_span P hh lt no _ _ h'
      exact fits_aligned P reg hh lt no hz adj hk qi edge lo a b eq eq'
    obtain ⟨m,eq⟩ := mark_span P hh lt no _ e
    exact fits_marked P reg hh lt no hz adj hk qi edge lo m eq fx
  rcases span_or_fresh fr (D.value_below q.i q.b) with ⟨w,e⟩|bothFresh
  swap
  · exact fits_both P reg hh lt no hz adj hk qi edge lo bothFresh
  change D.value q.i q.b = ∑ i, w i • adjoin (D.mark q.i) (base P) i at e
  rw [Fintype.sum_option] at e
  change D.value q.i q.b = w none • D.mark q.i + combination (base P) (w ∘ some) at e
  rcases binary (w none) with bit|bit
  · rw [bit,zero_smul,zero_add] at e
    obtain ⟨a,eq⟩ := slot_span P hh lt no _ _ e
    exact fits_one P reg hh lt no hz adj hk qi edge lo a false eq fr
  rw [bit,one_smul] at e
  have e' := cancel_left e
  rw [D.mark_partner] at e'
  obtain ⟨a,eq⟩ := slot_span P hh lt no _ _ e'
  exact fits_one P reg hh lt no hz adj hk qi edge lo a true eq fr
#print axioms joint_counts
end Reservations.Selection.System.Transfer.LowerPanel
