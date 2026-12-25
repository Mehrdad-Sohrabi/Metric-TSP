import Reservations.DonorNextDouble
import Reservations.DonorNextPairedLink

/-! # §13. Decoding metadata for the five positions of a double record -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace DoubleSheet

/-- With two representations the equal-top bit is never consulted. -/
def conforms (v : Port) (c d : ℕ) (r : Role) (f l : Bool) : Prop :=
  v.role = r ∧ v.represented = f ∧ v.cat = c ∧ v.reps = 2 ∧ v.offset = d ∧
  v.lower = l ∧ v.highDouble = (c == 5)

include reg hh
theorem good {v : Port} {c d : ℕ} {l : Bool} {t : J}
    (tw : twice D (row p)) (cat : c = category p) (off : d = offset p)
    (tag : conforms v c d (role p i t)
      (if t = i then true else if p.i = i then decide (D.Represented (D.mark p.i)) else false) l)
    (bit : t ≠ i → l = decide (D.ht i < D.ht t)) : Matches p i t v := by
  obtain ⟨label,f,a,r,os,lb,hd⟩ := tag
  refine ⟨label,f,?_,a.trans cat,by rw [r,ite_eq_left tw],os.trans off,
    fun h => lb.trans (bit h),fun _ h => (h tw).elim,?_⟩
  · rw [hd,cat,beq_iff_eq,cat_five tw.repr]
    exact id
  intro e
  exact (one_main reg hh (cat_two e).1 tw).elim

theorem complete_match {v : Port} {c d : ℕ}
    (tw : twice D (row p)) (cat : c = category p) (off : d = offset p)
    (tag : conforms v c d .Q true false) (y : J) :
    Matches p y y v := by
  apply good reg hh tw cat off (l:=false) (by simpa [role] using tag)
  exact fun n => (n rfl).elim

theorem ordinary_match {v : Port} {c d : ℕ} {l : Bool} {t : J}
    (tw : twice D (row p)) (cat : c = category p) (off : d = offset p)
    (tag : conforms v c d .R false l) (p₁ : p.i ≠ i) (p₂ : p.i ≠ t) (ne : t ≠ i)
    (bit : l = decide (D.ht i < D.ht t)) : Matches p i t v := by
  apply good reg hh tw cat off (l:=l) (by simpa [role,p₁,p₂,ne] using tag)
  exact fun _ => bit

end DoubleSheet

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.DoubleSheet.good
