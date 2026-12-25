import Reservations.DonorAdvancePayment

/-! # §13. Reserve room for the partner before paying the opposite upper edge

A low paired double may already be paying a D incidence. Keep a
reserve for all such payments, and release only the remainder at the
unique opposite incidence (upper or lower).
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)

def reserve (Z : D.Family) (j : J) : SharedBits.Event J A := fun x s =>
  ∃ k, Adj Z j k ∧ omitAt Z j k x s

def target (Z : D.Family) (j k : J) : Prop :=
  ∃ p : D.SinglePair j, Z j = .single p ∧ lowPair p ∧ twice D (row p) ∧
    ∃ i b, D.mark p.k + D.mark p.i = D.value i (!b) ∧
      (singletonRow D j k = D.value i b ∨ row p = singletonRow D j k + D.value i b)

def cost (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  if target Z j k then max (pay Z raw j k)
    (surplus Z (Isolated.revise Z (count Z raw)) j - ticks D (reserve Z j))
  else pay Z raw j k

theorem more (Z : D.Family) (raw : J → ℕ) (j k : J) :
    pay Z raw j k ≤ cost Z raw j k := by
  unfold cost
  split
  · exact le_max_left ..
  exact le_rfl

theorem compare (Z : D.Family) (raw : J → ℕ) (j k : J) :
    adjusted Z (cost Z raw) j k ≤ adjusted Z (pay Z raw) j k :=
  sub_le_sub_left (add_le_add (more ..) (more ..)) _

theorem nonnegative (Z : D.Family) (j : J) : 0 ≤ ticks D (reserve Z j) := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 32768)
  rw [← D.mean_const 0]
  exact D.mean_mono fun _ _ => ind_nonneg _

include reg hh in
theorem unique [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (a : target Z j k) (c : target Z j l) (ne : k ≠ l)
    (adj : Adj Z j k) (adj' : Adj Z j l) : False := by
  obtain ⟨p,hp,_,tw,i,b,v,y⟩ := a
  obtain ⟨q,hq,_,_,u,d,w,z⟩ := c
  obtain rfl := Profile.single.inj (hp.symm.trans hq)
  obtain ⟨rfl,eq⟩ := value_inj hh (v.symm.trans w)
  have : b = d := by simpa using congrArg Bool.not eq
  subst d
  rcases y with y|y <;> rcases z with z|z
  · exact nonsingleton hh ne (y.trans z.symm)
  · exact no_multiple reg hh adj adj' (p:=p) (by rw [y,add_comm]; exact z) hg (.inl tw)
  · exact no_multiple reg hh adj adj' (p:=p) (by rw [z]; exact y) hg (.inl tw)
  exact nonsingleton hh ne (add_right_cancel (y.symm.trans z))

theorem under (a : target Z j k) (c : Adj Z j l) :
    pay Z raw j l ≤ ticks D (reserve Z j) := by
  obtain ⟨p,hp,lo,tw,_⟩ := a
  have off : ¬Boost p := fun t => t.2.2 lo.2
  have bad : ¬RSingle.Eligible p := fun t => t.2.1 tw
  have no : ¬Receives Z j l := by
    rintro ⟨q,hq,g,_⟩
    obtain rfl := Profile.single.inj (hp.symm.trans hq)
    exact off g
  rw [pay,dite_eq_right (unchanged hp off),HighRebate.cost,
    Turning.original hp (fun h => h.2 tw),RSingle.paid,RSingle.none hp bad,
    add_zero,credits,bonus,ite_eq_right no,add_zero]
  refine max_le (ticks_mono fun _ _ u => ⟨l,c,u⟩) ?_
  apply ticks_mono
  intro x s v
  obtain ⟨w,hw,g⟩ := HighRebate.eligible v
  obtain rfl := Profile.single.inj (hp.symm.trans hw)
  exact (bad g).elim

theorem limit (a : target Z j k) (c : Adj Z j l) (off : ¬target Z j l)
    (h : pay Z raw j k + pay Z raw j l ≤ surplus Z (Isolated.revise Z (count Z raw)) j) :
    cost Z raw j k + cost Z raw j l ≤ surplus Z (Isolated.revise Z (count Z raw)) j := by
  rw [cost,cost,ite_eq_left a,ite_eq_right off,←max_add_add_right]
  exact max_le h (by linarith only [under (raw:=raw) a c])

include reg hh
theorem splits [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw) :
    Splits Z (Isolated.revise Z (count Z raw)) (cost Z raw) := by
  have h := Adaptive.splits reg hh hg pre
  constructor
  · intro j k a
    exact (h.nn a).trans (more ..)
  · intro j k a
    unfold cost
    split
    · exact max_le (h.one a) (sub_le_self _ (nonnegative Z j))
    exact h.one a
  intro j k l a c ne
  by_cases u : target Z j k
  · exact limit u c (fun v => unique reg hh hg u v ne a c) (h.two a c ne)
  by_cases v : target Z j l
  · rw [add_comm]
    exact limit v a u (h.two c a ne.symm)
  simpa only [cost,ite_eq_right u,ite_eq_right v] using h.two a c ne

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay.splits
