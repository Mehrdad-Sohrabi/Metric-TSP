import Reservations.DonorNextHighCatalogue

/-! # §13. Reading the high single sheet on the actual donor flags -/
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


namespace HigherOne

def pickBand (u l sh o : Bool) (n : ℕ) : Band :=
  if u then
    if l then (if o then (if n ≤ 1600 then .both1 else .both2) else .both0)
    else if sh then (if o then (if n ≤ 1600 then .short1 else .short2) else .short0)
    else (if o then (if n ≤ 1600 then .long1 else .long2) else .long0)
  else if l then
    (if o then (if n ≤ 1600 then .full1 else if n ≤ 1792 then .full2 else .full3) else .full0)
  else (if o then (if n ≤ 1600 then .bare1 else if n ≤ 1792 then .bare2 else .bare3) else .bare0)

def tariff (n : ℕ) : ℕ := if n ≤ 1600 then 1120 else if n ≤ 1792 then 1088 else 1056

def band (p : D.SinglePair j) (n : ℕ) :=
  pickBand (EmptyRow.col p) (decide (D.Represented (D.mark p.i))) (decide (shortUpper p))
    (decide (owned p)) n

theorem selected (u l sh o : Bool) (n : ℕ) (bounds : n ≤ if o then (if u then 1792 else 1856) else 768) :
    let c := (pickBand u l sh o n).code
    c.col = u ∧ c.has = o ∧ n ≤ c.cap ∧ c.tariff = tariff n ∧
    c.off = (if l then 130 else if u && sh then 52 else 0) ∧
    c.name = (if u then 158 else 369) ∧ c.source =
      (if u && l then 400 else if u && sh then 464 else if !u && l then 448 else 512) ∧
    c.debit = (if l then 112 else if u && sh then 35 else 0) := by
  cases u <;> cases l <;> cases sh <;> cases o <;> simp only [pickBand,tariff,Bool.false_eq_true,
    Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,↓reduceIte] at *
  all_goals split_ifs <;> simp [Band.code] <;> omega

def Limit (p : D.SinglePair j) (n : ℕ) :=
  n ≤ if decide (owned p) then (if EmptyRow.col p then 1792 else 1856) else 768

variable {n : ℕ}
structure ValidCode (p : D.SinglePair j) (n : ℕ) (c : Code) : Prop where
  col : c.col = EmptyRow.col p
  has : c.has = decide (owned p)
  cap : n ≤ c.cap
  rate : c.tariff = tariff n
  off : c.off = offset p
  name : designation p = c.name
  source : base p n = n - debit p - c.source
  deb : debit p = c.debit

theorem code (hi : high p) (rep : D.Represented (row p))
    (once : ¬twice D (row p)) (lim : Limit p n) : ValidCode p n (band p n).code := by
  have specs := selected (EmptyRow.col p) (decide (D.Represented (D.mark p.i)))
    (decide (shortUpper p)) (decide (owned p)) n lim
  obtain ⟨u,o,f,t,off,name,src,d⟩ := specs
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  refine ⟨u,o,f,t,?_,?_,?_,?_⟩
  · unfold band
    rw [off]
    by_cases yes : D.Represented (D.mark p.k) <;> by_cases low : D.Represented (D.mark p.i) <;>
      by_cases sh : shortUpper p <;> simp [offset,hi,eq,yes,low,sh,EmptyRow.col]
  · unfold band
    rw [name]
    by_cases yes : D.Represented (D.mark p.k) <;>
      norm_num [designation,eq,yes,EmptyRow.col]
  · unfold band
    rw [src]
    by_cases yes : D.Represented (D.mark p.k) <;> by_cases low : D.Represented (D.mark p.i) <;>
      by_cases sh : shortUpper p <;>
      norm_num [base,(cat_five rep).mpr hi,rep,once,sourceTarget,targets,eq,yes,low,sh,EmptyRow.col]
  unfold band
  rw [d]
  by_cases yes : D.Represented (D.mark p.k) <;> by_cases low : D.Represented (D.mark p.i) <;>
    by_cases sh : shortUpper p <;> norm_num [debit,rep,once,eq,yes,low,sh,EmptyRow.col]

theorem ValidCode.price {b : Band} (a : ValidCode p n b.code) :
    Affordable p n b.sheet.record := by
  obtain ⟨u,v⟩ := b.charges
  have t : (n:ℝ) ≤ b.code.cap := by exact_mod_cast a.cap
  have x : (b.code.cap:ℝ) + 443 ≤
      b.sheet.record.cost.one + (b.code.source:ℝ) + b.code.name := by exact_mod_cast u
  have y : 2 * (b.code.cap:ℝ) ≤
      b.sheet.record.cost.two + 2 * ((b.code.source:ℝ) + b.code.debit) := by exact_mod_cast v
  unfold Affordable
  rw [a.source,TwoFlows.rho,a.deb,a.name]
  constructor <;> linarith only [t,x,y]

end HigherOne

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HigherOne.code
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HigherOne.ValidCode.price
