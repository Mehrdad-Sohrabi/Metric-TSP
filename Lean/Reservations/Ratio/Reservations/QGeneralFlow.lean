import Reservations.QGeneralHall
import Reservations.DonorNextExactSelection
import Reservations.QSufficient
/-! # §13. Only ordinary/ordinary and category-five complete edges still require quotes -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)


variable {n : J → ℕ} {cost : J → J → ℝ}

def Due (Z : D.Family) (cost : J → J → ℝ) (M : J → Menu (A:=A)) (j k i : J) (b : Bool) :=
  adjusted Z cost j k ≤ (quote M j k (D.value i b):ℝ)

def Outstanding (Z : D.Family) (cost : J → J → ℝ) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      D.Represented (row p) → D.Represented (row q) →
      (Ordinary p q i ∨ (q.i = i ∧ high p)) →
        Due Z cost M j k i b ∧ Due Z cost M k j i b

include reg hh
theorem SheetsExact.book (w : SheetsExact Z raw M) : LocalMenus Z (booked Z raw) M := by
  apply book_menus reg hh w.localMenus
  intro j p hp h
  obtain ⟨B,_,r⟩ := (w p hp h.2.1.repr).doubled h.2.1
  rw [r]
  rfl

theorem SheetsExact.complete (w : SheetsExact Z raw M) (v : LocalMenus Z n M)
    (cover : ∀ {j k}, Adj Z j k → adjusted Z cost j k ≤ adjusted Z (credits Z raw) j k)
    (c : Outstanding Z cost M) : (v.localData reg hh).Additional cost := by
  have pair {j k i b} (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
      (p : D.SinglePair j) (q : D.SinglePair k) (hp : Z j = .single p) (hq : Z k = .single q)
      (rp : D.Represented (row p)) (rq : D.Represented (row q)) (t : q.i = i) :
      Due Z cost M j k i b ∧ Due Z cost M k j i b := by
    have E := edge reg hh h p q e
    have reduce (x : funded Z raw M j k i b ∧ funded Z raw M k j i b) :
        Due Z cost M j k i b ∧ Due Z cost M k j i b :=
      ⟨(cover h).trans x.1, (cover h.symm).trans x.2⟩
    rcases lt_trichotomy (D.ht p.i) (D.height (D.mark p.k)) with lo|hi|hi
    · by_cases tw : twice D (row p)
      · exact reduce (doubles_paid reg hh h e hp hq t v rp rq lo tw
          ((w p hp rp).doubleQ reg hh lo tw))
      exact reduce (paid_both hh h e (v.low_single reg hh h e hp hq rp rq t lo tw w.rateSingles))
    · exact c h e p q hp hq rp rq (.inr ⟨t,hi.symm⟩)
    apply reduce
    apply paid_both hh h e
    have a := (v.localData reg hh).complete_above reg hh (v.aligned reg hh) h e hp hq rp rq t hi
    change ticks D _ ≤ ((LocalMenus.picks (D:=D) M j k).side.port.weight
        (LocalMenus.picks (D:=D) M k j).side.port:ℝ) ∧
      ticks D _ ≤ ((LocalMenus.picks (D:=D) M k j).side.port.weight
        (LocalMenus.picks (D:=D) M j k).side.port:ℝ) at a
    simp only [LocalMenus.picks,E.label,E.flip.label] at a
    exact a
  intro j k i b h e p q hp hq rp rq ne
  have E := edge reg hh h p q e
  have u : Due Z cost M j k i b := by
    by_cases t : q.i = i
    · exact (pair h e p q hp hq rp rq t).1
    by_cases u : p.i = i
    · exact (pair h.symm E.flip.slot q p hq hp rq rp u).2
    exact (c h e p q hp hq rp rq (.inl ⟨u,t,ne⟩)).1
  change _ ≤ ((LocalMenus.picks (D:=D) M j k).side.port.weight (LocalMenus.picks (D:=D) M k j).side.port:ℝ)
  rw [LocalMenus.picks,LocalMenus.picks,E.label,E.flip.label]
  exact u

open PathHall
theorem SheetsExact.flow [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (w : SheetsExact Z raw M) (v : LocalMenus Z n M)
    (cover : ∀ {j k}, Adj Z j k → adjusted Z cost j k ≤ adjusted Z (credits Z raw) j k)
    (splits : Splits Z (Isolated.revise Z n) cost)
    (room : ∀ {j k}, Adj Z j k → ∀ C, enlarged Z (Isolated.revise Z n) j C =
      enlarged Z (Isolated.revise Z raw) j C)
    (c : Outstanding Z cost M) : Words Z (enlarged Z (Isolated.revise Z raw)) := by
  have w := words_with_rebates splits
    ((v.localData reg hh).rebated cost reg hh hg (fun h => (cover h).trans (credit_le ..))
      (v.aligned reg hh) (w.complete reg hh v cover c))
  have ve {j k} (a : Adj Z j k) (w : J → ℕ) :
      vertex (enlarged Z (Isolated.revise Z n)) w j =
      vertex (enlarged Z (Isolated.revise Z raw)) w j := by
    obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    have eq := room a
    simp only [vertex,PathHall.room,eq]
  refine ⟨enlarged_nn _ _,?_,?_,?_⟩
  · intro u hu a b ab ha hb
    simpa only [ve ab,ve ab.symm] using w.two u hu ab ha hb
  · intro u hu a b c ab bc ac ha hb hc
    simpa only [ve ab,ve bc,ve bc.symm] using w.three u hu ab bc ac ha hb hc
  · intro u hu a b c d ab bc cd ac bd ha hb hc hd
    simpa only [ve ab,ve bc,ve cd,ve cd.symm] using w.four u hu ab bc cd ac bd ha hb hc hd


end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.SheetsExact.flow
