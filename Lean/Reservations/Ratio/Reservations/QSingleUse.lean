import Reservations.QSingleCost

/-! # §13. Apply each single Q tariff in both directions -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical SharedBits DonorTickets PartnerCharge
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j k i : J} {b : Bool} {Z : D.Family} {raw : J → ℕ}
  {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
  (reg : D.Regular) (hh : D.Distinct) (v : LocalMenus Z raw M)
  (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
  (hp : Z j = .single p) (hq : Z k = .single q)
  (rp : D.Represented (row p)) (rq : D.Represented (row q))
  (t : q.i = i)

def quote (M : J → Menu (A:=A)) (j k : J) (a : A) :=
  ((M j).pick a).side.port.weight ((M k).pick a).side.port

def priced (Z : D.Family) (M : J → Menu (A:=A)) (j k i : J) (b : Bool) :=
  ticks D (remainder Z (omitAt Z) j k i b) ≤ (quote M j k (D.value i b) : ℝ)

theorem flip_price :
    ticks D (remainder Z (omitAt Z) k j i b) ≤ ticks D (remainder Z (omitAt Z) j k i b) :=
  ticks_mono fun _ _ z => z.flip

def RateSingles (Z : D.Family) (M : J → Menu (A:=A)) :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
  ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
    D.Represented (row p) → D.Represented (row q) → q.i = i →
    low p → ¬twice D (row p) → ¬paired p → QSingle.Rated p (M j)

include reg hh v h e hp hq rp rq t

theorem LocalMenus.partner :
    let P := ((M k).pick (D.value i b)).side.port
    P ∈ checkedColumns.ports (EmptyRow.col p) ∧ P.role = .P ∧ P.represented = true := by
  have E := edge reg hh h p q e
  have y := E.flip.owner hh t
  have P := (v.match_at reg hh h.symm hq rq p E.flip.slot).2.atP t (E.flip.p_exclusive hh t)
  rw [decide_eq_true (y ▸ rp)] at P
  have mem := (v.localData reg hh).listedAt h.symm ((marked_iff hq).mpr rq)
  have col : column Z j = EmptyRow.col p := by rw [column,hp]; rfl
  rw [←column_eq reg hh h,col] at mem
  change (LocalMenus.picks (D:=D) M k j).side.port ∈ _ at mem
  rw [LocalMenus.picks,E.flip.label] at P mem
  exact ⟨mem,P⟩

theorem LocalMenus.low_single (lo : low p) (once : ¬twice D (row p)) (a : RateSingles Z M) :
    priced Z M j k i b ∧ priced Z M k j i b := by
  have E := edge reg hh h p q e
  by_cases mate : paired p
  · have price := (v.localData reg hh).complete_tariff reg hh (v.aligned reg hh) h e hp hq rp rq t lo.ne'
    have bound := CompleteIncidence.low_paired_1024 reg hh h hp hq t (E.flip.p_ne hh t) lo mate once e
    change 1024 ≤ (LocalMenus.picks (D:=D) M j k).side.port.weight
        (LocalMenus.picks (D:=D) M k j).side.port ∧
      1024 ≤ (LocalMenus.picks (D:=D) M k j).side.port.weight
        (LocalMenus.picks (D:=D) M j k).side.port at price
    simp only [LocalMenus.picks,E.label,E.flip.label] at price
    unfold priced quote
    exact ⟨bound.trans (by exact_mod_cast price.1),flip_price.trans (bound.trans (by exact_mod_cast price.2))⟩
  obtain ⟨m,r,y⟩ := v.partner reg hh h e hp hq rp rq t
  have z := a h e p q hp hq rp rq t lo once mate
  have u := z.price reg hh h hp hq t e lo once mate m r y
  exact ⟨u.2,flip_price.trans u.1⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LocalMenus.low_single
