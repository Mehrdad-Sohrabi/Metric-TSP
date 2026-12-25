import Reservations.DonorAdvanceArchive
import Reservations.DonorAdvanceReverse

/-! # §13. Realization and complete-group payment for an arbitrary low double layout -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open DoubleSheet LowerPanel LocalBits
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {f : Style}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)


def menu (B : ResidualPair D (row p)) (l : Layout) : Menu (A:=A) :=
  ((l.style.sheet (own p)).plan (if l.reversed then B.swap else B)).menu

variable (good : Boost p)
include reg hh good
theorem labels : Labels p B (Style.sheet f (own p)) := by
  have tw := good.2.1
  have cat := ((cat_zero tw.repr).mpr good.1).symm
  have off : (if own p then 130 else 0) = offset p := by
    have h : D.ht p.i < D.height (D.mark p.k) := good.1
    have off : ¬high p := h.ne'
    simp [offset,own,h.le,off]
  have lt := low_side reg hh B good.1
  have top := first_distinct reg hh B tw
  have left := (LowerPanel.fstLow B lt good.2.2).distinct hh
  have right := (LowerPanel.sndLow B lt good.2.2).distinct hh
  have t : B.t ≠ B.k := fun e => B.tk.ne (congrArg D.ht e)
  have z : B.z ≠ B.k := fun e => B.zk.ne (congrArg D.ht e)
  obtain ⟨u,v,u',v',w⟩ := Style.tags f (own p)
  exact ⟨ordinary_match reg hh tw cat off u top left.symm t (decide_eq_false B.tk.not_gt).symm,
    ordinary_match reg hh tw cat off v left.symm top t.symm (decide_eq_true B.tk).symm,
    ordinary_match reg hh tw cat off u' top right.symm z (decide_eq_false B.zk.not_gt).symm,
    ordinary_match reg hh tw cat off v' right.symm top z.symm (decide_eq_true B.zk).symm,
    complete_match reg hh tw cat off w⟩

theorem affordable (f : Style) :
    Affordable p f.cap (Style.sheet f (own p)).record := by
  obtain ⟨lo,tw,no⟩ := good
  have un := upper_absent reg hh lo tw
  have lt : D.ht p.i < D.height (D.mark p.k) := lo
  have z := (cat_zero tw.repr).mpr lo
  cases f <;> by_cases yes : D.Represented (D.mark p.i) <;>
    norm_num [Affordable,Style.sheet,Style.rowData,Style.cap,own,
      base,z,TwoFlows.rho,designation,debit,lt,lt.not_gt,yes,un,tw.repr,sourceTarget,
      tw,targets,no]


variable {l : Layout}

theorem realizes : Realizes p l.style.cap (menu B l) := by
  have m := Style.listed l.style (own p)
  rw [←col reg hh good] at m
  exact (valid hh good.2.1 (Style.positions l.style (own p)) (labels reg hh good) m
    (affordable reg hh good l.style)).realizes hh

theorem rate : DoubleSheet.Rate p (menu B l) (1024 + l.style.excess) := by
  intro i b owner see
  rw [menu,q_lookup hh _ _ owner see,col reg hh good]
  exact Style.complete l.style (own p)

variable (fit : LowerPanel.Fits B l)
include fit

theorem charge (adj : Adj Z j k) (hz : Z j = .single p) (hk : Z k = .single q)
    (qi : q.i = i) (edge : D.mark j = D.mark k + D.value i b) :
    ticks D (QSingle.excessEvent Z p k i b) ≤ (l.style.excess : ℝ) := by
  have lt := low_side reg hh B good.1
  have lo := good.1
  refine le_trans (b:=(l.extra:ℝ)) ?_ (by exact_mod_cast l.excess_count)
  cases l
  · exact QDouble.bound B reg hh adj hz hk qi edge lo fit (by
        rintro (_|i)
        · exact value_below_of_lt _ lt
        exact mark_low B lt i)
      (fun z => z ∘ some ∘ some) (fun z => z none) (fun z => z (some none))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 2 (by norm_num)
  · rename_i m
    obtain ⟨fr,e⟩ := fit
    exact QDouble.bound B reg hh adj hz hk qi edge lo fr (by
        rintro (_|i)
        · exact value_below_of_lt _ lt
        exact below_base B i)
      (fun z => z ∘ some) (fun z => z none) (fun z => m.read (z ∘ some))
      (fun _ => rfl) (fun _ => rfl) (fun x => by rw [e,read_M]; rfl) 4 (by norm_num)
  · rename_i a opp
    obtain ⟨fr,e⟩ := fit
    exact QDouble.bound B reg hh adj hz hk qi edge lo fr (mark_low B lt) (fun z => z ∘ some)
      (fun z => a.read (z ∘ some) + if opp then z none else 0) (fun z => z none)
      (fun _ => rfl) (fun x => by
        change a.read (observe (LowerPanel.base B) x) + (if opp then x (D.mark p.i) else 0) = _
        rw [←read_X,←e]
        cases opp
        · simp
        simp only [ite_true,←map_add,D.mark_partner,Bool.not_not]) (fun _ => rfl) 4 (by norm_num)
theorem complete {n : J → ℕ} (v : LocalMenus Z n M) (a : Adj Z j k)
    (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q) (rq : D.Represented (row q))
    (t : q.i = i) (m : M j = menu B l) :
    priced Z M j k i b ∧ priced Z M k j i b := by
  have E := edge reg hh a p q e
  have y := E.flip.owner hh t
  rw [t] at y
  obtain ⟨mem,r,flag⟩ := v.partner reg hh a e hp hq good.2.1.repr rq t
  have paid : DoubleSheet.Rate p (M j) (1024 + l.style.excess) := m.symm ▸ rate reg hh good
  obtain ⟨u,w⟩ := paid y ⟨k,e⟩ _ mem r flag
  have x := charge reg hh good fit a hp hq t e
  have z := (QSingle.charge_split reg hh a e p).trans (add_le_add (le_refl _) x)
  unfold priced quote
  exact ⟨z.trans (by exact_mod_cast w),flip_price.trans (z.trans (by exact_mod_cast u))⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.complete
