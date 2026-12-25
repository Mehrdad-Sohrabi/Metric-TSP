import Reservations.DonorHallWords
import Reservations.PrimaryLocalShift

/-!
# From individual endpoint histograms to the path part of the donor allocation

This file uses the real live event and the two actual SinglePair profiles.
An endpoint may give any upper test, provided it contains the actual event.
The other side is allowed to use different additional rows and signs.
No assumption on the distribution of an entire word is required.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets SharedBits
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {i j k l : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}

theorem Adj.is_single (h : Adj Z j k) : ∃ p : D.SinglePair j, Z j = .single p := by
  have a := h.facts.1.1
  cases hz : Z j with
  | empty n => rw [hz,code_empty] at a; contradiction
  | single p => exact ⟨p,rfl⟩
  | double u => rw [hz] at a; have := code_double u; omega

theorem Adj.actual_path (h : Adj Z j k) : representedPath D j := by
  obtain ⟨q,_⟩ := h.symm.is_single
  obtain ⟨i,b,r⟩ := linked_repr h.link
  exact ⟨k,⟨q.k,q.i,q.c,q.b,q.earlier,q.pair.trans (add_comm _ _)⟩,
    (i,b),h.facts.2.1.symm,r⟩

def column (Z : D.Family) (j : J) : Bool :=
  match Z j with
  | .single p => decide (D.Represented (D.mark p.k))
  | _ => false

theorem upper_opposite (reg : D.Regular) (hh : D.Distinct)
    (h : Adj Z j k) (p : D.SinglePair j) (q : D.SinglePair k) :
    p.k = q.k ∧ p.c = !q.c := by
  have u : Paths.Uses D p.k j p.c := ⟨_,_,p.earlier,p.pair.trans (add_comm _ _)⟩
  have v : Paths.Uses D q.k k q.c := ⟨_,_,q.earlier,q.pair.trans (add_comm _ _)⟩
  have a := D.inj ((u.lvl reg hh).symm.trans (h.facts.2.1.trans (v.lvl reg hh)))
  obtain ⟨M,d,e⟩ := h.symm.link
  exact ⟨a,Joint.opposed hh e a.symm (q.pair.trans (add_comm _ _)) (p.pair.trans (add_comm _ _))⟩

theorem column_eq (reg : D.Regular) (hh : D.Distinct) (h : Adj Z j k) :
    column Z j = column Z k := by
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨q,hq⟩ := h.symm.is_single
  simp only [column,hp,hq,(upper_opposite reg hh h p q).1]

theorem edgeCount_ticks (hh : D.Distinct) (h : Adj Z j k)
    (e : D.mark j = D.mark k + D.value i b) :
    edgeCount Z j k = ticks D (live Z j k i b) := by
  unfold edgeCount
  rw [sum_eq_single_of_mem (i,b) (mem_univ _)]
  · simp only [demand,h.facts.1,↓reduceIte,ticks,mass]
    ring
  · intro r _ ne
    have no : ¬siteEdge D j k r := by
      intro eq
      obtain ⟨u,v⟩ := value_inj hh (add_left_cancel (eq.2.symm.trans e))
      exact ne (Prod.ext u v)
    simp [demand,no_site_mass Z _ _ _ no]

/-- The only probabilistic input for a single oriented incidence.
The total bound suffices when either record has no histogram. -/
def Marginal (Z : D.Family) (p : D.SinglePair j) (q : D.SinglePair k)
    (P Q : Port) (i : J) (b : Bool) : Prop :=
  ∃ E : SharedBits.Event J A, (∀ x s, live Z j k i b x s → E x s) ∧
    if P.profile.counts.isEmpty || Q.profile.counts.isEmpty then
      ticks D E ≤ P.total
    else SplitTest p q P E

theorem physical_weight (reg : D.Regular) (hh : D.Distinct) (h : Adj Z j k)
    (e : D.mark j = D.mark k + D.value i b) {P Q : Port}
    (hp : P.profile.valid = true) (hq : Q.profile.valid = true)
    (left : Marginal Z p q P Q i b) (right : Marginal Z q p Q P i b) :
    edgeCount Z j k ≤ (P.weight Q:ℝ) := by
  obtain ⟨same,other⟩ := upper_opposite reg hh h p q
  obtain ⟨L,le,lh⟩ := left
  obtain ⟨R,re,rh⟩ := right
  rw [edgeCount_ticks hh h e]
  apply coupled_weight hp hq
  apply coupled_of_split p q same other le (fun x s hit => re x s hit.swap)
  rw [Bool.or_comm] at rh
  split <;> rename_i branch <;> simp only [branch,↓reduceIte] at lh rh <;> exact ⟨lh,rh⟩

/-- The formula used in the manuscript before the incidence bonus.
An individual vertex test only needs its entry in the record table. -/
def residualPrice (p : D.SinglePair j) (n w : ℕ) : ℝ :=
  w * (2112 - TwoFlows.allowance p n) + (2 - (w:ℝ))*TwoFlows.rho p

theorem cost_le (h : Adj Z j k) (hz : Z j = .single p) (raw : J → ℕ)
    {w : ℕ} (hw : Score.validWeight w) :
    stateCost (TwoFlows.reserved Z raw) j w ≤ residualPrice p (firstCount p (raw j)) w := by
  let n := firstCount p (raw j)
  have left : TwoFlows.allowance p n - TwoFlows.rho p ≤ TwoFlows.reserved Z raw j false := by
    rw [TwoFlows.reserved,ite_eq_left h.actual_path,hz]
    exact (TwoFlows.residual p n false).symm.le.trans (le_max_right ..)
  have right : TwoFlows.allowance p n + TwoFlows.rho p ≤ TwoFlows.reserved Z raw j true := by
    rw [TwoFlows.reserved,ite_eq_left h.actual_path,hz]
    exact (TwoFlows.residual p n true).symm.le.trans (le_max_right ..)
  have smaller := le_min left ((sub_le_self _ (TwoFlows.rho_pos p).le).trans
    ((le_add_of_nonneg_right (TwoFlows.rho_pos p).le).trans right))
  change stateCost _ j w ≤ residualPrice p n w
  unfold Score.validWeight at hw
  rcases (show w = 1 ∨ w = 2 by omega) with rfl|rfl <;>
    norm_num only [stateCost,available,residualPrice,Nat.cast_one,Nat.cast_ofNat,
      one_ne_zero,OfNat.ofNat_ne_zero,↓reduceIte,show (2:ℕ) ≠ 1 by decide] <;>
    linarith only [left,right,smaller]

end Reservations.Selection.System.Transfer.FixedShares

namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets SharedBits
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {i j k l : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}

/-- Incidence-level witnesses for the represented component.
The shared column, the relative orientation, the split of the actual
mass and every multi-owner inequality are consequences. -/
structure LocalRecords (Z : D.Family) (raw : J → ℕ) where
  recd : J → Score.Record
  pos : J → J → Score.Pick
  listed : ∀ {j k}, Adj Z j k → recd j ∈ Score.actual.rows (column Z j)
  used : ∀ {j k}, Adj Z j k → pos j k ∈ (recd j).ports
  separate : ∀ {j k l}, Adj Z j k → Adj Z j l → k ≠ l → (pos j k).group ≠ (pos j l).group
  matchable : ∀ {j k}, Adj Z j k →
    (pos j k).side.port.compatible (pos k j).side.port = true
  bins : ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      Marginal Z p q (pos j k).side.port (pos k j).side.port i b
  price : ∀ {j k}, Adj Z j k → ∀ p : D.SinglePair j, Z j = .single p →
    ∀ w : ℕ, Score.validWeight w →
      residualPrice p (firstCount p (raw j)) w +
      w * (Port.credit (column Z j) (pos j k).side.port (pos k j).side.port:ℝ) ≤
        ((recd j).cost.atWeight w:ℝ)

namespace LocalRecords
variable (R : LocalRecords Z raw) (reg : D.Regular) (hh : D.Distinct)

theorem mass_bound (h : Adj Z j k) (reg : D.Regular) (hh : D.Distinct) :
    edgeCount Z j k ≤ ((R.pos j k).side.port.weight (R.pos k j).side.port:ℝ) := by
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨q,hq⟩ := h.symm.is_single
  obtain ⟨i,b,e⟩ := linked_repr h.link
  apply physical_weight reg hh h e (Score.Table.profile (R.listed h) (R.used h))
    (Score.Table.profile (R.listed h.symm) (R.used h.symm)) (R.bins h e p q hp hq)
  exact R.bins h.symm (cancel_right e).symm q p hq hp

def read (R : LocalRecords Z raw) (reg : D.Regular) (hh : D.Distinct) :
    Assignment Z (TwoFlows.reserved Z raw) where
  col := column Z
  row := R.recd
  port := R.pos
  entry := R.listed
  port_mem := R.used
  same := column_eq reg hh
  turn := R.separate
  compatible := R.matchable
  count := fun h => R.mass_bound h reg hh
  vertex := by
    intro j k h w hw
    obtain ⟨p,hp⟩ := h.is_single
    exact (add_le_add_left (cost_le h hp raw hw) _).trans (R.price h p hp w hw)

include R reg hh in
theorem words : Words Z (TwoFlows.reserved Z raw) :=
  words_of_assignment (TwoFlows.nonnegative Z raw) (R.read reg hh)

end LocalRecords
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.LocalRecords.words
