import Reservations.DonorRescue
import Reservations.IsoTodayPaired

/-!
# §13, the exceptional complete-pair events fit the actual primary budgets

No event is omitted from the physical flow. The envelope used by the
comparison is covered by the original upper-slot price, by the
strengthened paired count, or by the original primary count.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity Classical FixedShares DonorTickets SharedBits Isolated
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def billed (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) :=
  primary Z j x s ∨ ∃ k, Adj Z j k ∧ rescue Z j k x s

theorem billed_unprotected (a : billed Z j x s) : ¬(Z j).protectedAt x s := by
  rcases a with pay|⟨k,_,ev⟩
  · exact pay.1
  obtain ⟨i,b,h⟩ := genuine ev
  exact fun t => h.2.2.1 (.inl t)

theorem counted_mono {f g : SharedBits.Event J A}
    (sub : ∀ x s, f x s → g x s) : counted D j f ≤ counted D j g := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 16384)
  apply D.charge_mono
  intro x s
  exact ind_imp (sub x s)

include reg hh
theorem case_empty (hp : Z j = .single p) (un : ¬D.Represented (row p))
    (ev : billed Z j x s) : envelope Z p x s ∨
      (D.height (D.mark p.k) = D.ht p.i ∧ D.PositiveC x s p.k (!p.c)) := by
  rcases ev with pay|⟨k,h,ev⟩
  · exact .inl (.inl pay)
  obtain ⟨q,hq⟩ := h.symm.is_single
  have self := ev.resolve_right (fun c => un (receiving reg hh h p c).1)
  obtain ⟨r,i,b,hp',_,hit,act,place⟩ := self
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  have pos := positive reg hh h hq un hit act
  exact place.elim (fun eq => .inr ⟨eq,pos⟩) (fun nz => .inl (.inr ⟨pos,nz⟩))

theorem empty_bill (hp : Z j = .single p) (off : ¬D.pairedChild j)
    (un : ¬D.Represented (row p)) (raw : J → ℕ) :
    counted D j (billed Z j) ≤ localCount Z raw j := by
  rw [local_single raw p hp]
  by_cases eq : D.height (D.mark p.k) = D.ht p.i
  swap
  · apply le_trans _ (cap reg hh p hp off un (raw j))
    exact counted_mono fun _ _ hit => (case_empty reg hh hp un hit).resolve_right
      (fun h => eq h.1)
  let g := fun x s => ind (billed Z j x s ∧ ¬primary Z j x s)
  have ok (x : Mask A) (s : J → Bool) (hit : g x s ≠ 0) :
      g x s ≤ 1 ∧ D.PositiveC x s p.k (!p.c) ∧
        ¬primary Z j x s ∧ ((Profile.single p).item x s).key ≠ 55 := by
    have both : billed Z j x s ∧ ¬primary Z j x s := by
      by_contra no
      exact hit (ind_zeroP no)
    refine ⟨ind_le_one _,?_,both.2,?_⟩
    · exact (case_empty reg hh hp un both.1).elim
        (slot reg hh p hp off un) And.right
    intro key
    apply billed_unprotected both.1
    rw [hp]
    exact protected_of_identical _ (.inl (code_single p off)) (by rw [key];decide)
  have bb := save_second reg hh p hp off un g ok
  have add : (fun x s => ind (billed Z j x s)) = fun x s => ind (primary Z j x s) + g x s := by
    funext x s
    by_cases a : primary Z j x s <;> simp [g,billed,a,ind]
  simp only [counted,add,D.charge_add,firstCount,un,eq,lt_self_iff_false,
    false_and,↓reduceIte,Nat.cast_ofNat]
  unfold primaryCount at bb
  linarith only [bb]

def Prices (Z : D.Family) (raw : J → ℕ) : Prop :=
  ∀ j (p : D.SinglePair j), Z j = .single p → D.height (D.mark p.k) < D.ht p.i →
    D.Represented (row p) → localCount Z raw j = pairedBudget p

theorem paid (pre : PrimaryRecords Z raw) (rates : Prices Z raw) (h : Adj Z j k) :
    counted D j (billed Z j) ≤ localCount Z raw j := by
  obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) h.facts.1.1
  by_cases yes : D.Represented (row p)
  swap
  · exact empty_bill reg hh hp off yes raw
  by_cases hi : D.height (D.mark p.k) < D.ht p.i
  · rw [rates j p hp hi yes]
    apply le_trans _ (paired_count reg hh hp off hi yes)
    apply counted_mono
    rintro x s (a|⟨v,hv,event⟩)
    · exact .inl a
    exact .inr (active reg hh hv hp (event.resolve_left (ineligible hp yes)))
  apply le_trans _ (initial reg hh raw p hp off (pre.positive j p hp off))
  apply counted_mono
  rintro x s (a|⟨v,hv,event⟩)
  · exact a
  exact (hi (receiving reg hh hv p (event.resolve_left (ineligible hp yes))).2.2).elim

def accounts (reg : D.Regular) (hh : D.Distinct)
    (pre : PrimaryRecords Z raw) (rates : Prices Z raw) :
    Envelopes Z raw (rescue Z) where
  cap := billed Z
  paid := paid reg hh pre rates
  contains := fun _ _ _ a => .inl a
  restore := fun h _ _ a =>
    ⟨(no_primary h a).1,.inr ⟨_,h,a⟩,(no_primary h a).2⟩
  distinct := fun h g ne _ _ => exclusive reg hh h g ne

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.paid
#print axioms Reservations.Selection.System.Transfer.EmptyRow.accounts
