import Reservations.TransferGeometry

/-!
# The two type-one tables in Section 13

The expressions use the row r, the mark tops, the actual P incidence
and both possible representations of r. The raw primary count is an
integer argument because the six exceptional records depend on that
count. Every choice of that argument satisfies the ancillary bounds.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity SelectiveScan Classical
set_option maxHeartbeats 1450000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} (q : D.SinglePair j)

/-- In the represented branch with l > k the upper mark uses a' and w.
The index of w is t. -/
def shortUpper : Prop :=
  ∃ p : D.SinglePair q.k, p.k = q.i ∧ D.ht p.i ≤ D.height (row q)

/-- In a short upper representation, the lower slot can be
the partner of the lower slot in one of the two residual pairs.
This changes (α, β) from (352, 88) to (368, 80) without changing
α + 2β. The higher-count exception takes precedence. -/
def oppositeLow : Prop :=
  ∃ (p : D.SinglePair q.k) (k t : J) (d e : Bool), p.k = q.i ∧ D.ht t < D.ht k ∧
    row q = D.value k d + D.value t e ∧ p.i = t

/-- The deletion entry τ, including the two overrides for n = 2. -/
def debit : ℝ :=
  if D.Represented (row q) then
    if D.height (D.mark q.k) < D.ht q.i then
      if D.Represented (D.mark q.i) then 35 else 0
    else if D.ht q.i < D.height (D.mark q.k) then
      if D.Represented (D.mark q.i) then 112 else 0
    else if D.Represented (D.mark q.k) then
      if twice D (row q) then
        if D.Represented (D.mark q.i) then 132 else 66
      else if D.Represented (D.mark q.i) then 112
      else if shortUpper q then 35 else 0
    else if D.Represented (D.mark q.i) then 112 else 0
  else 0

theorem debit_range : 0 ≤ debit q ∧ debit q ≤ 200 := by
  unfold debit
  split_ifs <;> norm_num

theorem debit_count (reg : D.Regular) (hh : D.Distinct) : LossCount q (debit q) := by
  have zero : LossCount q 0 := .inl (.inl le_rfl)
  have lower (le : D.ht q.i ≤ D.height (D.mark q.k)) (rep : D.Represented (D.mark q.i)) :
      LossCount q 112 := .inl (.inr ⟨le,rep,le_rfl⟩)
  unfold debit
  split
  next rowRep =>
    split
    next lt =>
      split
      next L => exact .inr (.inr ⟨le_rfl,paired_35 q reg hh lt rowRep L⟩)
      exact zero
    next ge =>
      split
      next lt =>
        split
        · exact lower lt.le (by assumption)
        exact zero
      next le =>
        have eq : D.height (D.mark q.k) = D.ht q.i := by omega
        split
        next upper =>
          split
          next two =>
            obtain ⟨h66,h132⟩ := two_overrides q reg hh eq upper two
            split
            · exact .inr (.inl (h132 (by assumption)))
            exact .inr (.inl h66)
          split
          · exact lower eq.ge (by assumption)
          next no =>
            split
            · exact .inr (.inr ⟨le_rfl,unpaired_35 q reg hh eq upper no rowRep⟩)
            exact zero
        split
        · exact lower eq.ge (by assumption)
        exact zero
  exact zero

/-- Category number of the type-one row. With n positive,
l < m is equivalent to l < k and l > m is equivalent to l = k. -/
def category : ℕ :=
  if D.Represented (row q) then
    if D.ht q.i < D.height (D.mark q.k) then 0
    else if D.height (D.mark q.k) < D.ht q.i then
      if D.Represented (D.mark q.k) ∧ D.Represented (D.mark q.i) then
        if D.height (D.mark q.k) = D.height (D.mark q.i) then 2 else 3
      else 1
    else 5
  else if D.height (D.mark q.k) < D.ht q.i then 4 else 5

/-- The lower slots of the two represented donors in category 2 are partners. -/
def partners : Prop :=
  ∃ (p : D.SinglePair q.k) (u : D.SinglePair q.i), p.i = u.i ∧ p.b = !u.b

/-- The P incidence has a Q at the other endpoint with positive n.
That endpoint uses the other slot of the common top. -/
def oppositeQ (categoryNum : ℕ) : Prop :=
  ∃ (l : J) (p : D.SinglePair l), D.mark l = D.value q.k (!q.c) + (D.mark q.k + D.mark q.i) ∧
    p.k = q.k ∧ p.c = !q.c ∧ D.Represented (row p) ∧ category p = categoryNum

def targets (a b : ℕ) (ha : a ≤ 448 := by decide) (hb : b ≤ 128 := by decide) : Sources where
  α := a
  β := b
  alpha := ⟨by positivity,by exact_mod_cast ha⟩
  beta := ⟨by positivity,by exact_mod_cast hb⟩

/-- The two exceptional coincidences in the unpaired free donor case.
Moving eight C ticks to four B ticks preserves α + 2β and avoids
using an extra triple reimbursement on an already funded triple. -/
def lowAnomaly : Prop :=
  (¬D.Double q.i ∧ ¬D.pairedChild q.i) ∧
    ∃ (p : D.SinglePair q.k) (k t : J) (d e : Bool), p.k = k ∧ D.ht t < D.ht k ∧
      row q = D.value k d + D.value t e ∧
      (D.mark p.i = D.value t e + D.value q.i (!q.b) ∨
       D.mark p.i = D.value t e + D.mark q.i)

/-- The α and β entries of the donor table. The input P₀ precedes the
subtraction of A and O. We test the exceptional rows by P₀ = b₀+A+O. -/
def sourceTarget (P₀ : ℕ) : Sources :=
  if ¬ D.Represented (row q) then
    if D.height (D.mark q.k) < D.ht q.i then targets 64 0
    else if D.ht q.i < D.height (D.mark q.k) then
      if D.Represented (D.mark q.k) then targets 64 0 else targets 80 56
    else targets 192 0
  else if D.ht q.i < D.height (D.mark q.k) then
    if paired q then targets 192 128
    else if ¬ D.Represented (D.mark q.i) then targets 176 120
    else if twice D (row q) then
      if P₀ = 1502+128+130 then targets 128 96
      else if D.Represented (D.mark q.k) then targets 128 72 else targets 128 88
    else if D.Represented (D.mark q.k) then
      (if lowAnomaly q then targets 104 76 else targets 112 72)
    else targets 112 88
  else if D.height (D.mark q.k) < D.ht q.i then
    if D.Represented (D.mark q.k) ∧ D.Represented (D.mark q.i) then
      if D.height (D.mark q.k) = D.height (D.mark q.i) then
        if partners q then targets 160 112 else targets 208 128
      else targets 192 128
    else if oppositeQ q 5 then targets 192 96
    else if oppositeQ q 1 ∧ ¬D.Represented (D.mark q.k) then targets 176 96
    else targets 128 96
  else if ¬D.Represented (D.mark q.k) then
    if twice D (row q) then
      if D.Represented (D.mark q.i) then
        if P₀ = 1439+447+130 ∨ P₀ = 1375+447+130 then targets 448 56
        else if P₀ = 1407+447+130 then targets 448 48
        else targets 448 32
      else if P₀ = 1569+447 then targets 448 80 else targets 448 56
    else if D.Represented (D.mark q.i) then targets 448 0 else targets 448 32
  else if twice D (row q) then
    if D.Represented (D.mark q.i) then targets 416 40
    else if shortUpper q then
      if P₀ = 1612+352+52 then targets 368 96
      else if oppositeLow q then targets 368 80 else targets 352 88
    else targets 448 40
  else if D.Represented (D.mark q.i) then targets 336 32
  else if shortUpper q then targets 336 64 else targets 448 32

def table (reg : D.Regular) (hh : D.Distinct) (P₀ : J → ℕ) : Entries D :=
  fun j q => ⟨sourceTarget q (P₀ j),debit q,debit_range q,debit_count q reg hh⟩

def tableNumbers (Z : D.Family) (reg : D.Regular) (hh : D.Distinct) (P₀ : J → ℕ) :=
  numbers Z (table reg hh P₀)

theorem counts (Z : D.Family) (reg : D.Regular) (hh : D.Distinct) (P₀ : J → ℕ) :
    RawCounts Z (tableNumbers Z reg hh P₀) := raw Z _

theorem table_refill {Z : D.Family} (reg : D.Regular) (hh : D.Distinct) (P₀ : J → ℕ)
    (hz : Z j = .single q) (C : Bool) :
    let a := sourceTarget q (P₀ j)
    (tableNumbers Z reg hh P₀ j).refill C =
      (if C then 2555 + 2*debit q + a.α + 2*a.β - designation q
        else 1669 + a.α + 2*a.β + designation q)/16384 := by
  dsimp only [tableNumbers]
  rw [numbers_single q _ hz]
  exact balance_refill _ _ _ _ _ C
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.counts
#print axioms Reservations.Selection.System.Transfer.table_refill
