import RecursiveTSP.GridAccounts
import RecursiveTSP.ChargeTransfer

/-!
# Accumulation of charges from each residual graph

The argument below is a constructor for the accounts used by the price
proof. Each local inequality refers only to one region. Removal charges
and surviving bundles are grouped by that region before summation.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {T : Labels n} {d : Grid c x} {r : Fin n}

/-- Numerical data for each residual graph. The block and assignment
estimates are the local premises in `Merge`. A surviving label set is
specified by the two grid children and their cut bounds. -/
structure LocalAccounts (c x : Sym2 (Fin n) → ℝ) (T : Labels n) (d : Grid c x)
    (r : Fin n) where
  recd : d.Region → Merge
  price : ∀ R, (recd R).s = R.price
  mst : ∀ R, (recd R).mst = ∑ f ∈ R.buys T, c f
  excess : ∀ R, (recd R).e = cutSum x R.P - 2
  root : ∀ R, (recd R).root = if r ∈ R.P then 1 else 0
  top : ∀ R, (recd R).top ≤ (recd R).root
  m : ℕ
  p : Fin m → Removal
  site : Fin m → d.Region
  site_price : ∀ j, (p j).s = (site j).price
  discard : d.Region → ℝ
  discard_nn : ∀ R, 0 ≤ discard R
  missed : d.Region → ℝ
  local_excess : ∀ R, (recd R).E₀ + (recd R).E₁ +
    (∑ j ∈ univ.filter (fun j => site j = R), (p j).e) + discard R ≤ R.lowerExcess
  removed : ∀ R, (recd R).R ≤
    (∑ j ∈ univ.filter (fun j => site j = R), (4 + (p j).e - 2*(p j).z)) + 1.035*discard R
  missing : ∀ R, (recd R).D ≤ R.upperCharge r + 2*R.highMass + (recd R).R
  incidences : ∀ R, (recd R).Q ≤ (recd R).A + 2*R.highMass + missed R
  charges : ∀ R, (∑ U ∈ R.children, phi (cutSum x U - 2)) + missed R ≤
    (recd R).E₀/2 + 2*(recd R).E₁ +
    2.07*((∑ j ∈ univ.filter (fun j => site j = R), (p j).e) + discard R) +
    8*(∑ j ∈ univ.filter (fun j => site j = R), if 0.2 ≤ (p j).rate then (1:ℝ) else 0)
  family : Finset (Labels n)
  owner : ↥family → d.Region
  kept : ∀ R, (recd R).kept ≤ (univ.filter (fun h => owner h = R)).card
  chosen : ∀ h : ↥family, ∃ A B, A ∈ (owner h).children ∧ B ∈ (owner h).children ∧
    Geometry.Marked x r A B ∧ h.val = betweenEdges A B

namespace LocalAccounts
variable (a : LocalAccounts c x T d r)

def level (h : Labels n) : ℤ :=
  if hh : h ∈ a.family then (a.owner ⟨h,hh⟩).level else 0

theorem selected (h : Labels n) (hh : h ∈ a.family) :
    ∃ A B, d.Selected r (a.level h) A B ∧ h = betweenEdges A B := by
  obtain ⟨A,B,ha,hb,hm,he⟩ := a.chosen ⟨h,hh⟩
  rw [level,dite_eq_left hh]
  obtain ⟨h₁,h₂⟩ := (a.owner ⟨h,hh⟩).mem_children.mp ha
  obtain ⟨h₃,h₄⟩ := (a.owner ⟨h,hh⟩).mem_children.mp hb
  exact ⟨A,B,⟨h₁,h₃,⟨_,(a.owner ⟨h,hh⟩).upper,h₂,h₄⟩,hm⟩,he⟩

def marks : Marking c x r := d.marking r a.family a.level a.selected

def idx (d : Grid c x) : Fin (Fintype.card d.Region) ≃ d.Region :=
  (Fintype.equivFin d.Region).symm

def rows (i : Fin (Fintype.card d.Region)) : Merge := a.recd (idx d i)

theorem total_eq (f : Merge → ℝ) :
    total a.rows f = ∑ R : d.Region, R.price * f (a.recd R) := by
  unfold total rows
  exact Fintype.sum_equiv (idx d) _ _ (fun i => by rw [a.price])

theorem over_sites (f : Removal → ℝ) :
    (∑ j, (a.p j).s * f (a.p j)) =
      ∑ R : d.Region, R.price *
        ∑ j ∈ univ.filter (fun j => a.site j = R), f (a.p j) := by
  rw [← sum_fiberwise univ a.site (fun j => (a.p j).s * f (a.p j))]
  refine sum_congr rfl (fun R _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl (fun j hj => by rw [a.site_price, (mem_filter.mp hj).2])

theorem total_root (hT : IsKruskal (-c) T) :
    total a.rows Merge.root ≤ ∑ i ∈ d.layers T, d.s i := by
  rw [a.total_eq]
  simp_rw [a.root]
  exact Grid.total_root hT r

theorem total_top (hT : IsKruskal (-c) T) :
    total a.rows Merge.top ≤ ∑ i ∈ d.layers T, d.s i := by
  refine le_trans ?_ (a.total_root hT)
  rw [a.total_eq,a.total_eq]
  exact sum_le_sum (fun R _ => mul_le_mul_of_nonneg_left (a.top R) (d.positive _).le)

def disc : ℝ := ∑ R, R.price * a.discard R
def unpaid : ℝ := ∑ R, R.price * a.missed R

theorem total_removed : total a.rows Merge.R ≤ (∑ j, (a.p j).cutMass) + 1.035*a.disc := by
  change total a.rows Merge.R ≤ (∑ j, (a.p j).s * (4 + (a.p j).e - 2*(a.p j).z)) + _
  rw [a.total_eq,a.over_sites (fun p => 4 + p.e - 2*p.z),disc,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun R _ => ?_)
  linarith only [mul_le_mul_of_nonneg_left (a.removed R) (show 0 ≤ R.price from (d.positive _).le)]
    -- The price field is definitionally the grid price.

theorem total_missing : total a.rows Merge.D ≤
    (∑ R : d.Region, R.price * R.upperCharge r) +
    2*(∑ R : d.Region, R.price * R.highMass) + total a.rows Merge.R := by
  rw [a.total_eq,a.total_eq,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum (fun R _ => ?_)
  linarith only [mul_le_mul_of_nonneg_left (a.missing R) (show 0 ≤ R.price from (d.positive _).le)]

theorem total_incidences : total a.rows Merge.Q ≤ total a.rows Merge.A +
    2*(∑ R : d.Region, R.price * R.highMass) + a.unpaid := by
  rw [a.total_eq,a.total_eq,unpaid,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum (fun R _ => ?_)
  linarith only [mul_le_mul_of_nonneg_left (a.incidences R) (show 0 ≤ R.price from (d.positive _).le)]

theorem total_marked (hx : x ∈ subtourLP n) :
    total a.rows (fun v => v.kept) ≤ (a.marks.bundles hx).floors := by
  rw [a.total_eq]
  change _ ≤ ∑ h ∈ a.family, d.s (a.level h)
  rw [sum_subtype a.family (fun _ => Iff.rfl), ← sum_fiberwise univ a.owner]
  refine sum_le_sum (fun R _ => ?_)
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (a.kept R) : ((a.recd R).kept : ℝ) ≤ _)
    (show 0 ≤ R.price from (d.positive _).le)
  refine h.trans_eq ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl (fun h hh => ?_)
  rw [level,dite_eq_left h.property]
  exact congrArg (fun S : d.Region => S.price) (mem_filter.mp hh).2.symm

theorem total_charges :
    (∑ R : d.Region, R.price * ∑ U ∈ R.children, phi (cutSum x U - 2)) + a.unpaid ≤
    total a.rows Merge.E₀/2 + 2*total a.rows Merge.E₁ +
      2.07*((∑ j, (a.p j).s * (a.p j).e) + a.disc) + 8*(∑ j, (a.p j).fast) := by
  have hfast : (∑ j, (a.p j).fast) =
      ∑ j, (a.p j).s * (if 0.2 ≤ (a.p j).rate then (1:ℝ) else 0) := by
    exact sum_congr rfl (fun j _ => by simp [Removal.fast,mul_ite])
  rw [a.total_eq,a.total_eq,hfast,a.over_sites Removal.e,
    a.over_sites (fun p => if 0.2 ≤ p.rate then 1 else 0),unpaid,disc]
  rw [← sum_add_distrib, sum_div, mul_sum _ _ (2:ℝ), ← sum_add_distrib,
    ← sum_add_distrib, mul_sum _ _ (2.07:ℝ), ← sum_add_distrib, mul_sum _ _ (8:ℝ), ← sum_add_distrib]
  refine sum_le_sum (fun R _ => ?_)
  linarith only [mul_le_mul_of_nonneg_left (a.charges R) (show 0 ≤ R.price from (d.positive _).le)]


/-- Construct every common-budget field before the two defect sums. -/
def accounts (hc : IsMetric c) (hx : x ∈ subtourLP n) (hT : IsKruskal (-c) T) :
    Accounts (lpCost c x) (a.marks.bundles hx).floors where
  hL := sum_nonneg (fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e))
  n := Fintype.card d.Region
  m := a.m
  u := a.rows
  p := a.p
  H := d.H
  S₀ := ∑ i ∈ d.layers T, d.s i
  Edis := a.disc
  Mplus := 2*(∑ R : d.Region, R.price * R.highMass)
  G := ∑ R : d.Region, R.price * R.upperCharge r
  missed := a.unpaid
  hS₀ := sum_nonneg (fun i _ => (d.positive i).le)
  hEdis := sum_nonneg (fun R _ => mul_nonneg (d.positive R.level).le (a.discard_nn R))
  hMplus := mul_nonneg (by norm_num) (sum_nonneg (fun R _ =>
    mul_nonneg (d.positive R.level).le (sum_nonneg (fun e _ => hx.1 e))))
  roots := a.total_root hT
  tops := a.total_top hT
  removed := a.total_removed
  missing := a.total_missing
  incidences := a.total_incidences
  charge := by
    refine le_trans ?_ a.total_charges
    rw [a.total_eq]
    simp_rw [a.excess]
    exact add_le_add_left (Grid.charge_transfer hx) _
  marked := a.total_marked hx

/-- Package the local accounts for direct use in `GridAccounts.toPlan`. -/
def toGridAccounts (hc : IsMetric c) (hx : x ∈ subtourLP n) (hT : IsKruskal (-c) T) :
    GridAccounts c x T d hx r where
  family := a.family
  level := a.level
  chosen := a.selected
  data := a.accounts hc hx hT
  e := idx d
  price i := a.price (idx d i)
  mst i := a.mst (idx d i)
  equality i := a.excess (idx d i)
  root i := a.root (idx d i)
  gridCost := rfl
  layerCost := rfl
  high := rfl
  upperCharge := rfl
  site j := (idx d).symm (a.site j)
  site_price j := by
    change Fin a.m at j
    change (a.p j).s = (a.recd (idx d ((idx d).symm (a.site j)))).s
    rw [Equiv.apply_symm_apply, a.price, a.site_price]
  discarded i := a.discard (idx d i)
  disc := by
    change a.disc = ∑ i, (a.recd (idx d i)).s * a.discard (idx d i)
    exact (Fintype.sum_equiv (idx d) _ _ (fun i => by rw [a.price])).symm
  local_excess i := by
    change Fin (Fintype.card d.Region) at i
    simp only [accounts,rows,Equiv.symm_apply_eq]
    exact a.local_excess _

end LocalAccounts
end RecursiveTSP
