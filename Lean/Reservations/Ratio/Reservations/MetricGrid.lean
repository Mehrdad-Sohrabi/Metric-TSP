import Reservations.GridSum
import Reservations.Branches

/-!
# A common grid computed from a normalized metric instance

For each edge-cost level t, the interval (t - width t, t] is represented
by two lower steps. Their coefficients have opposite signs. This applies
to the Kruskal defect, the LP tail and the truncated component excess.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap RecursiveTSP.Price Column Finset Classical
set_option maxHeartbeats 1800000

def reduced (b : ℝ) : ℝ :=
  if h : 0 < b then b/(mu:ℝ)^(exists_mem_Ico_zpow h mu_gt).choose else 1

theorem reduced_spec {b : ℝ} (hb : 0 < b) :
    ∃ j : ℤ, b = reduced b * (mu:ℝ)^j ∧ 1 ≤ reduced b ∧ reduced b < (mu:ℝ) := by
  let j := (exists_mem_Ico_zpow hb mu_gt).choose
  have h : (mu:ℝ)^j ≤ b ∧ b < (mu:ℝ)^(j+1) := (exists_mem_Ico_zpow hb mu_gt).choose_spec
  have mp := one_pos.trans mu_gt
  have pos : 0 < (mu:ℝ)^j := by positivity
  rw [reduced, dite_eq_left hb]
  refine ⟨j,(div_mul_cancel₀ b pos.ne').symm,(one_le_div pos).mpr h.1,?_⟩
  rw [div_lt_iff₀ pos, mul_comm]
  simpa only [zpow_add₀ mp.ne',zpow_one] using h.2

theorem reduced_bounds (b : ℝ) : 1 ≤ reduced b ∧ reduced b ≤ (mu:ℝ) := by
  by_cases hb : 0 < b
  · obtain ⟨_,_,l,r⟩ := reduced_spec hb
    exact ⟨l,r.le⟩
  · rw [reduced,dite_eq_right hb]
    exact ⟨le_rfl,mu_gt.le⟩

/-- 'phase' really is the grid predecessor relative to this breakpoint. -/
theorem predecessor {b s : ℝ} (hb : 0 < b) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    ∃ j : ℤ, b * phase (mu:ℝ) (reduced b) s = s * (mu:ℝ)^j ∧
      s*(mu:ℝ)^j ≤ b ∧ b < s*(mu:ℝ)^(j+1) := by
  obtain ⟨i,eq,h1,h2⟩ := reduced_spec hb
  have mp := one_pos.trans mu_gt
  have rp := one_pos.trans_le h1
  have ip : 0 < (mu:ℝ)^i := by positivity
  unfold phase
  split_ifs with h
  · refine ⟨i,?_,?_,?_⟩
    · conv => lhs; lhs; rw [eq]
      field_simp
    · exact (mul_le_mul_of_nonneg_right h ip.le).trans_eq eq.symm
    · rw [zpow_add₀ mp.ne', zpow_one, mul_comm ((mu:ℝ)^i), ← mul_assoc]
      exact eq.trans_lt (mul_lt_mul_of_pos_right
        (h2.trans (lt_mul_of_one_lt_left mp hs.1)) ip)
  · refine ⟨i-1,?_,?_,?_⟩
    · conv => lhs; lhs; rw [eq]
      rw [zpow_sub₀ mp.ne',zpow_one]
      field_simp
    · rw [zpow_sub₀ mp.ne',zpow_one,← mul_div_assoc, div_le_iff₀ mp]
      conv => rhs; lhs; rw [eq]
      have aux := mul_le_mul_of_nonneg_right (hs.2.le.trans
        (le_mul_of_one_le_left mp.le h1)) ip.le
      linarith
    · rw [sub_add_cancel]
      exact eq.trans_lt (mul_lt_mul_of_pos_right (not_le.mp h) ip)

variable {n : ℕ}

def levels (c : Vec n) : Finset ℝ := (edgeFinset n).image c

theorem hasWidth {c : Vec n} (hc : IsMetric c) :
    ∃ w : ℝ → ℝ, (∀ t ∈ levels c, 0 ≤ w t) ∧
      ∀ t ∈ levels c, (∑ a ∈ levels c, if a ≤ t then w a else 0) = t := by
  refine finite_layers _ ?_
  intro t ht
  obtain ⟨e,_,rfl⟩ := mem_image.mp ht
  exact hc.nonneg e

def width {c : Vec n} (hc : IsMetric c) := (hasWidth hc).choose

def truncatedAt (c x : Vec n) (t : ℝ) : ℝ :=
  ∑ C : (edgeGraph (low c t)).ConnectedComponent,
    if compVerts C = univ then 0 else min (cutSum x (compVerts C) - 2) (hp:ℝ)

theorem truncated_nonneg {x : Vec n} (hx : x ∈ subtourLP n) (c : Vec n) (t : ℝ) :
    0 ≤ truncatedAt c x t := by
  refine sum_nonneg fun C _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact le_min (sub_nonneg.mpr (hx.2.2 _ (compVerts_nonempty C) h))
      (by exact_mod_cast domainChecks.1.le)

abbrev Index (c : Vec n) := (↥(levels c) ⊕ ↥(levels c))

def endpoints {c : Vec n} (hc : IsMetric c) : Index c → ℝ :=
  Sum.elim (fun t => t.val) (fun t => t.val - width hc t.val)

def charge {c : Vec n} (hc : IsMetric c) (f : ℝ → ℝ) : Index c → ℝ :=
  Sum.elim (fun t => t.val * f t.val) (fun t => -(t.val - width hc t.val)*f t.val)

theorem charge_sum {c : Vec n} (hc : IsMetric c) (f : ℝ → ℝ) :
    (∑ i, charge hc f i) = ∑ t ∈ levels c, width hc t * f t := by
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  conv_rhs => rw [← sum_attach]
  simp only [charge, Sum.elim_inl, Sum.elim_inr, attach_eq_univ]
  apply sum_congr rfl
  intro i _
  ring

def metricData {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    {T : Finset (Label n)} (ht : IsKruskal (-c) T) :
    Data (Index c) (1-∑ e ∈ T, c e) :=
  let mem : ∀ e ∈ edgeFinset n, c e ∈ levels c := fun _ he => mem_image_of_mem _ he
  let aux := (hasWidth hc).choose_spec
  let cake : (∑ t ∈ levels c, width hc t*defect c x t) = 1-∑ e ∈ T, c e := by
    rw [← unit]
    exact layer_defect (by omega) ht aux.2 mem x
  { a := fun i => reduced (endpoints hc i)
    lo := fun _ => (reduced_bounds _).1
    hi := fun _ => (reduced_bounds _).2
    defect := charge hc (defect c x)
    mass := charge hc (fun t => ∑ e ∈ levelSet c t, x e)
    truncated := charge hc (truncatedAt c x)
    sumDefect := (charge_sum _ _).trans cake
    nn := by
      rw [← cake]
      exact sum_nonneg fun t he => mul_nonneg (aux.1 t he)
        (defect_nonneg hx ⟨0,by omega⟩ c t)
    unit := by
      rw [charge_sum, ← unit]
      exact layer_sum aux.2 mem x
    positive := by
      rw [charge_sum]
      exact sum_nonneg fun t he => mul_nonneg (aux.1 t he) (truncated_nonneg hx c t) }

/-- The common-shift inequality now needs no analytic or graph hypotheses
beyond a normalized feasible instance and its Kruskal tree. -/
theorem metric_choice {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (unit : lpCost c x = 1)
    {T : Finset (Label n)} (ht : IsKruskal (-c) T) :
    let d := metricData hn hc hx unit ht
    ∃ s : ℚ, (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ) ∧ (s:ℝ) ∉ Finset.univ.image d.a ∧
      gridObjective d.H d.D d.residual s < shiftLimit (1-∑ e ∈ T, c e) :=
  (metricData hn hc hx unit ht).rational_shift

end Reservations.Grid
