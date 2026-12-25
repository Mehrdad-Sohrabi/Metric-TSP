import Reservations.GridBudget

/-!
# Merge prices from the actual graph filtration

For an off-diagonal label, take the largest edge level at which the two
endpoints still lie in different components. This maximum is attained
because the graph strictly below the minimum edge level is empty.
Summing jumps only over the levels where a label is already internal
gives the difference between its own cumulative price and that of its
merge. This construction handles ties and zero-cost components.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ} {c x : Vec n} {s a b : ℝ} {e : Label n}

def Appears (c : Vec n) (U : Finset (Fin n)) (t : ℝ) : Prop :=
  ∃ C : (edgeGraph (low c t)).ConnectedComponent, compVerts C = U

theorem Appears.nonempty {U : Finset (Fin n)} (h : Appears c U a) : U.Nonempty := by
  obtain ⟨C,rfl⟩ := h
  exact compVerts_nonempty C

theorem low_le (c : Vec n) (h : a ≤ b) : low c a ⊆ low c b :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,lt_of_lt_of_le (mem_filter.mp he).2 h⟩

theorem Appears.nested {U V : Finset (Fin n)} (hu : Appears c U a)
    (hv : Appears c V b) (h : a ≤ b) (hi : (U ∩ V).Nonempty) : U ⊆ V := by
  obtain ⟨C,rfl⟩ := hu
  obtain ⟨D,rfl⟩ := hv
  obtain ⟨i,h₀⟩ := hi
  obtain ⟨hi,hj⟩ := mem_inter.mp h₀
  intro v hm
  have eq := (mem_compVerts.mp hm).trans (mem_compVerts.mp hi).symm
  have hh := (SimpleGraph.ConnectedComponent.exact eq).mono (edgeGraph_mono (low_le c h))
  exact mem_compVerts.mpr ((SimpleGraph.ConnectedComponent.sound hh).trans (mem_compVerts.mp hj))

theorem Appears.middle {U : Finset (Fin n)} {t : ℝ} (ha : Appears c U a)
    (hb : Appears c U b) (h₁ : a ≤ t) (h₂ : t ≤ b) : Appears c U t := by
  obtain ⟨i,hi⟩ := ha.nonempty
  let C := (edgeGraph (low c t)).connectedComponentMk i
  have hc : Appears c (compVerts C) t := ⟨C,rfl⟩
  have hm : i ∈ compVerts C := mem_compVerts.mpr rfl
  exact ⟨C,Subset.antisymm (hc.nested hb h₂ ⟨i,mem_inter.mpr ⟨hm,hi⟩⟩)
    (ha.nested hc h₁ ⟨i,mem_inter.mpr ⟨hi,hm⟩⟩)⟩

theorem internal_mono (c : Vec n) (h : a ≤ b) : withinCells (low c a) ⊆ withinCells (low c b) := by
  intro e he
  obtain ⟨C,_,hi⟩ := mem_biUnion.mp he
  obtain ⟨v,hv⟩ := compVerts_nonempty C
  let D := (edgeGraph (low c b)).connectedComponentMk v
  have hd : v ∈ compVerts D := mem_compVerts.mpr rfl
  have sub : compVerts C ⊆ compVerts D :=
    Appears.nested (c := c) (a := a) (b := b) ⟨C,rfl⟩ ⟨D,rfl⟩ h
      ⟨v,mem_inter.mpr ⟨hv,hd⟩⟩
  obtain ⟨off,inside⟩ := mem_insideEdges.mp hi
  exact mem_biUnion.mpr ⟨D,mem_univ _,mem_insideEdges.mpr ⟨off,fun v hv => sub (inside v hv)⟩⟩

def separated (c : Vec n) (e : Label n) :=
  (levels c).filter fun t => e ∉ withinCells (low c t)

theorem separated_ne (c : Vec n) (he : e ∈ edgeFinset n) : (separated c e).Nonempty := by
  have ne : (levels c).Nonempty := ⟨_,mem_image_of_mem c he⟩
  let t := (levels c).min' ne
  have empty : low c t = ∅ := by
    refine eq_empty_of_forall_notMem fun f hf => ?_
    exact (mem_filter.mp hf).2.not_ge (min'_le _ _ (mem_image_of_mem c (mem_filter.mp hf).1))
  refine ⟨t,mem_filter.mpr ⟨min'_mem _ _,?_⟩⟩
  rw [empty]
  intro h
  obtain ⟨C,_,hc⟩ := mem_biUnion.mp h
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨off,inside⟩ := mem_insideEdges.mp hc
    have hi := mem_compVerts.mp (inside i (Sym2.mem_mk_left i j))
    have hj := mem_compVerts.mp (inside j (Sym2.mem_mk_right i j))
    have reach := SimpleGraph.ConnectedComponent.exact (hi.trans hj.symm)
    rw [edgeGraph_empty,SimpleGraph.reachable_bot] at reach
    exact off (Sym2.mk_isDiag_iff.mpr reach)

def meetPrice (c : Vec n) (e : Label n) :=
  if h : e ∈ edgeFinset n then (separated c e).max' (separated_ne c h) else 0

theorem meet_mem (c : Vec n) (he : e ∈ edgeFinset n) :
    meetPrice c e ∈ separated c e := by
  rw [meetPrice,dite_eq_left he]
  exact max'_mem _ _

theorem meet_le (c : Vec n) (he : e ∈ edgeFinset n) : meetPrice c e ≤ c e := by
  by_contra! lt
  exact (mem_filter.mp (meet_mem c he)).2
    (subset_withinCells (low_subset c _) (mem_filter.mpr ⟨he,lt⟩))

theorem level_nn (hc : IsMetric c) (h : a ∈ levels c) : 0 ≤ a := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact hc.nonneg f

theorem meet_nn (hc : IsMetric c) (he : e ∈ edgeFinset n) : 0 ≤ meetPrice c e :=
  level_nn hc (mem_filter.mp (meet_mem c he)).1

theorem merge_iff (he : e ∈ edgeFinset n) (ht : a ∈ levels c) :
    e ∈ withinCells (low c a) ↔ meetPrice c e < a := by
  constructor
  · intro h
    exact lt_of_not_ge fun hn =>
      (mem_filter.mp (meet_mem c he)).2 (internal_mono c hn h)
  · intro h
    by_contra hn
    exact h.not_ge (by rw [meetPrice,dite_eq_left he]; exact le_max' _ _ (mem_filter.mpr ⟨ht,hn⟩))

theorem internal_iff (he : e ∈ edgeFinset n) (ht : a ∈ levels c) :
    e ∈ withinCells (low c a) \ low c a ↔ meetPrice c e < a ∧ a ≤ c e := by
  rw [mem_sdiff,merge_iff he ht]; simp only [low,mem_filter,he,true_and,not_lt]

def internalPrice (hc : IsMetric c) (s : ℝ) (x : Vec n) :=
    chargeTotal hc s (inside c x)

theorem internal_formula (hc : IsMetric c) (s : ℝ) (x : Vec n) :
    internalPrice hc s x =
      2*∑ e ∈ edgeFinset n, (accumulated s (c e)-accumulated s (meetPrice c e))*x e := by
  let J := jump (width hc) (accumulated s)
  have tel := telescope (levels c) (hasWidth hc).choose_spec.2
    (accumulated s) (by simp [accumulated])
  have eq (t) (ht : t ∈ levels c) :
      withinCells (low c t) \ low c t =
        (edgeFinset n).filter (fun e => meetPrice c e < t ∧ t ≤ c e) := by
    ext e
    constructor
    · intro h
      have he := withinCells_subset _ (mem_sdiff.mp h).1
      exact mem_filter.mpr ⟨he,(internal_iff he ht).mp h⟩
    · intro h
      exact (internal_iff (mem_filter.mp h).1 ht).mpr (mem_filter.mp h).2
  have h₁ : internalPrice hc s x = 2*∑ t ∈ levels c, ∑ e ∈ edgeFinset n,
      (if meetPrice c e < t ∧ t ≤ c e then J t else 0)*x e := by
    unfold internalPrice chargeTotal inside
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [eq t ht, mul_left_comm, sum_filter,mul_sum]
    refine congrArg (fun a : ℝ => 2*a) (sum_congr rfl fun e _ => ?_)
    split_ifs <;> simp [J]
  rw [h₁,sum_comm]
  refine congrArg (fun a : ℝ => 2*a) (sum_congr rfl fun e he => ?_)
  rw [← sum_mul,← tel _ (mem_image_of_mem c he),
      ← tel _ (mem_filter.mp (meet_mem c he)).1,← sum_sub_distrib]
  refine congrArg (fun a => a*x e) (sum_congr rfl fun t _ => ?_)
  have h := meet_le c he
  simp only [J,width]
  by_cases ha : t ≤ meetPrice c e
  · simp [ha,ha.trans h,not_lt_of_ge ha]
  · simp [ha,lt_of_not_ge ha]

/-- Lower grid endpoint of a price, with value zero at a free edge. -/
def basePrice (s t : ℝ) := t * phase (mu:ℝ) (reduced t) s

theorem chi_pos : 0 < (chi:ℝ) := by exact_mod_cast positive.2.2.2.2.2.2.2.1

theorem chi_lt : (chi:ℝ) < 1 := by exact_mod_cast (by decide +kernel : chi < 1)

theorem mu_chi : (mu:ℝ)*(chi:ℝ) = 1 := by exact_mod_cast (by decide +kernel : mu*chi = 1)

theorem rho_chi : (rho:ℝ)*chi = 1-(chi:ℝ) := by
  exact_mod_cast (by decide +kernel : rho*chi = 1-chi)

theorem mu_eq : (mu:ℝ) = 1+(rho:ℝ) := by exact_mod_cast (by decide +kernel : mu = 1+rho)

theorem base_acc (s t : ℝ) :
    basePrice s t = (1-(chi:ℝ))*accumulated s t := by
  have den := (sub_pos.mpr chi_lt).ne'
  have eq : (1:ℝ)/mu = chi := by rw [chi]; push_cast; rfl
  unfold basePrice accumulated gridStep
  rw [eq,← mul_div_assoc,mul_div_cancel₀ _ den]

theorem base_nonneg (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (ha : 0 ≤ a) :
    0 ≤ basePrice s a := by
  rw [base_acc]
  exact mul_nonneg (sub_nonneg.mpr chi_lt.le) (accumulated_nn hs ha)

theorem base_mono (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (ha : 0 ≤ a) (h : a ≤ b) :
    basePrice s a ≤ basePrice s b := by
  rw [base_acc,base_acc]
  exact mul_le_mul_of_nonneg_left (accumulated_mono hs ha h) (sub_nonneg.mpr chi_lt.le)

theorem base_bounds (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (ha : 0 ≤ a) :
    basePrice s a ≤ a ∧ a ≤ (mu:ℝ)*basePrice s a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,basePrice]
  obtain ⟨i,eq,lo,hi⟩ := predecessor h hs
  unfold basePrice
  rw [eq]
  rw [zpow_add₀ (one_pos.trans mu_gt).ne',zpow_one,← mul_assoc,mul_comm _ (mu:ℝ)] at hi
  exact ⟨lo,hi.le⟩

theorem base_step (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) {i : ℤ} (he : s*(mu:ℝ)^i ≤ b) :
    s*(mu:ℝ)^i ≤ basePrice s b := by
  have hp := one_pos.trans hs.1
  have hm := one_pos.trans mu_gt
  obtain ⟨j,eq,_,hi⟩ := predecessor ((show 0 < s*(mu:ℝ)^i by positivity).trans_le he) hs
  unfold basePrice
  rw [eq]
  have le : i ≤ j := by
    by_contra! lt
    have hji : j+1 ≤ i := by omega
    exact hi.not_ge ((mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ mu_gt.le hji) hp.le).trans he)
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ mu_gt.le le) hp.le

theorem next_grid (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (ha : 0 ≤ a)
    (h : (mu:ℝ)*basePrice s a ≤ b) :
    (mu:ℝ)*basePrice s a ≤ basePrice s b := by
  rcases ha.eq_or_lt with e|e
  · simp only [← e,basePrice,zero_mul,mul_zero] at h ⊢
    exact base_nonneg hs h
  obtain ⟨i,eq,_,_⟩ := predecessor e hs
  have g : (mu:ℝ)*basePrice s a = s*(mu:ℝ)^(i+1) := by
    rw [basePrice,eq,zpow_add₀ (one_pos.trans mu_gt).ne',zpow_one]
    ring
  rw [g] at h ⊢
  exact base_step hs h

theorem interval_gap (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (ha : 0 ≤ a)
    (h : basePrice s a < basePrice s b) (hb : 0 ≤ b) :
    (mu:ℝ)*basePrice s a ≤ basePrice s b := by
  rcases ha.eq_or_lt with e|e
  · simp only [← e,basePrice,zero_mul,mul_zero] at h ⊢
    exact h.le
  have bp : 0 < b := (base_nonneg hs e.le).trans_lt (h.trans_le (base_bounds hs hb).1)
  obtain ⟨i,ei,_,_⟩ := predecessor e hs
  obtain ⟨j,ej,_,_⟩ := predecessor bp hs
  unfold basePrice at h ⊢
  rw [ei,ej] at h ⊢
  have hp := one_pos.trans hs.1
  have le : i+1 ≤ j := by
    by_contra! bad
    have hji : j ≤ i := by omega
    exact h.not_ge (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ mu_gt.le hji) hp.le)
  have aux := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ mu_gt.le le) hp.le
  rw [zpow_add₀ (one_pos.trans mu_gt).ne',zpow_one] at aux
  linarith only [aux]

end Reservations.Grid
