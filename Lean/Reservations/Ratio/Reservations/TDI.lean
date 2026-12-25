import Reservations.Network
import Reservations.Wall
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman

/-!
# From integral dual optima to integral vertices

We use the inequality system A x ≥ b on unrestricted coordinates. Include
identity rows to impose nonnegativity. The vertex statement uses mathlib's
extreme points, with no chosen basis, boundedness, or full-dimensionality
assumption on the polyhedron.

For a vertex x, the tight rows separate all directions. A linear left inverse
expresses each coordinate through these rows. Adding a sufficiently large
integer multiple of their sum makes the coefficients nonnegative, so two
integral objectives optimized at x differ by the chosen coordinate.
-/

noncomputable section
namespace Reservations.TDI
open Matrix Finset

variable {R C : Type} [Fintype R] [Fintype C]

def feasible (A : Matrix R C ℝ) (b : R → ℝ) : Set (C → ℝ) :=
  {x | ∀ r, b r ≤ (A *ᵥ x) r}

def integral (x : C → ℝ) : Prop := ∀ i, ∃ z : ℤ, x i = z

def integralMatrix (A : Matrix R C ℝ) : Prop := ∀ r, integral (A r)

def minimizes (P : Set (C → ℝ)) (c x : C → ℝ) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, c ⬝ᵥ x ≤ c ⬝ᵥ y

/-- We only need dual certificates for objectives attaining a minimum. -/
def integralDualOptima (A : Matrix R C ℝ) (b : R → ℝ) : Prop :=
  ∀ c : C → ℝ, integral c → ∀ x, minimizes (feasible A b) c x →
    ∃ z : R → ℝ, integral z ∧ (∀ r, 0 ≤ z r) ∧ z ᵥ* A = c ∧ z ⬝ᵥ b = c ⬝ᵥ x

def integralValues (P : Set (C → ℝ)) : Prop :=
  ∀ c : C → ℝ, integral c → ∀ x, minimizes P c x → ∃ k : ℤ, c ⬝ᵥ x = k

theorem integralValues_of_dual {A : Matrix R C ℝ} {b : R → ℝ}
    (hb : integral b) (h : integralDualOptima A b) : integralValues (feasible A b) := by
  intro c hc x hx
  obtain ⟨z, hz, _, _, hval⟩ := h c hc x hx
  choose u hu using hz
  choose v hv using hb
  refine ⟨∑ r, u r * v r, ?_⟩
  rw [← hval]
  simp [dotProduct, hu, hv]

/-- For finitely many inequalities a direction preserving all active
constraints can be followed a common positive distance in both signs. -/
theorem common_step (slack motion : R → ℝ) (hs : ∀ r, 0 ≤ slack r)
    (h0 : ∀ r, slack r = 0 → motion r = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ r, t * |motion r| ≤ slack r := by
  classical
  have each (r : R) : ∃ t : ℝ, 0 < t ∧ t * |motion r| ≤ slack r := by
    by_cases h : motion r = 0
    · exact ⟨1, by norm_num, by simpa [h] using hs r⟩
    have hp := abs_pos.mpr h
    have hs' : 0 < slack r := lt_of_le_of_ne (hs r) (fun he => h (h0 r he.symm))
    exact ⟨_, div_pos hs' hp, (div_mul_cancel₀ _ hp.ne').le⟩
  choose t ht hts using each
  by_cases hn : (univ : Finset R).Nonempty
  · obtain ⟨r, _, hr⟩ := univ.exists_min_image t hn
    exact ⟨t r, ht r, fun s =>
      (mul_le_mul_of_nonneg_right (hr s (mem_univ _)) (abs_nonneg _)).trans (hts s)⟩
  exact ⟨1, by norm_num, fun r => (hn ⟨r, mem_univ _⟩).elim⟩

variable {A : Matrix R C ℝ} {b : R → ℝ} {x : C → ℝ}

/-- Every direction in the common kernel of the tight rows vanishes. -/
theorem tight_kernel (hx : x ∈ (feasible A b).extremePoints ℝ)
    (d : C → ℝ) (h : ∀ r, (A *ᵥ x) r = b r → (A *ᵥ d) r = 0) : d = 0 := by
  have hx' : ∀ r, b r ≤ (A *ᵥ x) r := hx.1
  obtain ⟨t, ht, hbnd⟩ := common_step (fun r => (A *ᵥ x) r - b r) (A *ᵥ d)
    (fun r => sub_nonneg.mpr (hx' r)) (fun r eq => h r (sub_eq_zero.mp eq))
  have hp : x + t • d ∈ feasible A b := by
    intro r
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlo := mul_le_mul_of_nonneg_left (neg_le_abs ((A *ᵥ d) r)) ht.le
    linarith only [hbnd r, hlo]
  have hm : x - t • d ∈ feasible A b := by
    intro r
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hup := mul_le_mul_of_nonneg_left (le_abs_self ((A *ᵥ d) r)) ht.le
    linarith only [hbnd r, hup]
  have hmidx : x ∈ openSegment ℝ (x + t • d) (x - t • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have he := hx.2 hp hm hmidx
  have hzero : t • d = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact (smul_eq_zero.mp hzero).resolve_left ht.ne'

/-- Keep the indexing of all rows, zeroing inactive ones. -/
def tight (A : Matrix R C ℝ) (b : R → ℝ) (x : C → ℝ) : Matrix R C ℝ :=
  Matrix.of fun r i => if (A *ᵥ x) r = b r then A r i else 0

omit [Fintype R] in
theorem tight_eval (A : Matrix R C ℝ) (b : R → ℝ) (x y : C → ℝ) (r : R) :
    (tight A b x *ᵥ y) r = if (A *ᵥ x) r = b r then (A *ᵥ y) r else 0 := by
  simp [tight, mulVec, dotProduct]

theorem tight_injective (hx : x ∈ (feasible A b).extremePoints ℝ) :
    LinearMap.ker (tight A b x).mulVecLin = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro d hd
  apply tight_kernel hx d
  intro r hr
  have he := congrFun hd r
  rw [mulVecLin_apply, tight_eval, ite_eq_left hr] at he
  exact he

theorem coordinate (hx : x ∈ (feasible A b).extremePoints ℝ) (i : C) :
    ∃ u : R → ℝ, ∀ y : C → ℝ, u ⬝ᵥ ((tight A b x) *ᵥ y) = y i := by
  classical
  obtain ⟨g, hg⟩ := (tight A b x).mulVecLin.exists_leftInverse_of_injective (tight_injective hx)
  refine ⟨(LinearMap.toMatrix' g) i, ?_⟩
  intro y
  have he := LinearMap.congr_fun hg y
  change ((LinearMap.toMatrix' g) *ᵥ ((tight A b x) *ᵥ y)) i = y i
  rw [LinearMap.toMatrix'_mulVec]
  exact congrFun he i

/-- All the tight rows are minimized simultaneously at x. -/
theorem tight_min {y : C → ℝ} (hy : y ∈ feasible A b)
    (u : R → ℝ) (hu : ∀ r, 0 ≤ u r) :
    u ⬝ᵥ (tight A b x *ᵥ x) ≤ u ⬝ᵥ (tight A b x *ᵥ y) := by
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hu r)
  rw [tight_eval, tight_eval]
  split
  · rename_i h
    exact h.trans_le (hy r)
  · exact le_rfl

theorem positive_shift (u : R → ℝ) :
    ∃ k : ℕ, ∀ r, 0 ≤ (k : ℝ) + u r := by
  obtain ⟨k, hk⟩ := exists_nat_ge (∑ r, |u r|)
  refine ⟨k, fun r => ?_⟩
  have hr : |u r| ≤ ∑ t, |u t| := single_le_sum (f := fun t => |u t|) (fun _ _ => abs_nonneg _) (mem_univ r)
  linarith only [hr, hk, neg_le_abs (u r)]

omit [Fintype R] in
theorem tight_integral (hA : integralMatrix A) : integralMatrix (tight A b x) := by
  intro r i
  by_cases h : (A *ᵥ x) r = b r
  · simpa only [tight, Matrix.of_apply, ite_eq_left h] using hA r i
  · exact ⟨0, by simp [tight, h]⟩

omit [Fintype C] in
theorem integral_combination (hA : integralMatrix A) (u : R → ℝ) (hu : integral u) :
    integral (u ᵥ* A) := by
  intro i
  choose a ha using hu
  choose w hw using (fun r => hA r i)
  refine ⟨∑ r, a r * w r, ?_⟩
  simp [vecMul, dotProduct, ha, hw]

omit [Fintype C] in
theorem integral_add_unit [DecidableEq C] {c : C → ℝ} (h : integral c) (i : C) :
    integral (c + Pi.single i 1) := by
  intro j
  obtain ⟨z,hz⟩ := h j
  by_cases he : j = i
  · subst j
    exact ⟨z+1, by simp [hz]⟩
  exact ⟨z, by simp [hz, he]⟩

/-- The two exposing objectives differ by exactly one coordinate. -/
theorem exposing_pair [DecidableEq C] (hA : integralMatrix A)
    (hx : x ∈ (feasible A b).extremePoints ℝ) (i : C) :
    ∃ c : C → ℝ, integral c ∧ minimizes (feasible A b) c x ∧
      minimizes (feasible A b) (c + Pi.single i 1) x := by
  obtain ⟨u, hu⟩ := coordinate hx i
  obtain ⟨k, hk⟩ := positive_shift u
  let a := fun _ : R => (k : ℝ)
  have ha : integral a := fun _ => ⟨(k : ℤ), by simp [a]⟩
  let c := a ᵥ* tight A b x
  refine ⟨c, integral_combination (tight_integral hA) a ha, ⟨hx.1, ?_⟩, ⟨hx.1, ?_⟩⟩
  · intro y hy
    unfold c
    rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
    exact tight_min hy a (fun _ => Nat.cast_nonneg _)
  · intro y hy
    have h := tight_min (x := x) hy (a + u) hk
    rw [add_dotProduct, add_dotProduct, hu, hu] at h
    unfold c
    rw [add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, one_mul,
      one_mul, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
    exact h

/-- For integer normals alone, integer attained optimum values already imply
integer extreme points, without a separate assumption on the right side. -/
theorem vertex_of_integralValues (hA : integralMatrix A)
    (h : integralValues (feasible A b)) (hx : x ∈ (feasible A b).extremePoints ℝ) :
    integral x := by
  classical
  intro i
  obtain ⟨c, hc, hmin, hplus⟩ := exposing_pair hA hx i
  obtain ⟨z,hz⟩ := h c hc x hmin
  obtain ⟨z',hz'⟩ := h _ (integral_add_unit hc i) x hplus
  refine ⟨z' - z, ?_⟩
  rw [add_dotProduct, single_dotProduct, one_mul] at hz'
  rw [Int.cast_sub]
  linarith only [hz, hz']

/-- Total dual integrality and integer input give integer vertices. -/
theorem integral_vertex (hA : integralMatrix A) (hb : integral b)
    (h : integralDualOptima A b) (hx : x ∈ (feasible A b).extremePoints ℝ) :
    integral x :=
  vertex_of_integralValues hA (integralValues_of_dual hb h) hx


/-! ## Extracting a tight basis without assuming it exists -/

theorem tight_basis [DecidableEq C] (hx : x ∈ (feasible A b).extremePoints ℝ) :
    ∃ f : C → R, Function.Injective f ∧ (∀ i, (A *ᵥ x) (f i) = b (f i)) ∧
      (A.submatrix f id).det ≠ 0 := by
  classical
  let M := tight A b x
  have inj : Function.Injective M.mulVecLin :=
    LinearMap.ker_eq_bot.mp (tight_injective hx)
  have hfull : M.rank = Fintype.card C := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj inj, Module.finrank_pi]
  obtain ⟨K, g, hg, hs, hi⟩ := exists_linearIndependent' ℝ M.row
  let _ := Fintype.ofInjective g hg
  have card : Fintype.card C = Fintype.card K := by
    rw [← hfull, Matrix.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hi]
  let e := Fintype.equivOfCardEq card
  let f := g ∘ e
  have ind : LinearIndependent ℝ (M.row ∘ f) := hi.comp e e.injective
  have isTight : ∀ i, (A *ᵥ x) (f i) = b (f i) := by
    intro i
    by_contra h
    apply ind.ne_zero i
    funext j
    simp [M, tight, h]
  have eq : (A.submatrix f id).row = M.row ∘ f := by
    funext i j
    simp [M, tight, isTight i]
  refine ⟨f, hg.comp e.injective, isTight, ?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit, eq]
  exact ind

/-- Every vertex of a TU inequality system with integer demands is integral.
No independent set of tight constraints is given in advance. -/
theorem tu_vertex (tu : A.IsTotallyUnimodular) (hb : integral b)
    (hx : x ∈ (feasible A b).extremePoints ℝ) : integral x := by
  classical
  obtain ⟨f, _, ht, hd⟩ := tight_basis hx
  apply Reservations.Network.integral_solution _ (tu.submatrix f id) hd x
  intro i
  change ∃ k : ℤ, (A *ᵥ x) (f i) = k
  rw [ht]
  exact hb _

omit [Fintype R] [Fintype C] in
theorem tu_neg (tu : A.IsTotallyUnimodular) : (-A).IsTotallyUnimodular := by
  intro k f g hf hg
  have hs : Reservations.Network.Small (A.submatrix f g).det := by
    obtain ⟨s, he⟩ := tu k f g hf hg
    rw [← he]
    cases s <;> norm_num [SignType.cast, Reservations.Network.Small]
  rw [show (-A).submatrix f g = -(A.submatrix f g) by rfl, Matrix.det_neg]
  exact ((Reservations.Network.sign_power _).mul hs).in_range

/-- Dual of the nonnegative covering LP, with integral objective coefficients
as the packing capacities. -/
def packing (M : Matrix R C ℝ) (c : C → ℝ) : Set (R → ℝ) :=
  {z | (∀ r, 0 ≤ z r) ∧ ∀ j, (z ᵥ* M) j ≤ c j}

omit [Fintype C] in
theorem packing_eq [DecidableEq R] (M : Matrix R C ℝ) (c : C → ℝ) :
    packing M c = feasible (fromRows (1 : Matrix R R ℝ) (-Mᵀ)) (Sum.elim (fun _ => 0) (-c)) := by
  ext z
  have eq : (fromRows (1 : Matrix R R ℝ) (-Mᵀ)) *ᵥ z = Sum.elim z (-(z ᵥ* M)) := by
    funext i
    cases i with
    | inl r =>
      change ((1 : Matrix R R ℝ) *ᵥ z) r = z r
      rw [one_mulVec]
    | inr j =>
      change ((-Mᵀ) *ᵥ z) j = (-(z ᵥ* M)) j
      rw [neg_mulVec, mulVec_transpose]
  simp only [packing, feasible, Set.mem_ofPred_eq, eq]
  constructor
  · rintro ⟨ha,hb⟩ (r | j)
    · exact ha r
    · exact neg_le_neg (hb j)
  · intro h
    exact ⟨fun r => h (.inl r), fun j => neg_le_neg_iff.mp (h (.inr j))⟩

theorem packing_vertex {c : C → ℝ} {z : R → ℝ}
    (tu : A.IsTotallyUnimodular) (hc : integral c)
    (hz : z ∈ (packing A c).extremePoints ℝ) : integral z := by
  classical
  rw [packing_eq] at hz
  apply tu_vertex (Matrix.IsTotallyUnimodular.one_fromRows _ (tu_neg tu.transpose)) _ hz
  rintro (r | j)
  · exact ⟨0, by simp⟩
  · obtain ⟨k,hk⟩ := hc j
    exact ⟨-k, by simp [hk]⟩

/-- At positive unit-or-larger demands the optimal packing face is bounded,
even if the rest of the packing polyhedron is unbounded. -/
def optimalFace (A : Matrix R C ℝ) (b : R → ℝ) (c : C → ℝ) (v : ℝ) :=
  {z ∈ packing A c | z ⬝ᵥ b = v}

omit [Fintype C] in
theorem compact_face (A : Matrix R C ℝ) {b : R → ℝ} (h : ∀ r, 1 ≤ b r)
    (c : C → ℝ) (v : ℝ) : IsCompact (optimalFace A b c v) := by
  have box : optimalFace A b c v ⊆ Set.Icc (fun _ => 0) (fun _ => v) := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    intro r
    have hn : ∀ i ∈ (univ : Finset R), 0 ≤ z i * b i :=
      fun i _ => mul_nonneg (hz.1.1 i) (le_trans zero_le_one (h i))
    exact (le_mul_of_one_le_right (hz.1.1 r) (h r)).trans
      ((single_le_sum hn (mem_univ r)).trans_eq hz.2)
  refine isCompact_Icc.of_isClosed_subset ?_ box
  unfold optimalFace packing
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)
  · apply isClosed_iInter
    intro j
    refine isClosed_le ?_ continuous_const
    exact continuous_finsetSum univ (fun i _ => (continuous_apply i).mul continuous_const)
  · apply isClosed_eq _ continuous_const
    exact continuous_finsetSum univ (fun i _ => (continuous_apply i).mul continuous_const)

theorem packing_integral_optimum {c : C → ℝ} {z : R → ℝ}
    (tu : A.IsTotallyUnimodular) (hc : integral c) (hb : ∀ r, 1 ≤ b r)
    (hz : z ∈ packing A c) (opt : ∀ w ∈ packing A c, w ⬝ᵥ b ≤ z ⬝ᵥ b) :
    ∃ u ∈ packing A c, integral u ∧ u ⬝ᵥ b = z ⬝ᵥ b := by
  let face := optimalFace A b c (z ⬝ᵥ b)
  have hn : face.Nonempty := ⟨z, hz, rfl⟩
  obtain ⟨u, hu⟩ := (compact_face A hb c _).extremePoints_nonempty hn
  have hfull : u ∈ (packing A c).extremePoints ℝ := by
    refine ⟨hu.1.1, ?_⟩
    intro y hy w hw seg
    obtain ⟨a,d,ha,hd,had,hseg⟩ := seg
    have hcomb : a * (y ⬝ᵥ b) + d * (w ⬝ᵥ b) = z ⬝ᵥ b := by
      have hh := congrArg (fun q => q ⬝ᵥ b) hseg
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hh
      exact hh.trans hu.1.2
    have hsum : a * (z ⬝ᵥ b) + d * (z ⬝ᵥ b) = z ⬝ᵥ b := by
      rw [← add_mul, had, one_mul]
    have ey : y ⬝ᵥ b = z ⬝ᵥ b := by
      refine (opt y hy).eq_of_not_lt ?_
      intro hlt
      have lt := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left (opt w hw) hd.le)
      exact lt.ne (hcomb.trans hsum.symm)
    have ew : w ⬝ᵥ b = z ⬝ᵥ b := by
      rw [ey] at hcomb
      exact mul_left_cancel₀ hd.ne' (add_left_cancel (hcomb.trans hsum.symm))
    exact hu.2 ⟨hy, ey⟩ ⟨hw, ew⟩ ⟨a,d,ha,hd,had,hseg⟩
  exact ⟨u, hu.1.1, packing_vertex tu hc hfull, hu.1.2⟩

/-! ## A direct reduction for covering LPs

To prove vertex integrality it suffices to repack feasible nonnegative
multipliers onto TU row supports without increasing the column loads.
There is no LP strong duality hypothesis in this reduction.
-/

def cover (A : Matrix R C ℝ) (b : R → ℝ) : Set (C → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x ∈ feasible A b}

/-- This is the structural property supplied by uncrossing and the network
matrix representation. The original full matrix need not be TU. -/
def Repack (A : Matrix R C ℝ) (b : R → ℝ) : Prop :=
  ∀ z : R → ℝ, (∀ r, 0 ≤ z r) →
    ∃ S : Finset R, (A.submatrix (fun i : ↥S => i.val) id).IsTotallyUnimodular ∧
      ∃ w : (↥S → ℝ), w ∈ packing (A.submatrix (fun i => i.val) id) (z ᵥ* A) ∧
        z ⬝ᵥ b ≤ w ⬝ᵥ (fun i => b i.val)

theorem weak_duality {z : R → ℝ} {c : C → ℝ}
    (hx : x ∈ cover A b) (hz : z ∈ packing A c) : z ⬝ᵥ b ≤ c ⬝ᵥ x := by
  calc
    _ ≤ z ⬝ᵥ (A *ᵥ x) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hx.2 i) (hz.1 i)
    _ = (z ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz.2 i) (hx.1 i)

theorem value_of_repack {z : R → ℝ} {c : C → ℝ}
    (hp : Repack A b) (hb : integral b) (hpos : ∀ r, 1 ≤ b r)
    (hc : integral c) (hx : x ∈ cover A b) (hz : z ∈ packing A c)
    (hval : z ⬝ᵥ b = c ⬝ᵥ x) : ∃ k : ℤ, c ⬝ᵥ x = k := by
  obtain ⟨S, tu, w, hw, hwv⟩ := hp z hz.1
  let B := A.submatrix (fun i : ↥S => i.val) id
  let d := fun i : ↥S => b i.val
  have hw' : w ∈ packing B c := ⟨hw.1, fun i => (hw.2 i).trans (hz.2 i)⟩
  have hx' : x ∈ cover B d := ⟨hx.1, fun i => hx.2 i.val⟩
  have hwmax : w ⬝ᵥ d = c ⬝ᵥ x := le_antisymm (weak_duality hx' hw') (hval ▸ hwv)
  have hopt : ∀ u ∈ packing B c, u ⬝ᵥ d ≤ w ⬝ᵥ d :=
    fun u h => (weak_duality hx' h).trans_eq hwmax.symm
  obtain ⟨u, _, hu, huv⟩ := packing_integral_optimum tu hc (fun i => hpos i.val) hw' hopt
  choose y hy using hu
  choose v hv using (fun i : ↥S => hb i.val)
  refine ⟨∑ i, y i * v i, ?_⟩
  rw [← hwmax, ← huv]
  simp [dotProduct, hy, hv]

variable [DecidableEq C]

def augmented (A : Matrix R C ℝ) := fromRows (1 : Matrix C C ℝ) A
def rhs (b : R → ℝ) : C ⊕ R → ℝ := Sum.elim (fun _ => 0) b

omit [Fintype R] in
theorem cover_eq (A : Matrix R C ℝ) (b : R → ℝ) :
    cover A b = feasible (augmented A) (rhs b) := by
  ext y
  have eq : augmented A *ᵥ y = Sum.elim y (A *ᵥ y) := by
    funext i
    cases i with
    | inl j =>
      change ((1 : Matrix C C ℝ) *ᵥ y) j = y j
      rw [one_mulVec]
    | inr r => rfl
  simp only [cover, feasible, Set.mem_ofPred_eq, eq]
  constructor
  · rintro ⟨ha,hb⟩ (j | r)
    · exact ha j
    · exact hb r
  · intro h
    exact ⟨fun j => h (.inl j), fun r => h (.inr r)⟩

omit [Fintype R] [Fintype C] in
theorem augmented_integral (hA : integralMatrix A) : integralMatrix (augmented A) := by
  rintro (j | r) i
  · change ∃ k : ℤ, (1 : Matrix C C ℝ) j i = k
    exact ⟨if j = i then 1 else 0, by simp [Matrix.one_apply]⟩
  · exact hA r i

omit [Fintype R] in
theorem aug_left (A : Matrix R C ℝ) (y : C → ℝ) (j : C) :
    (augmented A *ᵥ y) (.inl j) = y j := by
  change ((1 : Matrix C C ℝ) *ᵥ y) j = y j
  rw [one_mulVec]

omit [Fintype R] in
theorem aug_right (A : Matrix R C ℝ) (y : C → ℝ) (r : R) :
    (augmented A *ᵥ y) (.inr r) = (A *ᵥ y) r := rfl

/-- A nonnegative combination of tight rows gives its own matching dual
certificate. The identity rows contribute only unused column capacity. -/
theorem value_of_tight_combination {c : C → ℝ}
    (hp : Repack A b) (hb : integral b) (hpos : ∀ r, 1 ≤ b r)
    (hc : integral c) (hx : x ∈ cover A b)
    (u : C ⊕ R → ℝ) (hn : ∀ i, 0 ≤ u i)
    (eq : ∀ y, c ⬝ᵥ y = u ⬝ᵥ (tight (augmented A) (rhs b) x *ᵥ y)) :
    ∃ k : ℤ, c ⬝ᵥ x = k := by
  let z := fun r : R => if (A *ᵥ x) r = b r then u (.inr r) else 0
  let a := fun j : C => if x j = 0 then u (.inl j) else 0
  have ha : ∀ j, 0 ≤ a j := fun _ => ite_nonneg (hn _) le_rfl
  have hz : ∀ r, 0 ≤ z r := fun _ => ite_nonneg (hn _) le_rfl
  have splitRow (y : C → ℝ) : c ⬝ᵥ y = a ⬝ᵥ y + z ⬝ᵥ (A *ᵥ y) := by
    rw [eq]
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    simp only [tight_eval, aug_left, aug_right, rhs, Sum.elim_inl, Sum.elim_inr,
      a, z, mul_ite, ite_mul, zero_mul, mul_zero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : (A *ᵥ x) i = b i <;> simp [h]
  have pack : z ∈ packing A c := by
    refine ⟨hz, ?_⟩
    intro i
    have h := splitRow (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, dotProduct_single,
      mul_one, mul_one, mul_one] at h
    linarith only [h, ha i]
  have empty : a ⬝ᵥ x = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : x i = 0 <;> simp [a, hi]
  have matchval : z ⬝ᵥ b = c ⬝ᵥ x := by
    rw [splitRow x, empty, zero_add]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : (A *ᵥ x) r = b r <;> simp [z, hr]
  exact value_of_repack hp hb hpos hc hx pack matchval

/-- Main covering reduction. Uncrossing onto TU supports suffices for
integrality of the full covering polyhedron. The full matrix need not be
TU. The proof needs neither an LP strong duality axiom nor boundedness
of the primal feasible set. -/
theorem cover_integral (hA : integralMatrix A) (hb : integral b)
    (hpos : ∀ r, 1 ≤ b r) (hp : Repack A b)
    (hx : x ∈ (cover A b).extremePoints ℝ) : integral x := by
  have haug : x ∈ (feasible (augmented A) (rhs b)).extremePoints ℝ := by
    rw [← cover_eq]
    exact hx
  let M := tight (augmented A) (rhs b) x
  intro i
  obtain ⟨u,hu⟩ := coordinate haug i
  obtain ⟨k,hk⟩ := positive_shift u
  let a := fun _ : C ⊕ R => (k : ℝ)
  let c := a ᵥ* M
  have ha : integral a := fun _ => ⟨(k : ℤ), by simp [a]⟩
  have hc : integral c := integral_combination (tight_integral (augmented_integral hA)) a ha
  obtain ⟨m,hm⟩ := value_of_tight_combination hp hb hpos hc hx.1 a
    (fun _ => Nat.cast_nonneg _) (fun y => (Matrix.dotProduct_mulVec a M y).symm)
  have eq : ∀ y, (c + Pi.single i 1) ⬝ᵥ y = (a + u) ⬝ᵥ (M *ᵥ y) := by
    intro y
    rw [add_dotProduct, add_dotProduct, single_dotProduct, one_mul, Matrix.dotProduct_mulVec a]
    exact congrArg (fun q => c ⬝ᵥ y + q) (hu y).symm
  obtain ⟨m',hm'⟩ := value_of_tight_combination hp hb hpos
    (integral_add_unit hc i) hx.1 (a + u) hk eq
  refine ⟨m'-m, ?_⟩
  rw [add_dotProduct, single_dotProduct, one_mul] at hm'
  rw [Int.cast_sub]
  linarith only [hm, hm']


section SingleLevel

open Reservations.Cover Reservations.Wall
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem pair_over {adj : V → V → Prop} {S : Finset (Test V)}
    (allTests : ∀ X, X ∈ S ↔ X.Valid adj) {y : Test V → ℝ}
    (hy : Test.Supported adj y) (f : Test V → ℝ) :
    Test.pair y f = ∑ i : ↥S, y i.val * f i.val := by
  rw [sum_coe_sort S (fun i => y i * f i)]
  symm
  refine sum_subset (subset_univ S) fun i _ hi => ?_
  have he := (hy i).2 (fun h => hi ((allTests i).mpr h))
  rw [he, zero_mul]

omit [DecidableEq C] [Fintype C] in
/-- At one node the repacking condition follows from the uncrossing theorem.
Only the positive tests are retained in the new packing. -/
theorem repack_tests {adj : V → V → Prop} (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (S : Finset (Test V)) (allTests : ∀ X, X ∈ S ↔ X.Valid adj)
    (arc : C → Option (V × Option V)) :
    Repack (entryMatrix S arc) (fun i => i.val.demand) := by
  classical
  intro z hz
  let Z := fun X => if h : X ∈ S then z ⟨X,h⟩ else 0
  have supported : Test.Supported adj Z := by
    intro X
    constructor
    · unfold Z
      split
      · exact hz _
      · exact le_rfl
    · intro bad
      exact dite_eq_right (fun h => bad ((allTests X).mp h))
  obtain ⟨y,hy,hloads,hprice,htu⟩ := uncross_tu conn Z supported arc
  let P := univ.filter fun i : ↥S => 0 < y i.val
  let cut : ↥P → ↥(positive y) := fun i =>
    ⟨i.val.val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp i.property).2⟩⟩
  let w := fun i : ↥P => y i.val.val
  have old (f : Test V → ℝ) :
      Test.pair Z f = ∑ i : ↥S, z i * f i.val := by
    rw [pair_over allTests supported]
    refine sum_congr rfl fun i _ => ?_
    simp [Z, i.property]
  have new (f : Test V → ℝ) :
      Test.pair y f = ∑ i : ↥P, w i * f i.val.val := by
    rw [pair_over allTests hy]
    unfold w
    rw [sum_coe_sort P (fun i : ↥S => y i.val * f i.val)]
    symm
    refine sum_subset (subset_univ P) fun i _ hi => ?_
    have he : y i.val = 0 := le_antisymm
      (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))) (hy i.val).1
    rw [he, zero_mul]
  refine ⟨P, htu.submatrix cut id, w, ⟨fun i => (hy _).1, ?_⟩, ?_⟩
  · intro j
    have hh := hloads (arc j)
    rw [new, old] at hh
    exact hh
  · rw [new, old] at hprice
    exact hprice.symm.le

/-- Integrality of the full single-level wall and full-test system.
This uses arbitrary copies, including repeated or excluded columns.
The multi-level LP has additional primary direction constraints. -/
theorem single_level_integral {adj : V → V → Prop}
    (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (S : Finset (Test V)) (allTests : ∀ X, X ∈ S ↔ X.Valid adj)
    (arc : C → Option (V × Option V))
    (hx : x ∈ (cover (entryMatrix S arc) (fun i => i.val.demand)).extremePoints ℝ) :
    integral x := by
  apply cover_integral _ _ _ (repack_tests conn S allTests arc) hx
  · intro i j
    change ∃ z : ℤ, Test.coeff (arc j) i.val = z
    cases arc j with
    | none => exact ⟨0, by simp [Test.coeff]⟩
    | some p =>
      rcases p with ⟨v, _ | e⟩ <;> simp only [Test.coeff] <;> split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
  · intro i
    exact ⟨(2 : ℤ) - i.val.wallSize, by simp [Test.demand]⟩
  · intro i
    have h : (i.val.wallSize : ℝ) ≤ 1 := by
      exact_mod_cast ((allTests _).mp i.property).2
    unfold Test.demand
    linarith only [h]

end SingleLevel
end Reservations.TDI
#print axioms Reservations.TDI.vertex_of_integralValues
#print axioms Reservations.TDI.integral_vertex
#print axioms Reservations.TDI.tight_basis
#print axioms Reservations.TDI.packing_integral_optimum
#print axioms Reservations.TDI.cover_integral
#print axioms Reservations.TDI.single_level_integral
