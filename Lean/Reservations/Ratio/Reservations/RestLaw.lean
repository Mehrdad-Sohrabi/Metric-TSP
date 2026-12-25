import Reservations.DenseWiring

/-!
# The remaining count is an independent sum (bridge to `BinomialLaw.matrix_binomial`)

* `subLaw q T`: the law of the success set of independent trials on `T`, on all subsets.
* `subLaw_indep`: its count is an `IndependentSum` (`Trials.generating = Trials.trials`).
* `lawOf_eq`: the law of `min(|S|, 5)` is `TrialMatrix.pyOf`; `subLaw_mean`: `E|S| = Σ_{j∈T} q j`.
* `test_of_binomial`: the eight-coordinate test at the remaining count's law `pyOf` follows from
  the test at every shifted binomial law `k + Bin(m, x)` with `k + m x = Σ_{j ∈ rest} q j`
  ("As in Lemma ext:bern it suffices to take `Y = k + Bin(m, s/m)`").
* `TrialInputsBin`, `trialInputs_of_bin`, `dense_of_trials_bin`: the dense test from inputs whose
  last condition is stated only for shifted binomial laws.
-/

noncomputable section
namespace Reservations.Exterior.RestLaw
open Finset Polynomial
open Reservations.Exterior.Trials (generating trials IndependentSum)

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The law of the success set of independent trials on `T`. -/
def subLaw (q : K → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) : Law (Finset K) where
  mass U := if U ⊆ T then Prefix.wgt q T U else 0
  nonneg U := by
    split_ifs
    · exact Prefix.wgt_nonneg hq T U
    · exact le_rfl
  normalized := by
    rw [← sum_filter]
    have hf : univ.filter (fun U : Finset K => U ⊆ T) = T.powerset := by ext; simp
    rw [hf]
    have := Prefix.E_one (q := q) T
    unfold Prefix.E at this
    simpa using this

theorem subLaw_avg {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K)
    (F : Finset K → ℝ) : (subLaw q hq T).avg F = Prefix.E q T F := by
  unfold Law.avg subLaw Prefix.E
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  have hf : univ.filter (fun U : Finset K => U ⊆ T) = T.powerset := by ext; simp
  rw [hf]

theorem gen_eq {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) :
    generating (subLaw q hq T) (fun U => U.card) = trials (fun i : T => q i) := by
  unfold generating trials
  rw [prod_coe_sort T (fun i => C (q i) * X + C (1 - q i)), prod_add]
  unfold subLaw
  simp only [apply_ite C, map_zero, ite_mul, zero_mul]
  rw [← sum_filter]
  have hf : univ.filter (fun U : Finset K => U ⊆ T) = T.powerset := by ext; simp
  rw [hf]
  refine sum_congr rfl fun U _ => ?_
  unfold Prefix.wgt
  rw [prod_mul_distrib, prod_const, ← map_prod, ← map_prod, C_mul]
  ring

theorem subLaw_indep {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) :
    IndependentSum (subLaw q hq T) (fun U => U.card) :=
  ⟨T, inferInstance, fun i => q i, fun i => ⟨(hq i).1, (hq i).2⟩, gen_eq hq T⟩

theorem layer_card {q : K → ℝ} (T : Finset K) (y : ℕ) (g : ℕ → ℝ) :
    Prefix.layer q T y (fun U => g U.card) = g y * Prefix.cnt q T y := by
  unfold Prefix.cnt Prefix.layer Prefix.E
  beta_reduce
  rw [mul_sum]
  refine sum_congr rfl fun U _ => ?_
  split_ifs with h
  · rw [h]; ring
  · ring

theorem lawOf_eq {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t1 t2 t3 : K) :
    BinomialLaw.lawOf (subLaw q hq (TrialMatrix.rest t1 t2 t3)) (fun U => U.card) =
      TrialMatrix.pyOf q t1 t2 t3 := by
  funext y'
  unfold BinomialLaw.lawOf TrialMatrix.pyOf
  rw [subLaw_avg, Prefix.E_eq_layers]
  beta_reduce
  have e : ∀ y : Fin ((TrialMatrix.rest t1 t2 t3).card + 1),
      TrialMatrix.cap6 y = BinomialLaw.cap (y : ℕ) := fun y => rfl
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun y => if BinomialLaw.cap y = y' then
    Prefix.cnt q (TrialMatrix.rest t1 t2 t3) y else 0)]
  refine sum_congr rfl fun y _ => ?_
  rw [layer_card (q := q) _ y (fun n => if BinomialLaw.cap n = y' then (1:ℝ) else 0)]
  split_ifs <;> ring

theorem subLaw_mean {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (T : Finset K) :
    (subLaw q hq T).avg (fun U => (U.card : ℝ)) = ∑ j ∈ T, q j := by
  rw [← Trials.gen_mean, gen_eq hq T, Trials.trials_mean]
  exact sum_coe_sort T q

/-- The eight-coordinate test at the remaining count's law from the test at every shifted
binomial law of the same mean. -/
theorem test_of_binomial {q : K → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t1 t2 t3 : K)
    {P H b r R c M a : ℝ} (z : Fin 8 → ℝ)
    (hbin : ∀ (k m : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 →
      (k:ℝ) + m * x = ∑ j ∈ TrialMatrix.rest t1 t2 t3, q j →
      0 ≤ BinomialLaw.test P H (1 - q t1) (q t2) (q t3) (BinomialLaw.binLaw k m x) b r R c M a z) :
    0 ≤ BinomialLaw.test P H (1 - q t1) (q t2) (q t3) (TrialMatrix.pyOf q t1 t2 t3)
      b r R c M a z := by
  rw [← lawOf_eq hq t1 t2 t3]
  exact BinomialLaw.matrix_binomial (subLaw_indep hq _) P H (1 - q t1) (q t2) (q t3) b r R c M a z
    (fun k m x h0 h1 hk => hbin k m x h0 h1 (hk.trans (subLaw_mean hq _)))

end Reservations.Exterior.RestLaw

namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- `TrialInputs` with the eight-coordinate test required only at shifted binomial laws
`k + Bin(m, x)` of the remaining count's mean. -/
def TrialInputsBin (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P),
    rangeCut (exitMean x ν P) < ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i →
    ∀ r : Shore (n+1) → ℝ, (∀ i ∈ S, r i = 0 ∨ r i = breakAt s (excess x P) x (castShore P) i) →
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (qt : K → ℝ)
      (hqt : ∀ j, 0 ≤ qt j ∧ qt j ≤ 1) (t1 : K) (t2 t3 : Shore (n+1) → K)
      (h : Shore (n+1) → K → ℝ) (A : Shore (n+1) → K → K → ℝ) (a b : Shore (n+1) → ℝ)
      (R c : ℝ),
      (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) ∧ 0 ≤ R ∧ R ≤ 0.275 ∧ 0 ≤ c ∧ R ≤ 6*c ∧ R^2 ≤ 2*c ∧
      4*c ≤ 1 ∧
      (∀ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i ≤ b i) ∧
      (∀ i ∈ S, 0 ≤ a i) ∧ (∀ i ∈ S, ∑ j, h i j = 1) ∧ (∀ i ∈ S, ∀ j, 0 ≤ h i j) ∧
      (∀ i ∈ S, t1 ≠ t2 i ∧ t1 ≠ t3 i ∧ t2 i ≠ t3 i) ∧
      (∀ i ∈ S, ∀ j ∈ TrialMatrix.rest t1 (t2 i) (t3 i), h i j ≤ h i (t2 i) ∧ h i j ≤ h i (t3 i)) ∧
      (∀ i ∈ S, (Conditioned.draws P hx ν hp).avg (fun w => Single.tripleError
        (exits (castShore P) w) (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) a
        i (∑ i ∈ S, exits (castShore P) w i)) ≤ 0) ∧
      (Conditioned.draws P hx ν hp).avg (fun w => Single.fourError S (exits (castShore P) w)
        (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) a
        (∑ i ∈ S, exits (castShore P) w i)) ≤ 0 ∧
      (∀ i ∈ S, (Conditioned.draws P hx ν hp).avg (fun w => (exits (castShore P) w i : ℝ) *
        Single.lengthCharge (r i) (∑ i ∈ S, exits (castShore P) w i)) =
        means (Conditioned.draws P hx ν hp) (castShore P) i *
          ∑ j, h i j * ChildMatrix.Lfun (TrialMatrix.trialLaw qt hqt) id (r i) j) ∧
      (∀ i ∈ S, (Conditioned.draws P hx ν hp).avg (fun w =>
        (Single.ordered (exits (castShore P) w i) : ℝ) * Single.charge (r i) R c
          (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i)
          (∑ i ∈ S, exits (castShore P) w i)) =
        ∑ j, ∑ k, (means (Conditioned.draws P hx ν hp) (castShore P) i ^ 2 * h i j * h i k -
          A i j k ^ 2) * ChildMatrix.Dfun (TrialMatrix.trialLaw qt hqt) id (r i) R c
            (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) j k) ∧
      (Conditioned.draws P hx ν hp).avg (fun w => Single.occ (∑ i ∈ S, exits (castShore P) w i)) =
        1 - ∏ j, (1 - qt j) ∧
      (∀ i ∈ S, ∀ z : Fin 8 → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j = 1 →
        ∀ (k m : ℕ) (y : ℝ), 0 ≤ y → y ≤ 1 →
          (k:ℝ) + m * y = ∑ j ∈ TrialMatrix.rest t1 (t2 i) (t3 i), qt j →
        0 ≤ BinomialLaw.test (exitMean x ν P)
          (Single.payment (firstPrice s (excess x P) x (castShore P) i)
            (kinkPrice s (excess x P) x (castShore P) i)
            (breakAt s (excess x P) x (castShore P) i) (r i))
          (1 - qt t1) (qt (t2 i)) (qt (t3 i)) (BinomialLaw.binLaw k m y) (b i) (r i)
          R c (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) z)

theorem trialInputs_of_bin {s : Stage} {P : Shore n} (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hin : TrialInputsBin L hx ν s P hp) : TrialInputs L hx ν s P hp := by
  intro S hS hM r hr
  obtain ⟨K, hK, hKd, qt, hqt, t1, t2, t3, h, A, a, b, R, c, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    e10, e11, e12, e13, e14, e15, e16, e17, e18, hbin⟩ := hin S hS hM r hr
  exact ⟨K, hK, hKd, qt, hqt, t1, t2, t3, h, A, a, b, R, c, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    e10, e11, e12, e13, e14, e15, e16, e17, e18,
    fun i hi z hz hz1 => RestLaw.test_of_binomial hqt t1 (t2 i) (t3 i) z (hbin i hi z hz hz1)⟩

/-- The dense test from the trial inputs with the test only at shifted binomial laws. -/
theorem dense_of_trials_bin {s : Stage} {P : Shore n} (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hp0 : 0 ≤ exitMean x ν P) (hin : TrialInputsBin L hx ν s P hp) :
    DenseTest L hx ν s P hp :=
  dense_of_trials L hx ν hp hp0 (trialInputs_of_bin L hx ν hp hin)

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The binomial trial inputs at every eligible region of positive award. -/
def TrialInputsAllBin (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.TrialInputsBin H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

theorem trialInputsAll_of_bin (ν : TreeDist n (internal x)) (h : H.TrialInputsAllBin ν) :
    H.TrialInputsAll ν :=
  fun R hR hpos hp => Stage.trialInputs_of_bin H.regionList hx ν hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- The exterior ledger from a max-entropy limit and the binomial trial inputs. -/
theorem exteriorOpen_of_trials_bin (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.TrialInputsAllBin ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, hin⟩ := h
  exact exteriorOpen_of_trials hn hc unit ⟨ν, hν, L.trialInputsAll_of_bin ν hin⟩

end Reservations.Assembly
