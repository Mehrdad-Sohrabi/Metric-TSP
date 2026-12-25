import Reservations.SparseTariff
import Reservations.TrialMatrix
import Reservations.PaperAssembly

/-!
# Wiring `Single.endpoint_hit` into `DenseTest`

`TrialInputs` lists, for one region, every sublist `S` of children with `rangeCut p < M` and
every endpoint choice `r`, the explicit remaining inputs of the dense test:

* a family of independent trials (`qt` on a finite type `K`), a trial `t₁` and, per child, two
  trials `t₂ i, t₃ i` carrying its largest weights among the others (`hmax`), weights `h i`
  (`Σ = 1`, `≥ 0`), numbers `A`, `a ≥ 0`, `b ≥ m`, and `R, c` as in `endpoint_hit`;
* the two exceptional layers (`tripleError`, `fourError`) for the actual law;
* the two derivative formulas, with the draft's `Lⱼ = E ℓ(1 + N − Zⱼ)` and
  `D_jk = E d(2 + N − Zⱼ − Z_k)` over the trials (`ChildMatrix.Lfun`, `ChildMatrix.Dfun`);
* the occupancy identity `P(n > 0) = 1 − ∏ⱼ (1 − qⱼ)` (`N ∼ Σ Zⱼ`);
* the eight-coordinate test on the simplex for each child (`BinomialLaw.test`, with the law `py`
  of `min(Y, 5)` of the remaining trials).

`dense_of_trials`: these inputs give `DenseTest`. The per-child matrix input of `endpoint_hit` is
discharged by `TrialMatrix.child_matrix` (prefix coupling and the eight-coordinate reduction).
`needed_of_trials`: the inputs at every eligible region of positive award give `NeededTest`;
`neededOpen_of_trials`, `exteriorOpen_of_trials`: hence `NeededTestOpen` and `ExteriorOpen`.
-/

noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical

theorem cnt_zero_prod {K : Type} [DecidableEq K] (q : K → ℝ) (T : Finset K) :
    Prefix.cnt q T 0 = ∏ j ∈ T, (1 - q j) := by
  induction T using Finset.induction_on with
  | empty => rw [Prefix.cnt_empty]; simp
  | insert a T ha ih => rw [Prefix.cnt_insert_zero ha, ih, prod_insert ha]

theorem pyOf_zero {K : Type} [Fintype K] [DecidableEq K] (q : K → ℝ) (t1 t2 t3 : K) :
    TrialMatrix.pyOf q t1 t2 t3 0 = Prefix.cnt q (TrialMatrix.rest t1 t2 t3) 0 := by
  unfold TrialMatrix.pyOf
  rw [Fintype.sum_eq_single (0 : Fin ((TrialMatrix.rest t1 t2 t3).card + 1))]
  · rw [if_pos (by rfl)]; rfl
  · intro y hy
    rw [if_neg]
    intro h
    apply hy
    have := congrArg Fin.val h
    simp only [TrialMatrix.cap6, Fin.val_zero] at this
    exact Fin.ext (by simp only [Fin.val_zero]; omega)

theorem empty_prod {K : Type} [Fintype K] [DecidableEq K] (q : K → ℝ) {t1 t2 t3 : K}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    (1 - q t1) * (1 - q t2) * (1 - q t3) * TrialMatrix.pyOf q t1 t2 t3 0 = ∏ j, (1 - q j) := by
  have n3 : t3 ∉ TrialMatrix.rest t1 t2 t3 := TrialMatrix.t3_not_rest
  have n2 : t2 ∉ insert t3 (TrialMatrix.rest t1 t2 t3) := by simp [TrialMatrix.rest, h23]
  have n1 : t1 ∉ insert t2 (insert t3 (TrialMatrix.rest t1 t2 t3)) := by
    simp [TrialMatrix.rest, h12, h13]
  rw [pyOf_zero, cnt_zero_prod, TrialMatrix.univ_split (t1 := t1) (t2 := t2)
    (t3 := t3), prod_insert n1, prod_insert n2, prod_insert n3]
  ring

theorem Dfun_nonneg {K : Type} [Fintype K] [DecidableEq K] {qt : K → ℝ}
    (hqt : ∀ j, 0 ≤ qt j ∧ qt j ≤ 1) {r R c M a : ℝ} (hr : 0 ≤ r ∧ r ≤ 1)
    (hR : 0 ≤ R ∧ R ≤ 1/3) (hc : 0 ≤ c ∧ c ≤ 1/4) (ha : 0 ≤ a) (j k : K) :
    0 ≤ ChildMatrix.Dfun (TrialMatrix.trialLaw qt hqt) id r R c M a j k := by
  unfold ChildMatrix.Dfun
  split_ifs
  · exact sum_nonneg fun U _ => mul_nonneg ((TrialMatrix.trialLaw qt hqt).nonneg U)
      (EightCoord.charge_nonneg hr hR hc ha _)
  · exact le_rfl

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- The explicit remaining inputs of the dense test for one region. -/
def TrialInputs (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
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
        0 ≤ BinomialLaw.test (exitMean x ν P)
          (Single.payment (firstPrice s (excess x P) x (castShore P) i)
            (kinkPrice s (excess x P) x (castShore P) i)
            (breakAt s (excess x P) x (castShore P) i) (r i))
          (1 - qt t1) (qt (t2 i)) (qt (t3 i)) (TrialMatrix.pyOf qt t1 (t2 i) (t3 i)) (b i) (r i)
          R c (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) z)

/-- The dense test from the explicit trial inputs. -/
theorem dense_of_trials {s : Stage} {P : Shore n} (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hp0 : 0 ≤ exitMean x ν P) (inputs : TrialInputs L hx ν s P hp) :
    DenseTest L hx ν s P hp := by
  intro S hS hM r hr
  obtain ⟨K, hK, hKd, qt, hqt, t1, t2, t3, h, A, a, b, R, c, hrR, hR0, hRu, hc0, h1, h2, h4,
    hmb, ha, hs, hw, hdist, hmax, htri, hfour, hfirst, hsecond, hocc, htest⟩ :=
    inputs S hS hM r hr
  set q := Conditioned.draws P hx ν hp
  set Q := castShore P
  have hm0 : ∀ i ∈ S, 0 ≤ means q Q i := fun i _ =>
    sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have hM0 : 0 ≤ ∑ i ∈ S, means q Q i := sum_nonneg hm0
  have hR' : 0 ≤ R ∧ R ≤ 1/3 := ⟨hR0, by linarith⟩
  have hc' : 0 ≤ c ∧ c ≤ 1/4 := ⟨hc0, by linarith⟩
  have hr1 : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1 := fun i hi => ⟨(hrR i hi).1, by linarith [(hrR i hi).2]⟩
  refine Single.endpoint_hit q S (fun w => exits Q w) (fun w => ∑ i ∈ S, exits Q w i)
    (fun w => rfl) r a b (means q Q)
    (fun i => Single.payment (firstPrice s (excess x P) x Q i) (kinkPrice s (excess x P) x Q i)
      (breakAt s (excess x P) x Q i) (r i))
    hrR hR0 hRu hc0 h1 h2 h4 (exitMean x ν P) hp0 hm0 hmb h
    (fun i j => ChildMatrix.Lfun (TrialMatrix.trialLaw qt hqt) id (r i) j) A
    (fun i j k => ChildMatrix.Dfun (TrialMatrix.trialLaw qt hqt) id (r i) R c
      (∑ i ∈ S, means q Q i) (a i) j k)
    hs hw (fun i hi j k => Dfun_nonneg hqt (hr1 i hi) hR' hc' (ha i hi) j k)
    htri hfour hfirst hsecond ?_
  intro i hi
  have hcm := TrialMatrix.child_matrix hqt (hdist i hi).1 (hdist i hi).2.1 (hdist i hi).2.2
    (hw i hi) (hs i hi) (hmax i hi) (b := b i) (r := r i) (R := R) (c := c) (a := a i)
    (P := exitMean x ν P)
    (H := Single.payment (firstPrice s (excess x P) x Q i) (kinkPrice s (excess x P) x Q i)
      (breakAt s (excess x P) x Q i) (r i))
    (M := ∑ i ∈ S, means q Q i)
    ((hm0 i hi).trans (hmb i hi)) (hr1 i hi) hR' hc' (ha i hi) (mul_nonneg hp0 hM0) (htest i hi)
  rw [empty_prod qt (hdist i hi).1 (hdist i hi).2.1 (hdist i hi).2.2] at hcm
  rw [hocc]
  exact hcm

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The explicit trial inputs at every eligible region of positive award. -/
def TrialInputsAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.TrialInputs H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

/-- `NeededTest` from the explicit trial inputs at every eligible region of positive award. -/
theorem needed_of_trials (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : H.TrialInputsAll ν) : H.NeededTest ν := by
  intro R hR hpos hp
  obtain ⟨_, hne, _, hlt⟩ := scheduled_P R hR
  have hp0 : 0 ≤ exitMean x ν (rootFree R.P) :=
    (by norm_num : (0:ℝ) ≤ 2).trans (Exterior.Trees.RegionList.p_bounds hx ν hν hne hlt).1
  exact Stage.dense_of_trials H.regionList hx ν hp hp0 (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- `NeededTestOpen` from a max-entropy limit and the explicit trial inputs. -/
theorem neededOpen_of_trials {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧ L.TrialInputsAll ν) :
    NeededTestOpen L := by
  obtain ⟨ν, hν, hin⟩ := h
  exact ⟨ν, hν, L.needed_of_trials ν hν hin⟩

/-- The exterior ledger from a max-entropy limit and the explicit trial inputs. -/
theorem exteriorOpen_of_trials (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧ L.TrialInputsAll ν) :
    ExteriorOpen L :=
  exteriorOpen_of_test hn hc unit (neededOpen_of_trials h)

end Reservations.Assembly
