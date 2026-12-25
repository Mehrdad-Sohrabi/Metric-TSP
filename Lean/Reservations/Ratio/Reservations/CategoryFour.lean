import Reservations.DonorTopBounds
import Reservations.FilteredDonorTables
import Reservations.MeanMidDouble
import Reservations.RawLinkD

/-!
# A doubly represented lower donor in the category-4 case

We allow the upper mark to lie in the span of the lower panel, even if the
two mark tops are equal. The zero condition for the upper mark is then
a single homogeneous equation on the four raw panel bits. The table bound
uses the checked adaptiveC certificates and the rawLinkD_samples bridge.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

theorem quarter_of_adaptive {l : ℕ} {xs : List DonorPanels.Sample}
    (ok : DonorPanels.adaptiveC l xs = true) (hl : l / 100 = 3)
    (k : ℕ) (hk : k < 16) : System.quarterTest xs k := by
  have hn : l ≠ 100 := by omega
  have hall : ((DonorPanels.masks l).all fun j =>
      let ys := xs.filter (fun e => DonorPanels.ker j e.1)
      decide (4 * DonorPanels.total ys (fun e => DonorPanels.clip e.2.2) ≥
        DonorPanels.EE * ys.length)) = true := by
    simp only [DonorPanels.adaptiveC, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hn] at ok
    tauto
  have hm : k ∈ DonorPanels.masks l := by simp [DonorPanels.masks,hl,hk]
  have h := of_decide_eq_true ((List.all_eq_true.mp hall) k hm)
  exact h

def fourCode (a b c d : F) : ℕ := a.val + 2*b.val + 4*c.val + 8*d.val

theorem fourCode_lt : ∀ a b c d : F, fourCode a b c d < 16 := by decide +kernel

theorem fourCode_ker : ∀ a b c d z w g h : F,
    DonorPanels.ker (fourCode a b c d) (fourCode z w g h) = true ↔
      a*z + b*w + c*g + d*h = 0 := by decide +kernel

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem quarter_double {i : J} (P : D.Doubled i) (t : Bool) (k : ℕ) (hk : k < 16) :
    quarterTest (sampleD (Profile.double P).code 2 t) k := by
  have h3 := code_double P
  cases hl : (Profile.double P).code
  · rw [hl] at h3; norm_num [number] at h3
  · rw [hl] at h3; norm_num [number] at h3
  · rw [hl] at h3; norm_num [number] at h3
  · cases t
    · exact quarter_of_adaptive DonorPanels.adaptive_310_0 rfl k hk
    · exact quarter_of_adaptive DonorPanels.adaptive_310_1 rfl k hk
  · cases t
    · exact quarter_of_adaptive DonorPanels.adaptive_311_0 rfl k hk
    · exact quarter_of_adaptive DonorPanels.adaptive_311_1 rfl k hk
  · cases t
    · exact quarter_of_adaptive DonorPanels.adaptive_320_0 rfl k hk
    · exact quarter_of_adaptive DonorPanels.adaptive_320_1 rfl k hk
  · cases t
    · exact quarter_of_adaptive DonorPanels.adaptive_321_0 rfl k hk
    · exact quarter_of_adaptive DonorPanels.adaptive_321_1 rfl k hk
  · cases t
    · exact quarter_of_adaptive DonorPanels.adaptive_330_0 rfl k hk
    · exact quarter_of_adaptive DonorPanels.adaptive_330_1 rfl k hk
  · cases t
    · exact quarter_of_adaptive DonorPanels.adaptive_331_0 rfl k hk
    · exact quarter_of_adaptive DonorPanels.adaptive_331_1 rfl k hk

def normalD (u : Option (Fin 4) → F) :=
  fourCode (u none + u (some 0)) (u (some 2)) (u (some 1)) (u (some 3))

theorem double_zero_ker {j : J} (q : D.SinglePair j) (P : D.Doubled q.i)
    {u : Option (Fin 4) → F}
    (hu : combination (D.singleRows P.i P.k P.l P.d P.b P.c) u = D.mark q.k)
    (x : Mask A) (ha : x (D.mark q.i) = 0) :
    x (D.mark q.k) = 0 ↔ DonorPanels.ker (normalD u)
      (rawBitsD (observe (D.doubleRows q.i P.i P.k P.l P.zero P.d P.b P.c) x)) = true := by
  have hp : x (D.value P.i P.d) = x (D.value P.k P.b) := by
    rw [P.left,map_add] at ha
    exact add_right_cancel (ha.trans (double_zero _).symm)
  change x (D.mark q.k) = 0 ↔ DonorPanels.ker (normalD u)
      (fourCode (x (D.value P.k P.b)) (x (D.value P.l P.c)) (x (D.mark P.k)) (x (D.mark P.l))) = true
  rw [normalD,fourCode_ker]
  have h := congrArg x hu
  change x (∑ t, u t • D.singleRows P.i P.k P.l P.d P.b P.c t) = x (D.mark q.k) at h
  rw [Fintype.sum_option,Fin.sum_univ_four] at h
  simp only [singleRows,adjoin,Option.elim,pairRows,Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
    map_add,map_smul,smul_eq_mul,hp] at h
  rw [← h]
  ring_nf

theorem lowQuarter_double_span (reg : D.Regular) (hh : D.Distinct)
    {j : J} (q : D.SinglePair j) (P : D.Doubled q.i) {u : Option (Fin 4) → F}
    (hu : combination (D.singleRows P.i P.k P.l P.d P.b P.c) u = D.mark q.k) :
    LowQuarter q (.double P) := by
  let t := (Profile.double P).zero != q.b
  let k := normalD u
  let ys := (sampleD (Profile.double P).code 2 t).filter (fun e => DonorPanels.ker k e.1)
  obtain ⟨h1,h2⟩ := rawLinkD_samples reg hh P 2 (Or.inr rfl) t (DonorPanels.ker k)
  rw [activeDatum_two] at h1 h2
  have ch : ∀ x s, lowTest q (.double P) x s =
      ((Profile.double P).addr x s = ((0:F),(0:F),t) ∧ DonorPanels.ker k
        (rawBitsD (observe (D.doubleRows q.i P.i P.k P.l P.zero P.d P.b P.c) x)) = true) := by
    intro x s
    apply propext
    unfold lowTest
    have hc : (Profile.double P).addr x s = ((0:F),(0:F),t) → x (D.mark q.i) = 0 :=
      fun ha => (symbol_five.mp ((addr_low_gen (Profile.double P) q.b x s).mp ha)).1
    exact and_congr_right fun h => double_zero_ker q P hu x (hc h)
  have ih : 50000000000 * (ys.length : ℤ) ≤
      4 * DonorPanels.total ys (fun e => DonorPanels.clip e.2.2) :=
    quarter_double P t k (fourCode_lt _ _ _ _)
  have rh : (50000000000 : ℝ) * (ys.length : ℝ) ≤
      4 * (DonorPanels.total ys (fun e => DonorPanels.clip e.2.2) : ℝ) := by exact_mod_cast ih
  unfold LowQuarter
  simp only [ch]
  unfold ys at rh
  linarith only [h1,h2,rh]

/-- A double lower donor suffices for the category-4 rates, irrespective of the
upper donor's layout or the relative order of the two mark tops. -/
theorem meanBounds_double_all (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {P : D.Doubled q.i}
    (hZ : Z q.i = .double P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hout : ∀ u : Option (Fin 4) → F,
      combination (D.singleRows P.i P.k P.l P.d P.b P.c) u ≠ D.mark q.k
  · exact meanBounds_mid_span_double reg hh Z w q hpc hZ top hml hout
      (by linarith) (by linarith) b C
  · push Not at hout
    obtain ⟨u,hu⟩ := hout
    refine meanBounds_low_quarter reg hh Z w q hpc
      (below_of_top_lt top (by omega)) ?_ hα hβ b C
    rw [hZ]
    exact lowQuarter_double_span reg hh q P hu

end System
end Reservations.Selection
end

/-!
# Category 4 with a common marked top

If normal 7 cuts down a type-one lower panel, the upper donor is
unrepresented or has an unrestricted single panel. This closes all
marked-top branches at the category-4 prices.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem fresh_upper_not_span {j : J} (q : D.SinglePair j) {R₀ : Type} [Fintype R₀]
    {r₀ : R₀ → A} (pf : D.Fresh r₀) (plow : ∀ t, D.Below (D.ht q.i) (r₀ t)) {a : A}
    (ta : D.Top (D.ht q.k) a) {m : ℕ} (top : D.Top m (D.mark q.i)) (hml : m < D.ht q.i)
    (hspan : ∀ u : R₀ → F, combination r₀ u ≠ D.mark q.i) (b : Bool) :
    D.Fresh (Sum.elim (adjoin a r₀) ![D.mark q.i, D.value q.i q.b, D.value j b]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have t₁ := D.top q.i q.b
  have t₂ := D.top j b
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim (adjoin a r₀) ![D.mark q.i, D.value q.i q.b, D.value j b] i) = 0
      at hu
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_three] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, adjoin, Option.elim, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu
    have ha2 : D.test (D.ht j) a = 0 := ta.1 _ (by omega)
    have h1a : D.test (D.ht q.k) (D.value q.i q.b) = 0 := t₁.1 _ (by omega)
    have hr2 : ∀ t, D.test (D.ht j) (r₀ t) = 0 := fun t => plow t _ (by omega)
    have hr1 : ∀ t, D.test (D.ht q.k) (r₀ t) = 0 := fun t => plow t _ (by omega)
    have hrl : ∀ t, D.test (D.ht q.i) (r₀ t) = 0 := fun t => plow t _ le_rfl
    have h02 : D.test (D.ht j) (D.mark q.i) = 0 := top.1 _ (by omega)
    have h01 : D.test (D.ht q.k) (D.mark q.i) = 0 := top.1 _ (by omega)
    have h0l : D.test (D.ht q.i) (D.mark q.i) = 0 := top.1 _ (by omega)
    have h12' : D.test (D.ht j) (D.value q.i q.b) = 0 := t₁.1 _ (by omega)
    have e2' : u (Sum.inr 2) = 0 := by
      have e := congrArg (D.test (D.ht j)) hu
      simpa [map_add, map_sum, map_smul, ha2, hr2, h02, h12', t₂.2] using e
    have ea : u (Sum.inl none) = 0 := by
      have e := congrArg (D.test (D.ht q.k)) hu
      simpa [map_add, map_sum, map_smul, ta.2, hr1, h01, h1a, e2'] using e
    have e1' : u (Sum.inr 1) = 0 := by
      have e := congrArg (D.test (D.ht q.i)) hu
      simpa [map_add, map_sum, map_smul, ea, hrl, h0l, t₁.2, e2'] using e
    rw [ea, e1', e2'] at hu
    simp only [zero_smul, zero_add, add_zero] at hu
    have e0 : u (Sum.inr 0) = 0 := by
      rcases binary (u (Sum.inr 0)) with h | h
      · exact h
      · exfalso
        rw [h, one_smul] at hu
        apply hspan (fun t => u (Sum.inl (some t)))
        change (∑ t, u (Sum.inl (some t)) • r₀ t) = D.mark q.i
        have h2 := congrArg (· + D.mark q.i) hu
        simp only [zero_add] at h2
        rw [add_assoc, double_zero, add_zero] at h2
        exact h2
    rw [e0, zero_smul, add_zero] at hu
    have hl : (fun t => u (Sum.inl (some t))) = 0 := pf.inj (hu.trans (map_zero _).symm)
    funext i
    rcases i with (_ | i) | i
    · exact ea
    · exact congrFun hl i
    · fin_cases i
      · exact e0
      · exact e1'
      · exact e2'
  · have nj := D.bound j
    rintro ((_ | i) | i)
    · exact below_of_top_lt ta (by omega)
    · exact pf.bounded i
    · fin_cases i
      · exact below_of_top_lt top (by omega)
      · exact below_of_top_lt t₁ (by omega)
      · exact below_of_top_lt t₂ nj

variable [Fintype J]

theorem meanBounds_upper_outside (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {W : D.SinglePair q.k}
    {T : ℕ} (ta : D.Top T (D.mark q.i))
    (hZ : Z q.k = .single W) (hwl : D.ht W.k < D.ht q.i)
    (hspan : ∀ u : Fin 4 → F, combination (D.pairRows W.i W.k W.b W.c) u ≠ D.mark q.i)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e1 : D.ht W.i < D.ht W.k := W.earlier
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have ne : W.i ≠ W.k := fun e => by rw [e] at e1; exact lt_irrefl _ e1
  have hnz : number (Z q.k).code ≠ 0 := by rw [hZ]; exact code_single_ne W
  let G := freeSingleAt hh hZ
  have inj : Function.Injective (Sum.elim G.coins ![q.i, j]) := by
    intro a c hac
    rcases a with a | a <;> rcases c with c | c
    · exact congrArg Sum.inl (G.coin_inj hac)
    · change ![q.k, W.i, W.k] a = ![q.i, j] c at hac
      have eq := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at eq <;> omega
    · change ![q.i, j] a = ![q.k, W.i, W.k] c at hac
      have eq := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at eq <;> omega
    · have eq := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at eq ⊢ <;> omega
  have fr : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b]) :=
    fresh_upper_not_span q (D.pair_fresh hh ne W.b W.c)
      (D.pair_lower W.b W.c (by omega) hwl) (D.top q.k W.zero) ta
      (D.lower_top ta (D.mark_lower q.i)) hspan b
  have hfl : ∀ x s, x (D.mark q.k) = 0 → s q.k ≠ q.c →
      ¬ (number (Z q.k).code = 100 ∧ ((Z q.k).item x s).key = 33) → 0 ≤ w.floor q.k q.c x s :=
    fun x s _ _ h33 => w.floor_nonneg q.k q.c x s h33
  have hC := meanC_upper_free reg hh Z w q hpc G hnz b C inj fr hfl
  have hB := meanB_upper_free reg hh Z w q hpc G hnz b C inj fr hfl
  have hL : (1:ℝ)/4 ≤ lowC (Z q.k).code := by
    unfold lowC
    split_ifs <;> norm_num
  constructor
  · unfold Totals.takeC
    linarith
  · unfold Totals.takeB
    linarith

theorem meanBounds_common_marked (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {M : J} (tm : D.Top (D.ht M) (D.mark q.k))
    (ta : D.Top (D.ht M) (D.mark q.i))
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hml := D.lower_top ta (D.mark_lower q.i)
  cases hZ : Z q.i with
  | empty _ =>
    have hz : number (Z q.i).code = 0 := by rw [hZ]; rfl
    exact meanBounds_marked_zero reg hh Z w hw hfr q hpc tm hml (Or.inr ⟨ta,hz⟩)
      hα (by linarith) b C
  | double P => exact meanBounds_double_all reg hh Z w q hpc hZ tm hml hα hβ b C
  | single P =>
    by_cases hs : ∀ u : Fin 4 → F, combination (D.pairRows P.i P.k P.b P.c) u = D.mark q.k →
        D.pairedChild q.i ∨ normalS u ≠ 7
    · exact meanBounds_single_safe reg hh Z w q hpc hZ tm hml hs hα hβ b C
    push Not at hs
    obtain ⟨u,hu,_,hu7⟩ := hs
    have htop := D.unique_top (D.repr_top P.c P.b P.earlier (P.pair.trans (add_comm _ _))) ta
    have ht : D.Top (D.ht P.k) (D.mark q.k) := by rw [htop]; exact tm
    have hf := normal7_form P ht hu hu7
    cases hW : Z q.k with
    | empty _ =>
      have hz : number (Z q.k).code = 0 := by rw [hW]; rfl
      exact meanBounds_marked_zero reg hh Z w hw hfr q hpc tm hml (Or.inl ⟨tm,hz⟩)
        hα (by linarith) b C
    | double W => exact (normal7_no_double hh P ht hf W).elim
    | single W =>
      have e := D.unique_top (D.repr_top W.c W.b W.earlier (W.pair.trans (add_comm _ _))) tm
      exact meanBounds_upper_outside reg hh Z w q hpc ta hW (by omega)
        (normal7_outside hh P ht hf W) hα (by linarith) b C

end Reservations.Selection.System
end

/-!
# The two source inequalities in category 4 of Section 13.7

The rates in this case are alpha = 64, beta = 0. This theorem holds for
every type-one owner whose donor indices exceed both mark tops and whose
rates obey these inequalities. It is conditional on the displayed local
properties of the type-zero plan.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 800000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem meanBounds_category_four (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w) (hbu : SingletonBudget w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {m T : ℕ} (tm : D.Top m (D.mark q.k)) (ta : D.Top T (D.mark q.i))
    (hml : m < D.ht q.i) (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0)
    (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases same : m = T
  · subst T
    by_cases hM : ∃ M : J, D.ht M = m
    · obtain ⟨M,rfl⟩ := hM
      exact meanBounds_common_marked reg hh Z w hw hfr q hpc tm ta hα hβ b C
    · push Not at hM
      exact meanBounds_common_unmarked reg hh Z w hw hbu q hpc tm ta hM hα hβ b C
  · exact meanBounds_unequal_tops reg hh Z w hw hfr hun q hpc tm ta same hml hα
      (by linarith) b C

end Reservations.Selection.System
end
