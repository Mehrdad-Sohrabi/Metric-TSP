import Reservations.ChildShift
import Reservations.LowerUnmarked
import Reservations.PaperSingle

/-!
# The full regime of either donor at a marked top

Section 13, `donor:source`, equations `donor:means`. With both donor slots above
the mark tops, the joint panel imposes two zero equations on the low mask bits.
Any two additional zero equations keep at least one quarter of the conditional
mass by homogeneous halving, even when the marks have equal tops or the equations
are dependent. For a type-zero donor at a marked top this is enough for the two
mean inequalities with α and β at most 64.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

def donorHigh {j : J} (q : D.SinglePair j) (b C stateC : Bool)
    (v : Fin 3 → F) (t : Fin 3 → Bool) : ℝ :=
  if stateC then jcHigh q b C ![0,v 0,v 1,v 2] t else jbHigh q b C ![0,v 0,v 1,v 2] t

/-- Separating the five rows into two low homogeneous tests and three high slots. -/
theorem stage_donor_split (hh : D.Distinct) {j : J} (q : D.SinglePair j) (b C stateC : Bool)
    (x : Mask A) (s : J → Bool) :
    D.stage j b C (if stateC then !C else false) x s *
        (Profile.single q).event (if stateC then 55 else 33) x s =
      (miss (D.mark q.k) x * miss (D.mark q.i) x) *
        donorHigh q b C stateC (observe ![D.value q.i q.b,D.value q.k q.c,D.value j b] x)
          (s ∘ ![q.k, j, q.i]) := by
  cases stateC
  · change D.stage j b C false x s * (Profile.single q).event 33 x s = _
    rw [stage_e33_high q (D.chooseProfile hh q.i) b C x s]
    by_cases h : x (D.mark q.i) = 0 <;>
      simp [donorHigh, jbHigh, observe, miss, ind, h] <;> rfl
  · change D.stage j b C (!C) x s * (Profile.single q).event 55 x s = _
    rw [stage_e55_high q (D.chooseProfile hh q.i) b C x s]
    by_cases h : x (D.mark q.i) = 0 <;>
      simp [donorHigh, jcHigh, observe, miss, ind, h] <;> rfl

/-- A homogeneous pair of tests uses at most three quarters of a joint donor panel. -/
theorem donor_pair_mass (reg : D.Regular) (hh : D.Distinct) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (hlo : D.Below (D.ht q.i) (D.mark q.k)) {u v : A}
    (hu : D.Below (D.ht q.i) u) (hv : D.Below (D.ht q.i) v) (b C stateC : Bool) :
    (1:ℝ)/128 ≤ D.stageMean j b C (if stateC then !C else false)
      (fun x s => (Profile.single q).event (if stateC then 55 else 33) x s *
        ind (x u = 0 ∧ x v = 0)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have e5 : D.ht q.i < D.n := D.bound q.i
  have hr : D.HighRows (D.ht q.i) ![D.value q.i q.b, D.value q.k q.c, D.value j b] :=
    highRows3 (D.top q.i q.b) (D.top q.k q.c) (D.top j b) e3 e4 (D.bound j) le_rfl
  have hj : ∀ t, D.ht q.i ≤ D.ht (![q.k, j, q.i] t) := by
    intro t
    fin_cases t <;> simp <;> omega
  let H : Draw J A := fun x s =>
    donorHigh q b C stateC (observe ![D.value q.i q.b, D.value q.k q.c, D.value j b] x)
      (s ∘ ![q.k, j, q.i])
  have hH : 0 ≤ D.mean H := by
    rw [← D.mean_const 0]
    apply D.mean_mono
    intro x s
    cases stateC
    · exact ind_nonneg _
    · exact ind_nonneg _
  let f : Mask A → ℝ := fun x => miss (D.mark q.k) x * miss (D.mark q.i) x
  let g : Mask A → ℝ := fun x => f x * miss u x * miss v x
  have low (a : A) (ha : D.Below (D.ht q.i) a) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss a x) :=
    (Readable.mask ha).comp (fun y => ind (y = 0))
  have rf : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => f x) :=
    (low _ hlo).comp₂ (low _ (D.mark_lower q.i)) (fun a c => a*c)
  have rg : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => g x) :=
    (rf.comp₂ (low _ hu) (fun a c => a*c)).comp₂ (low _ hv) (fun a c => a*c)
  have half : D.E 0 f / 4 ≤ D.E 0 g := by
    have hu' : D.Below D.n u := fun t ht => hu t (by omega)
    have hv' : D.Below D.n v := fun t ht => hv t (by omega)
    have h1 := D.E_halving_two reg.complete (D.mark_below q.k) (D.mark_below q.i) hu'
    have h2 := D.E_halving_three reg.complete (D.mark_below q.k) (D.mark_below q.i) hu' hv'
    unfold g f
    linarith only [h1,h2]
  have hm (w : Mask A → ℝ)
      (hw : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => w x)) :
      D.mean (fun x s => w x * H x s) = D.E 0 w * D.mean H := by
    have e := D.mean_mul_readable hw hr ![q.k,j,q.i] (inj_kji3 q) hj (donorHigh q b C stateC)
    rw [D.mean_ignore w] at e
    exact e
  let stageSign := if stateC then !C else false
  let key : ℕ := if stateC then 55 else 33
  have e : (fun x s => D.stage j b C stageSign x s * (Profile.single q).event key x s) =
      fun x s => f x * H x s :=
    funext fun x => funext fun s => stage_donor_split hh q b C stateC x s
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C stageSign key
    (by unfold key; cases stateC <;> decide)
  unfold stageMean at freq
  rw [e, hm f rf] at freq
  have eq : (fun x s => D.stage j b C stageSign x s * ((Profile.single q).event key x s *
        ind (x u = 0 ∧ x v = 0))) = fun x s => g x * H x s := by
    funext x s
    rw [← mul_assoc, congrFun (congrFun e x) s]
    change f x * H x s * ind (x u = 0 ∧ x v = 0) = f x * ind (x u = 0) * ind (x v = 0) * H x s
    rw [← ind_mul_ind]
    ring
  change (1:ℝ)/128 ≤ D.stageMean j b C stageSign
    (fun x s => (Profile.single q).event key x s * ind (x u = 0 ∧ x v = 0))
  unfold stageMean
  rw [eq, hm g rg]
  linarith only [mul_le_mul_of_nonneg_right half hH, freq]

/-- Full payment on any low homogeneous pair gives both bounds at a type-one owner. -/
theorem donor_pair_bounds (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (hlo : D.Below (D.ht q.i) (D.mark q.k)) {u v : A}
    (hu : D.Below (D.ht q.i) u) (hv : D.Below (D.ht q.i) v)
    (pays : ∀ x s, D.symbol x s q.i q.b = 5 ∧ D.symbol x s q.k q.c = 5 ∨
        D.symbol x s q.i q.b = 3 ∧ D.symbol x s q.k q.c = 3 →
      x u = 0 → x v = 0 → 1 ≤ w.src j q.k q.c x s + w.src j q.i q.b x s)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have point : ∀ (k : ℕ) (hk : k = 55 ∨ k = 33) x s,
      (Profile.single q).event k x s * ind (x u = 0 ∧ x v = 0) ≤
      panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro k hk x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = k
    · have ev : (Profile.single q).event k x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      by_cases hit : x u = 0 ∧ x v = 0
      · have e : ind (x u = 0 ∧ x v = 0) = 1 := by simp [ind,hit]
        rw [e]
        refine le_min le_rfl (pays x s ?_ hit.1 hit.2)
        rcases hk with rfl | rfl
        · exact Or.inl ((key55_iff q x s).mp he)
        · exact Or.inr ((key33_iff q x s).mp he)
      · have e : ind (x u = 0 ∧ x v = 0) = 0 := by simp [ind,hit]
        rw [e]
        exact le_min zero_le_one (add_nonneg (w.src_range j q.k q.c x s).1
          (w.src_range j q.i q.b x s).1)
    · have ev : (Profile.single q).event k x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  constructor
  · refine le_trans ?_ (D.stage_mono j b C (!C) (point 55 (Or.inl rfl)))
    refine le_trans ?_ (donor_pair_mass reg hh q hpc hlo hu hv b C true)
    unfold Totals.takeC
    linarith
  · refine le_trans ?_ (D.stage_mono j b C false (point 33 (Or.inr rfl)))
    refine le_trans ?_ (donor_pair_mass reg hh q hpc hlo hu hv b C false)
    unfold Totals.takeB
    linarith

/-- A zero-type donor with a marked top suffices, including the equal-top case. -/
theorem meanBounds_marked_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {m : ℕ} (tm : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    {M : J}
    (hz : (D.Top (D.ht M) (D.mark q.k) ∧ number (Z q.k).code = 0) ∨
          (D.Top (D.ht M) (D.mark q.i) ∧ number (Z q.i).code = 0))
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hlo := below_of_top_lt tm hml
  have high (p : J) (hp : D.Top (D.ht M) (D.mark p))
      (low : D.Below (D.ht q.i) (D.mark p)) :
      D.Below (D.ht q.i) (D.mark p + D.value M true) ∧ D.Below (D.ht q.i) (D.mark M) := by
    have hM := D.lower_top hp low
    exact ⟨D.below_add low (below_of_top_lt (D.top M true) hM),
      fun t ht => D.mark_lower M t (by omega)⟩
  have states (x : Mask A) (s : J → Bool)
      (st : D.symbol x s q.i q.b = 5 ∧ D.symbol x s q.k q.c = 5 ∨
        D.symbol x s q.i q.b = 3 ∧ D.symbol x s q.k q.c = 3) :
      (x (D.mark q.i) = 0 ∧ s q.i ≠ q.b) ∧ (x (D.mark q.k) = 0 ∧ s q.k ≠ q.c) := by
    rcases st with ⟨ha,hp⟩ | ⟨ha,hp⟩
    · obtain ⟨a,_,d⟩ := symbol_five.mp ha
      obtain ⟨a',_,d'⟩ := symbol_five.mp hp
      exact ⟨⟨a,d⟩,a',d'⟩
    · obtain ⟨a,_,d⟩ := symbol_three.mp ha
      obtain ⟨a',_,d'⟩ := symbol_three.mp hp
      exact ⟨⟨a,d⟩,a',d'⟩
  rcases hz with ⟨top,h0⟩ | ⟨top,h0⟩
  · obtain ⟨hu,hv⟩ := high q.k top hlo
    refine donor_pair_bounds reg hh Z w q hpc hlo hu hv ?_ hα hβ b C
    intro x s st f1 f2
    obtain ⟨_,a,b'⟩ := states x s st
    have h1 := src_upper_one reg hh Z w hw hfr q true top h0 a b' f1 f2
    exact h1.trans (le_add_of_nonneg_right (w.src_range j q.i q.b x s).1)
  · obtain ⟨hu,hv⟩ := high q.i top (D.mark_lower q.i)
    refine donor_pair_bounds reg hh Z w q hpc hlo hu hv ?_ hα hβ b C
    intro x s st f1 f2
    obtain ⟨⟨a,b'⟩,_⟩ := states x s st
    have h1 := src_lower_one reg hh Z w hw hfr q true top h0 a b' f1 f2
    exact h1.trans (le_add_of_nonneg_left (w.src_range j q.k q.c x s).1)

end Reservations.Selection.System
end

/-!
# Unrestricted donors with unequal mark tops

In the paragraph “No representation of r” of Section 13, Draft.tex lines
7629–7630, the unrestricted panel is the one with the *lower mark top*.
Its donor can be either the earlier or the later slot. Here we prove
the previously missing direction for represented donors at the later slot.

Notation follows MeanMid. The two slots have indices l < i < j, with
mark tops T < l and m < i. If m < T then all the panel rows for the
upper slot, other than its own pivot i, have top at most m. The other
conditioning rows have distinct pivots T, l and j. Thus the upper table
keeps its unrestricted law. This works for all lower layouts and requires
no joint panel enumeration.

The probability calculations adapt MeanLower, MeanLowerB and MeanMid
from the supplied formalization, with the separated donor reversed.
The source bounds are conditional on the existing OwnerPlan.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem fresh_upper_panel {R₀ : Type} [Fintype R₀] {r₀ : R₀ → A} (h : D.Fresh r₀) {a h₀ a₁ a₂ : A}
    {m l k₁ k₂ : ℕ} (ta : D.Top l a) (t₀ : D.Top m h₀) (t₁ : D.Top k₁ a₁) (t₂ : D.Top k₂ a₂)
    (hm1 : m < k₁) (h1l : k₁ < l) (hl2 : l < k₂) (h12 : k₁ < k₂) (n₂ : k₂ < D.n)
    (low : ∀ i, D.Below m (r₀ i)) :
    D.Fresh (Sum.elim (adjoin a r₀) ![h₀, a₁, a₂]) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim (adjoin a r₀) ![h₀, a₁, a₂] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_three] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, adjoin, Option.elim, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu
    have ha2 : D.test k₂ a = 0 := ta.1 k₂ (by omega)
    have h1a : D.test l a₁ = 0 := t₁.1 l (by omega)
    have hr2 : ∀ i, D.test k₂ (r₀ i) = 0 := fun i => low i k₂ (by omega)
    have hr1 : ∀ i, D.test k₁ (r₀ i) = 0 := fun i => low i k₁ (by omega)
    have hrl : ∀ i, D.test l (r₀ i) = 0 := fun i => low i l (by omega)
    have hrm : ∀ i, D.test m (r₀ i) = 0 := fun i => low i m le_rfl
    have h02 : D.test k₂ h₀ = 0 := t₀.1 k₂ (by omega)
    have h01 : D.test k₁ h₀ = 0 := t₀.1 k₁ (by omega)
    have h0l : D.test l h₀ = 0 := t₀.1 l (by omega)
    have h12' : D.test k₂ a₁ = 0 := t₁.1 k₂ (by omega)
    have e2 : u (Sum.inr 2) = 0 := by
      have e := congrArg (D.test k₂) hu
      simpa [map_add, map_sum, map_smul, ha2, hr2, h02, h12', t₂.2] using e
    have ea : u (Sum.inl none) = 0 := by
      have e := congrArg (D.test l) hu
      simpa [map_add, map_sum, map_smul, hrl, h0l, h1a, ta.2, e2] using e
    have e1 : u (Sum.inr 1) = 0 := by
      have e := congrArg (D.test k₁) hu
      simpa [map_add, map_sum, map_smul, hr1, h01, t₁.2, ea, e2] using e
    have e0 : u (Sum.inr 0) = 0 := by
      have e := congrArg (D.test m) hu
      simpa [map_add, map_sum, map_smul, hrm, t₀.2, ea, e1, e2] using e
    rw [ea, e0, e1, e2] at hu
    simp only [zero_smul, zero_add, add_zero] at hu
    have hl : (fun i => u (Sum.inl (some i))) = 0 := h.inj (hu.trans (map_zero _).symm)
    funext i
    rcases i with (_ | i) | i
    · exact ea
    · exact congrFun hl i
    · fin_cases i
      · exact e0
      · exact e1
      · exact e2
  · rintro ((_ | i) | i)
    · exact below_of_top_lt ta (by omega)
    · exact h.bounded i
    · fin_cases i
      · exact below_of_top_lt t₀ (by omega)
      · exact below_of_top_lt t₁ (by omega)
      · exact below_of_top_lt t₂ (by omega)

variable [Fintype J]

def outerAt {j : J} (q : D.SinglePair j) (b C : Bool) : Draw J A := fun x s =>
  ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = !C ∧ D.symbol x s q.i q.b = 5)

def outerFn {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 3 → F) (t : Fin 2 → Bool) : ℝ :=
  ind (decide (w 2 = 0) = C ∧ decide (t 1 = b) = !C ∧ digit (w 1) (w 0) (decide (t 0 = q.b)) = 5)

theorem outerAt_observe {j : J} (q : D.SinglePair j) (b C : Bool) (x : Mask A) (s : J → Bool) :
    outerAt q b C x s =
      outerFn q b C (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]) := rfl

theorem stage_e55_top {j : J} (q : D.SinglePair j) (p : D.Profile q.k) (b C : Bool)
    (T : Draw J A) (x : Mask A) (s : J → Bool) :
    D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s) =
      outerAt q b C x s *
        (if p.addr x s = ((0:F), (0:F), p.zero != q.c) then T x s else 0) := by
  have hmark : x (D.mark j) = x (D.value q.i q.b) + x (D.value q.k q.c) := by
    rw [q.pair, map_add]
  unfold stage Profile.event outerAt
  simp only [key55_iff, addr_low_gen]
  by_cases h1 : D.symbol x s q.k q.c = 5 <;> by_cases h2 : D.symbol x s q.i q.b = 5
  · have a1 := (symbol_five.mp h1).2.1
    have a2 := (symbol_five.mp h2).2.1
    have hm : x (D.mark j) = 0 := by rw [hmark, a1, a2, add_zero]
    simp [ind, h1, h2, hm]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]

def outerAtB {j : J} (q : D.SinglePair j) (b C : Bool) : Draw J A := fun x s =>
  ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = false ∧ D.symbol x s q.i q.b = 3)

def outerFnB {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 3 → F) (t : Fin 2 → Bool) : ℝ :=
  ind (decide (w 2 = 0) = C ∧ decide (t 1 = b) = false ∧ digit (w 1) (w 0) (decide (t 0 = q.b)) = 3)

theorem outerAtB_observe {j : J} (q : D.SinglePair j) (b C : Bool) (x : Mask A) (s : J → Bool) :
    outerAtB q b C x s =
      outerFnB q b C (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]) := rfl

theorem stage_e33_top {j : J} (q : D.SinglePair j) (p : D.Profile q.k) (b C : Bool)
    (T : Draw J A) (x : Mask A) (s : J → Bool) :
    D.stage j b C false x s * ((Profile.single q).event 33 x s * T x s) =
      outerAtB q b C x s *
        (if p.addr x s = ((1:F), (0:F), p.zero != q.c) then T x s else 0) := by
  have hmark : x (D.mark j) = x (D.value q.i q.b) + x (D.value q.k q.c) := by
    rw [q.pair, map_add]
  unfold stage Profile.event outerAtB
  simp only [key33_iff, addr_lowB]
  by_cases h1 : D.symbol x s q.k q.c = 3 <;> by_cases h2 : D.symbol x s q.i q.b = 3
  · have a1 := (symbol_three.mp h1).2.1
    have a2 := (symbol_three.mp h2).2.1
    have hm : x (D.mark j) = 0 := by
      rw [hmark, a1, a2]
      decide
    simp [ind, h1, h2, hm]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]

theorem meanC_upper_table (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.k))
    (hcode : number (Z q.k).code ≠ 0) (b C : Bool)
    (inj : Function.Injective (Sum.elim G.coins ![q.i, j]))
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b])) :
    lowC (Z q.k).code / 32 ≤
      D.stageMean j b C (!C)
        (fun x s => (Profile.single q).event 55 x s *
          tableSource (Z q.k).code ((Z q.k).read x s)) := by
  set σ : Data := ((0:F), (0:F), (Z q.k).zero != q.c)
  let T : Draw J A := fun x s => tableSource (Z q.k).code ((Z q.k).read x s)
  let upperG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then tableSource (Z q.k).code (G.rd v t) else 0
  let indG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then 1 else 0
  have upperObs : ∀ x s, (if (Z q.k).addr x s = σ then T x s else 0) =
      upperG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [T, upperG, Profile.addr, G.read_eq]
  have indObs : ∀ x s, (if (Z q.k).addr x s = σ then (1:ℝ) else 0) =
      indG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [indG, Profile.addr, G.read_eq]
  have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * T x s) =
      8 * (D.mean (fun x s => upperG (observe G.rows x) (s ∘ G.coins)) *
        D.mean (fun x s => outerFn q b C
          (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s)) =
        (fun x s => upperG (observe G.rows x) (s ∘ G.coins) *
          outerFn q b C (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]))
        from funext fun x => funext fun s => by
          rw [stage_e55_top q (Z q.k) b C T x s, outerAt_observe, mul_comm, upperObs]]
    rw [D.mean_mul_sum reg.complete fresh inj]
  have hown : D.mean (fun x s => outerFn q b C
      (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
    unfold stageMean at freq
    rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins) *
          outerFn q b C (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]))
        from funext fun x => funext fun s => by
          have h := stage_e55_top q (Z q.k) b C (fun _ _ => 1) x s
          simp only [mul_one] at h
          rw [h, outerAt_observe, mul_comm, indObs]] at freq
    rw [D.mean_mul_sum reg.complete fresh inj] at freq
    have hind := (Z q.k).mean_addr reg hh σ
    rw [show (fun x s => if (Z q.k).addr x s = σ then (1:ℝ) else 0) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => indObs x s] at hind
    rw [hind] at freq
    linarith
  have hlow' : lowC (Z q.k).code / 8 ≤
      D.mean (fun x s => upperG (observe G.rows x) (s ∘ G.coins)) := by
    have u := (Z q.k).unrestricted_C reg hh hcode ((Z q.k).zero != q.c)
    rw [show (fun x s => if (Z q.k).addr x s = ((0:F), (0:F), (Z q.k).zero != q.c) then
          tableSource (Z q.k).code ((Z q.k).read x s) else 0) =
        (fun x s => upperG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => upperObs x s] at u
    linarith
  rw [hmean, hown]
  linarith

theorem meanC_upper_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.k))
    (hcode : number (Z q.k).code ≠ 0) (b C : Bool)
    (inj : Function.Injective (Sum.elim G.coins ![q.i, j]))
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b]))
    (hfl : ∀ x s, x (D.mark q.k) = 0 → s q.k ≠ q.c →
      ¬ (number (Z q.k).code = 100 ∧ ((Z q.k).item x s).key = 33) → 0 ≤ w.floor q.k q.c x s) :
    lowC (Z q.k).code / 32 ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.k := fun e => by have := congrArg D.ht e; omega
  let T : Draw J A := fun x s => tableSource (Z q.k).code ((Z q.k).read x s)
  have point : ∀ x s, (Profile.single q).event 55 x s * T x s ≤
      panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 55
    · have ev : (Profile.single q).event 55 x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      obtain ⟨_, h1⟩ := (key55_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_five.mp h1
      have hco : flip j s ∘ G.coins = s ∘ G.coins := by
        funext u
        have hu : G.coins u ≠ j := fun e => by
          have := G.coin_le u
          rw [e] at this
          omega
        simp [flip, hu]
      have blind : (Z q.k).read x (flip j s) = (Z q.k).read x s := by
        rw [G.read_eq, G.read_eq, hco]
      have hn' : flip j s q.k ≠ q.c := by
        simp only [flip, ite_eq_right hji.symm]
        exact hn
      have hsrc := src_ge_table_all Z w hji act hn blind (hfl x s act hn)
        (hfl x (flip j s) act hn')
      have r0 := (w.src_range j q.i q.b x s).1
      have r1 := (w.src_range j q.k q.c x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 55 x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  refine le_trans ?_ (D.stage_mono j b C (!C) point)
  exact meanC_upper_table reg hh Z q hpc G hcode b C inj fresh

theorem meanB_upper_table (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.k))
    (hcode : number (Z q.k).code ≠ 0) (b C : Bool)
    (inj : Function.Injective (Sum.elim G.coins ![q.i, j]))
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b])) :
    (7/32 : ℝ) / 32 ≤
      D.stageMean j b C false
        (fun x s => (Profile.single q).event 33 x s *
          tableSource (Z q.k).code ((Z q.k).read x s)) := by
  set σ : Data := ((1:F), (0:F), (Z q.k).zero != q.c)
  let T : Draw J A := fun x s => tableSource (Z q.k).code ((Z q.k).read x s)
  let upperG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then tableSource (Z q.k).code (G.rd v t) else 0
  let indG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then 1 else 0
  have upperObs : ∀ x s, (if (Z q.k).addr x s = σ then T x s else 0) =
      upperG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [T, upperG, Profile.addr, G.read_eq]
  have indObs : ∀ x s, (if (Z q.k).addr x s = σ then (1:ℝ) else 0) =
      indG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [indG, Profile.addr, G.read_eq]
  have hmean : D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * T x s) =
      8 * (D.mean (fun x s => upperG (observe G.rows x) (s ∘ G.coins)) *
        D.mean (fun x s => outerFnB q b C
          (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s * T x s)) =
        (fun x s => upperG (observe G.rows x) (s ∘ G.coins) *
          outerFnB q b C (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]))
        from funext fun x => funext fun s => by
          rw [stage_e33_top q (Z q.k) b C T x s, outerAtB_observe, mul_comm, upperObs]]
    rw [D.mean_mul_sum reg.complete fresh inj]
  have hown : D.mean (fun x s => outerFnB q b C
      (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
    unfold stageMean at freq
    rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins) *
          outerFnB q b C (observe ![D.mark q.i, D.value q.i q.b, D.value j b] x) (s ∘ ![q.i, j]))
        from funext fun x => funext fun s => by
          have h := stage_e33_top q (Z q.k) b C (fun _ _ => 1) x s
          simp only [mul_one] at h
          rw [h, outerAtB_observe, mul_comm, indObs]] at freq
    rw [D.mean_mul_sum reg.complete fresh inj] at freq
    have hind := (Z q.k).mean_addr reg hh σ
    rw [show (fun x s => if (Z q.k).addr x s = σ then (1:ℝ) else 0) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => indObs x s] at hind
    rw [hind] at freq
    linarith
  have hlow' : (7/32 : ℝ) / 8 ≤
      D.mean (fun x s => upperG (observe G.rows x) (s ∘ G.coins)) := by
    have u := (Z q.k).unrestricted_B reg hh hcode ((Z q.k).zero != q.c)
    rw [show (fun x s => if (Z q.k).addr x s = ((1:F), (0:F), (Z q.k).zero != q.c) then
          tableSource (Z q.k).code ((Z q.k).read x s) else 0) =
        (fun x s => upperG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => upperObs x s] at u
    linarith
  rw [hmean, hown]
  linarith

theorem meanB_upper_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.k))
    (hcode : number (Z q.k).code ≠ 0) (b C : Bool)
    (inj : Function.Injective (Sum.elim G.coins ![q.i, j]))
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b]))
    (hfl : ∀ x s, x (D.mark q.k) = 0 → s q.k ≠ q.c →
      ¬ (number (Z q.k).code = 100 ∧ ((Z q.k).item x s).key = 33) → 0 ≤ w.floor q.k q.c x s) :
    (7/32 : ℝ) / 32 ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.k := fun e => by have := congrArg D.ht e; omega
  let T : Draw J A := fun x s => tableSource (Z q.k).code ((Z q.k).read x s)
  have point : ∀ x s, (Profile.single q).event 33 x s * T x s ≤
      panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 33
    · have ev : (Profile.single q).event 33 x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      obtain ⟨_, h1⟩ := (key33_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_three.mp h1
      have hco : flip j s ∘ G.coins = s ∘ G.coins := by
        funext u
        have hu : G.coins u ≠ j := fun e => by
          have := G.coin_le u
          rw [e] at this
          omega
        simp [flip, hu]
      have blind : (Z q.k).read x (flip j s) = (Z q.k).read x s := by
        rw [G.read_eq, G.read_eq, hco]
      have hn' : flip j s q.k ≠ q.c := by
        simp only [flip, ite_eq_right hji.symm]
        exact hn
      have hsrc := src_ge_table_all Z w hji act hn blind (hfl x s act hn)
        (hfl x (flip j s) act hn')
      have r0 := (w.src_range j q.i q.b x s).1
      have r1 := (w.src_range j q.k q.c x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 33 x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  refine le_trans ?_ (D.stage_mono j b C false point)
  exact meanB_upper_table reg hh Z q hpc G hcode b C inj fresh

/-- The marked index at the higher slot of a representation is the top of its mark. -/
theorem profile_top_nz {i : J} (p : D.Profile i) (hc : number p.code ≠ 0) :
    D.Top (lowerTop p) (D.mark i) := by
  cases p with
  | empty _ => exact absurd rfl hc
  | single r =>
    exact D.repr_top r.c r.b r.earlier (r.pair.trans (add_comm _ _))
  | double r =>
    exact D.repr_top r.d r.b r.lt r.left

/-- The upper panel is free if the lower donor has the higher mark top. -/
theorem upper_panel_free (hh : D.Distinct) {Z : D.Family} {j : J} (q : D.SinglePair j)
    {T : ℕ} (ta : D.Top T (D.mark q.i))
    (hcode : number (Z q.k).code ≠ 0) (hlow : lowerTop (Z q.k) < T) (b : Bool) :
    ∃ G : FreeRead (Z q.k),
      Function.Injective (Sum.elim G.coins ![q.i, j]) ∧
      D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have eT : T < D.ht q.i := D.lower_top ta (D.mark_lower q.i)
  cases hZ : Z q.k with
  | empty no =>
    rw [hZ] at hcode
    exact absurd rfl hcode
  | single p =>
    rw [hZ] at hlow
    change D.ht p.k < T at hlow
    have e1 : D.ht p.i < D.ht p.k := p.earlier
    have ne : p.i ≠ p.k := fun e => by rw [e] at e1; exact lt_irrefl _ e1
    refine ⟨freeSingle hh p, ?_, ?_⟩
    · intro a c hac
      rcases a with a | a <;> rcases c with c | c
      · exact congrArg Sum.inl ((freeSingle hh p).coin_inj hac)
      · change ![q.k, p.i, p.k] a = ![q.i, j] c at hac
        have eq := congrArg D.ht hac
        fin_cases a <;> fin_cases c <;> simp at eq <;> omega
      · change ![q.i, j] a = ![q.k, p.i, p.k] c at hac
        have eq := congrArg D.ht hac
        fin_cases a <;> fin_cases c <;> simp at eq <;> omega
      · have eq := congrArg D.ht hac
        fin_cases a <;> fin_cases c <;> simp at eq ⊢ <;> omega
    · exact D.fresh_upper_panel (D.pair_fresh hh ne p.b p.c) (D.top q.k p.zero)
        ta (D.top q.i q.b) (D.top j b) eT e3 e4 (by omega) (D.bound j)
        (D.pair_lower p.b p.c (by omega) hlow)
  | double P =>
    rw [hZ] at hlow
    change D.ht P.i < T at hlow
    have k1 : D.ht P.k < D.ht P.i := P.lt
    have k2 : D.ht P.l < D.ht P.i := P.lt'
    have low : ∀ t, D.Below T (D.singleRows P.i P.k P.l P.d P.b P.c t) := by
      intro t
      rcases t with _ | t
      · exact below_of_top_lt (D.top P.i P.d) hlow
      · exact D.pair_lower P.b P.c (by omega) (by omega) t
    refine ⟨freeDouble hh P, ?_, ?_⟩
    · intro a c hac
      rcases a with a | a <;> rcases c with c | c
      · exact congrArg Sum.inl ((freeDouble hh P).coin_inj hac)
      · change ![q.k, P.i, P.k, P.l] a = ![q.i, j] c at hac
        have eq := congrArg D.ht hac
        fin_cases a <;> fin_cases c <;> simp at eq <;> omega
      · change ![q.i, j] a = ![q.k, P.i, P.k, P.l] c at hac
        have eq := congrArg D.ht hac
        fin_cases a <;> fin_cases c <;> simp at eq <;> omega
      · have eq := congrArg D.ht hac
        fin_cases a <;> fin_cases c <;> simp at eq ⊢ <;> omega
    · exact D.fresh_upper_panel (D.single_fresh hh P.ne P.lt P.lt' P.d P.b P.c)
        (D.top q.k P.zero) ta (D.top q.i q.b) (D.top j b) eT e3 e4 (by omega) (D.bound j) low

/-- The upper table has the required conditional mean without any OwnerPlan or
source hypotheses. Each right-hand side includes the event of probability 1/32
relative to the indicated stage. -/
theorem upper_table_joint (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m T : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top T (D.mark q.i)) (hlt : m < T) (hnz : number (Z q.k).code ≠ 0)
    (b C : Bool) :
    lowC (Z q.k).code / 32 ≤
      D.stageMean j b C (!C)
        (fun x s => (Profile.single q).event 55 x s *
          tableSource (Z q.k).code ((Z q.k).read x s)) ∧
    (7/32 : ℝ) / 32 ≤
      D.stageMean j b C false
        (fun x s => (Profile.single q).event 33 x s *
          tableSource (Z q.k).code ((Z q.k).read x s)) := by
  have hl : lowerTop (Z q.k) < T := by
    rw [D.unique_top (profile_top_nz (Z q.k) hnz) tm]
    exact hlt
  obtain ⟨G, inj, fr⟩ := upper_panel_free (Z := Z) hh q ta hnz hl b
  exact ⟨meanC_upper_table reg hh Z q hpc G hnz b C inj fr,
    meanB_upper_table reg hh Z q hpc G hnz b C inj fr⟩

/-- Both donor bounds when the later donor is represented and has the lower mark top. -/
theorem meanBounds_upper_represented (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m T : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top T (D.mark q.i)) (hlt : m < T) (hnz : number (Z q.k).code ≠ 0)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hl : lowerTop (Z q.k) < T := by
    rw [D.unique_top (profile_top_nz (Z q.k) hnz) tm]
    exact hlt
  obtain ⟨G, inj, fr⟩ := upper_panel_free (Z := Z) hh q ta hnz hl b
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

/-- Category 4 with unequal mark tops. The earlier donor has index l and mark top T,
the later donor has mark top m. The category has α = 64 and β = 0. The proof
allows any α ≤ 64 and β ≤ 56 and uses the plan's type-zero properties only
on branches requiring them. -/
theorem meanBounds_unequal_tops (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m T : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top T (D.mark q.i)) (hne : m ≠ T) (hml : m < D.ht q.i)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  rcases lt_or_gt_of_ne hne with hT | hT
  · by_cases h0 : number (Z q.k).code = 0
    · exact meanBounds_upper_zero reg hh Z w hw hfr hun q hpc tm h0 hml ta hT hα
        (by linarith) b C
    · exact meanBounds_upper_represented reg hh Z w q hpc tm ta hT h0 hα hβ b C
  · by_cases h0 : number (Z q.i).code = 0
    · by_cases hm : ∃ M : J, D.ht M = T
      · obtain ⟨M, hM⟩ := hm
        subst hM
        exact meanBounds_marked_zero reg hh Z w hw hfr q hpc tm hml
          (Or.inr ⟨ta,h0⟩) hα (by linarith) b C
      · push Not at hm
        exact meanBounds_lower_unmarked reg hh Z w hw hun q hpc ta hm h0 tm hT hml
          (by linarith) (by linarith) b C
    · have hl : lowerTop (Z q.i) < m := by
        rw [D.unique_top (profile_top_nz (Z q.i) h0) ta]
        exact hT
      exact meanBounds_free_or_mid reg hh Z w hw q hpc tm (Or.inr ⟨hml,h0,hl⟩) hα hβ b C

end Reservations.Selection.System
end

/-!
# Category 4 with a shared unmarked top

We use the two local facts about the unmarked singleton assignments in
the manuscript's type-zero bound. Each need costs at most 7/16. If the
lower need costs anything, it contains at least one assigned singleton.
These facts are explicit hypotheses on the chosen plan.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- Properties of the singleton union at an unmarked top. -/
def SingletonBudget {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    ∀ b, D.stageMean k b true false (w.zeroNeed k) ≤ 7/16 ∧
      (D.stageMean k b true false (w.zeroNeed k) = 0 ∨
       ∃ i d, D.ht i < D.ht k ∧ ∀ (x : Mask A) (s : J → Bool),
       x (D.mark k) = 0 → x (D.mark i) = 0 → x (D.value i d) = 0 → s i = d →
       w.zeroNeed k x s = 1)

theorem singleton_source (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) {j k : J} (b : Bool)
    (hk : D.ht k < D.ht j) (h0 : number (Z k).code = 0)
    (budget : D.stageMean k b true false (w.zeroNeed k) ≤ 7/16)
    {x : Mask A} {s : J → Bool} (he : D.symbol x s k b = 5) :
    1/9 ≤ w.src j k b x s ∧
    (D.stageMean k b true false (w.zeroNeed k) = 0 → 1/2 ≤ w.src j k b x s) ∧
    (w.zeroNeed k x s = 1 → 1 ≤ w.src j k b x s) := by
  obtain ⟨a,c,n⟩ := symbol_five.mp he
  have fe := src_ge_fee_zero reg hh Z w hw b true hk h0 a (by simp [c]) n
  unfold extendFee at fe
  rw [stage_one reg hh (Z k) b true] at fe
  dsimp only at fe
  have hμ : (1:ℝ)/9 ≤ (1/2 - D.stageMean k b true false (w.zeroNeed k)) /
      (1 - D.stageMean k b true false (w.zeroNeed k)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hr := w.zeroRange k x s
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hr.2)]) fe
  · intro h
    rw [h] at fe
    linarith
  · intro h
    rw [h] at fe
    linarith

theorem zero_unmarked {Z : D.Family} {k : J} {m : ℕ} (ht : D.Top m (D.mark k))
    (hm : ∀ M : J, D.ht M ≠ m) : number (Z k).code = 0 := by
  cases Z k with
  | empty _ => rfl
  | single p => exact (hm p.k (D.unique_top
      (D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _))) ht)).elim
  | double p => exact (hm p.i (D.unique_top (D.repr_top p.d p.b p.lt p.left) ht)).elim


theorem meanBounds_common_unmarked (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hb : SingletonBudget w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top m (D.mark q.i)) (hm : ∀ M : J, D.ht M ≠ m)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 := q.earlier
  have e4 := q.below
  have hml := D.lower_top ta (D.mark_lower q.i)
  have l0 := zero_unmarked (Z := Z) ta hm
  have u0 := zero_unmarked (Z := Z) tm hm
  obtain ⟨lb,he⟩ := hb q.i m l0 ta hm q.b
  obtain ⟨ub,_⟩ := hb q.k m u0 tm hm q.c
  have lower := @singleton_source I J A _ _ D _ reg hh Z w hw j q.i q.b
    (e3.trans e4) l0 lb
  have upper := @singleton_source I J A _ _ D _ reg hh Z w hw j q.k q.c e4 u0 ub
  constructor
  · let E := (Profile.single q).event 55
    let X := panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)
    have freq : D.stageMean j b C (!C) E = 1/32 :=
      (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
    change (w.numbers j).takeC ≤ D.stageMean j b C (!C) X
    unfold Totals.takeC
    rcases he with he | ⟨t,d,hlt,he⟩
    · have point : ∀ x s, (1:ℝ)/2 * E x s ≤ X x s := by
        intro x s
        by_cases hk : ((Profile.single q).item x s).key = 55
        · have ev : E x s = 1 := by simp [E,Profile.event,ind,hk]
          obtain ⟨h1,h2⟩ := (key55_iff q x s).mp hk
          change (1:ℝ)/2 * E x s ≤ E x s * min 1 (w.src j q.k q.c x s + w.src j q.i q.b x s)
          rw [ev,mul_one,one_mul]
          exact le_min (by norm_num) (by linarith [(lower h1).2.1 he,(upper h2).1])
        · simp [X,E,panelExcess,Profile.event,ind,hk]
      have hh' := D.stage_mono j b C (!C) point
      rw [D.stage_mul,freq] at hh'
      linarith
    · have htj : t ≠ j := fun e => by have := congrArg D.ht e; omega
      have hti : q.i ≠ t := fun e => by have := congrArg D.ht e; omega
      have htk : q.k ≠ t := fun e => by have := congrArg D.ht e; omega
      let T : Draw J A := fun x s => E x s * ind (x (D.mark t) = 0 ∧ x (D.value t d) = 0)
      have mass : 1/128 ≤ D.stageMean j b C (!C) T :=
        donor_pair_mass reg hh q hpc (below_of_top_lt tm hml)
          (fun k hk => D.mark_lower t k (by omega)) (below_of_top_lt (D.top t d) hlt) b C true
      have event (x : Mask A) (s : J → Bool) :
          ((Profile.single q).item x (flip t s)).key = 55 ↔
          ((Profile.single q).item x s).key = 55 := by
        rw [key55_iff,key55_iff]
        simp [symbol,flip,hti,htk]
      have point : ∀ x s, (4:ℝ)/9 * E x s + 7/9 * T x s ≤ X x s + X x (flip t s) := by
        intro x s
        by_cases hk : ((Profile.single q).item x s).key = 55
        · have hk' := (event x s).mpr hk
          have base (s' : J → Bool) (hs : ((Profile.single q).item x s').key = 55) :
              2/9 ≤ X x s' ∧ (x (D.mark t) = 0 → x (D.value t d) = 0 → s' t = d → 1 ≤ X x s') := by
            obtain ⟨h1,h2⟩ := (key55_iff q x s').mp hs
            have ev : (Profile.single q).event 55 x s' = 1 := by simp [Profile.event,ind,hs]
            unfold X panelExcess clipSum
            rw [ev,one_mul]
            constructor
            · exact le_min (by norm_num) (by linarith [(lower h1).1, (upper h2).1])
            intro h₁ h₂ h₃
            have hit := he x s' (symbol_five.mp h1).1 h₁ h₂ h₃
            exact le_min le_rfl (by linarith [(lower h1).2.2 hit, (upper h2).1])
          obtain ⟨bs,hs⟩ := base s hk
          obtain ⟨bf,hf⟩ := base (flip t s) hk'
          have ev : E x s = 1 := by simp [E,Profile.event,ind,hk]
          unfold T
          rw [ev]
          by_cases hit : x (D.mark t) = 0 ∧ x (D.value t d) = 0
          · rw [show ind (x (D.mark t) = 0 ∧ x (D.value t d) = 0) = 1 by simp [ind,hit]]
            by_cases hd : s t = d
            · linarith only [hs hit.1 hit.2 hd,bf]
            · have hf' : flip t s t = d := by
                simp only [flip,ite_true]
                cases h : s t <;> cases d <;> simp_all
              linarith only [hf hit.1 hit.2 hf',bs]
          · rw [show ind (x (D.mark t) = 0 ∧ x (D.value t d) = 0) = 0 by simp [ind,hit]]
            linarith only [bs,bf]
        · have hk' := mt (event x s).mp hk
          simp [T,E,X,panelExcess,Profile.event,ind,hk,hk']
      have hh' := D.stage_mono j b C (!C) point
      rw [D.stage_add,D.stage_mul,D.stage_mul,D.stage_add,stage_flip htj,freq] at hh'
      linarith only [hh',hα,mass]
  · apply meanB_of_beta_zero (w.numbers j) hβ j b C
    intro x s
    apply mul_nonneg (ind_nonneg _)
    exact le_min zero_le_one
      (add_nonneg (w.src_range j q.k q.c x s).1 (w.src_range j q.i q.b x s).1)

end Reservations.Selection.System
end
