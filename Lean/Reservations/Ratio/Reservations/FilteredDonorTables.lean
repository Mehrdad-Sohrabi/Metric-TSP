import Reservations.CommonDonorRows
import Reservations.GapNormal7
import Reservations.SpanRestricted

/-!
# Reducing the C estimate to the lower panel under one homogeneous condition

When both donor indices exceed both mark tops, the upper mark is the only
additional mask condition on the lower panel. This module transports a
conditional table inequality to the actual donor bound. No independence
between the two marks and the lower panel is required.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- The quarter bound after filtering raw table entries by one binary equation. -/
def quarterTest (xs : List DonorPanels.Sample) (k : ℕ) : Prop :=
  let ys := xs.filter fun e => DonorPanels.ker k e.1
  50000000000 * (ys.length : ℤ) ≤ 4 * DonorPanels.total ys (fun e => DonorPanels.clip e.2.2)

theorem donorHighRows2 {a b : A} {i j L : ℕ} (ta : D.Top i a) (tb : D.Top j b)
    (hij : i < j) (hn : j < D.n) (hL : L ≤ i) : D.HighRows L ![a,b] := by
  intro u hu
  have hc : combination ![a,b] u = u 0 • a + u 1 • b := by
    change (∑ i, u i • ![a,b] i) = _
    rw [Fin.sum_univ_two]
    rfl
  rw [hc]
  rcases binary (u 1) with h1 | h1
  · have h0 : u 0 = 1 := by
      rcases binary (u 0) with hu0 | hu0
      · exfalso
        apply hu
        funext k
        fin_cases k
        · exact hu0
        · exact h1
      · exact hu0
    rw [h0, h1, one_smul, zero_smul, add_zero]
    exact ⟨i,hL,by omega,ta⟩
  · rw [h1, one_smul]
    refine ⟨j,by omega,hn,top_add_of_below tb ?_⟩
    intro k hk
    rw [map_smul,ta.1 k (by omega),smul_zero]

variable [Fintype J]

/-- C state of the lower donor, negative at its indicated slot, with zero upper mark. -/
def lowTest {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (x : Mask A) (s : J → Bool) : Prop :=
  p.addr x s = ((0:F),(0:F),p.zero != q.b) ∧ x (D.mark q.k) = 0

theorem low_factor {j : J} (q : D.SinglePair j) (p : D.Profile q.i)
    (b C : Bool) (g : Draw J A) (x : Mask A) (s : J → Bool) :
    D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * g x s) =
      (if lowTest q p x s then g x s else 0) *
      ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k,j]) := by
  rw [stage_e55_gen q p, ite_ind, ite_ind]
  have h5 : D.symbol x s q.k q.c = 5 ↔
      x (D.mark q.k) = 0 ∧ x (D.value q.k q.c) = 0 ∧ s q.k ≠ q.c := symbol_five
  have key : ownerPart q b C x s * ind (p.addr x s = ((0:F),(0:F),p.zero != q.b)) =
      ind (lowTest q p x s) *
      ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k,j]) := by
    unfold ownerPart ownerC2 lowTest
    rw [ind_mul_ind,ind_mul_ind]
    apply ind_iff
    simp only [h5,observe,Function.comp,Matrix.cons_val_zero,Matrix.cons_val_one]
    constructor
    · rintro ⟨⟨a,b₁,c,d,e⟩,f⟩
      exact ⟨⟨f,c⟩,d,decide_eq_false e,a,b₁⟩
    · rintro ⟨⟨f,c⟩,d,e,a,b₁⟩
      exact ⟨⟨a,b₁,c,d,of_decide_eq_false e⟩,f⟩
  rw [← mul_assoc,key]
  ring

theorem low_stage_mean {j : J} (q : D.SinglePair j) (p : D.Profile q.i)
    (hlo : D.Below (D.ht q.i + 1) (D.mark q.k)) (b C : Bool)
    {g : Draw J A} (hg : D.Readable (D.ht q.i + 1) g) :
    D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * g x s) =
      8 * (D.mean (fun x s => if lowTest q p x s then g x s else 0) *
        D.mean (fun x s => ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x)
          (s ∘ ![q.k,j]))) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hi : D.HighRows (D.ht q.i+1) ![D.value q.k q.c,D.value j b] :=
    donorHighRows2 (D.top q.k q.c) (D.top j b) e4 (D.bound j) e3
  have hj : Function.Injective ![q.k,j] := by
    intro u v he
    have e := congrArg D.ht he
    fin_cases u <;> fin_cases v <;> simp at e ⊢ <;> omega
  have hn : ∀ u, D.ht q.i+1 ≤ D.ht (![q.k,j] u) := by
    intro u
    fin_cases u <;> simp <;> omega
  have low : D.Readable (D.ht q.i+1) (fun x s => if lowTest q p x s then g x s else 0) := by
    have r := (readable_addr p).comp₂ (Readable.mask hlo) (fun u v =>
      u = ((0:F),(0:F),p.zero != q.b) ∧ v = 0)
    exact Readable.of_eq (r.comp₂ hg (fun P a => if P then a else 0)) (fun _ _ => rfl)
  unfold stageMean
  rw [funext (fun x => funext (fun s => low_factor q p b C g x s))]
  rw [D.mean_mul_readable low hi ![q.k,j] hj hn (ownerC2 q b C)]

/-- The table test uses the actual joint mask distribution. -/
def LowQuarter {j : J} (q : D.SinglePair j) (p : D.Profile q.i) : Prop :=
  D.mean (fun x s => if lowTest q p x s then (1:ℝ) else 0) ≤
    4 * D.mean (fun x s => if lowTest q p x s then tableSource p.code (p.read x s) else 0)

theorem low_quarter_stage (reg : D.Regular) (hh : D.Distinct) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (p : D.Profile q.i)
    (hlo : D.Below (D.ht q.i + 1) (D.mark q.k)) (hQ : LowQuarter q p) (b C : Bool) :
    (1:ℝ)/128 ≤ D.stageMean j b C (!C)
      (fun x s => (Profile.single q).event 55 x s * tableSource p.code (p.read x s)) := by
  have hF := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
  have hm := low_stage_mean q p hlo b C (Readable.const (1:ℝ))
  simp only [mul_one] at hm
  rw [hm] at hF
  have hT : D.Readable (D.ht q.i+1) (fun x s => tableSource p.code (p.read x s)) :=
    (readable_read p).comp (tableSource p.code)
  rw [low_stage_mean q p hlo b C hT]
  have high : 0 ≤ D.mean (fun x s => ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x)
      (s ∘ ![q.k,j])) := by
    rw [← D.mean_const 0]
    exact D.mean_mono (fun x s => ind_nonneg _)
  unfold LowQuarter at hQ
  linarith only [hF, mul_le_mul_of_nonneg_right hQ high]

/-- Application to the category-4 target α = 64, β = 0. -/
theorem meanBounds_low_quarter (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) (hlo : D.Below (D.ht q.i + 1) (D.mark q.k))
    (hQ : LowQuarter q (Z q.i))
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.i := fun e => by have := congrArg D.ht e; omega
  constructor
  · have bound := low_quarter_stage reg hh q hpc (Z q.i) hlo hQ b C
    refine le_trans (le_trans ?_ bound) (D.stage_mono j b C (!C) ?_)
    · unfold Totals.takeC
      linarith
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 55
    · have ev : (Profile.single q).event 55 x s = 1 := by simp [Profile.event,ind,he]
      rw [ev,one_mul,one_mul]
      obtain ⟨h1,_⟩ := (key55_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_five.mp h1
      have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
        apply (readable_read (Z q.i)).2
        intro k hk
        have hkj : k ≠ j := fun e => by rw [e] at hk; omega
        simp [flip,hkj]
      have hn' : flip j s q.i ≠ q.b := by
        simp only [flip, ite_eq_right hji.symm]
        exact hn
      have hsrc := src_ge_table_all Z w hji act hn blind
        (fun h => w.floor_nonneg q.i q.b x s h)
        (fun h => w.floor_nonneg q.i q.b x (flip j s) h)
      have r0 := (w.src_range j q.k q.c x s).1
      have r1 := (w.src_range j q.i q.b x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 55 x s = 0 := by simp [Profile.event,ind,he]
      rw [ev,zero_mul,zero_mul]
  · apply meanB_of_beta_zero (w.numbers j) hβ j b C
    intro x s
    apply mul_nonneg (ind_nonneg _)
    exact le_min zero_le_one
      (add_nonneg (w.src_range j q.k q.c x s).1 (w.src_range j q.i q.b x s).1)

end Reservations.Selection.System
end

/-!
# A singly represented lower donor in category 4

An extra homogeneous bit either preserves the unrestricted law or gives one
of the eight tests on the single panel. This proves the quarter bound
except for layout 100 and the rare even-parity test (normal 7).
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

theorem threeCode_lt : ∀ a b c : F, threeCode a b c < 8 := by decide +kernel

theorem threeCode_ker : ∀ a b c z g h : F,
    DonorPanels.ker (threeCode a b c) (threeCode z g h) = true ↔
      a*z + b*g + c*h = 0 := by decide +kernel

theorem quarter_single_checked : ∀ (t : Bool) (k : Fin 8),
    (k.val ≠ 7 → System.quarterTest (sampleS .l100 2 t) k.val) ∧
    System.quarterTest (sampleS .l200 2 t) k.val := by
  unfold System.quarterTest
  decide +kernel

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem quarter_single {i : J} (P : D.SinglePair i) (t : Bool) (k : ℕ) (hk : k < 8)
    (safe : D.pairedChild i ∨ k ≠ 7) :
    System.quarterTest (sampleS (Profile.single P).code 2 t) k := by
  obtain ⟨h1,h2⟩ := quarter_single_checked t ⟨k,hk⟩
  by_cases h : D.pairedChild i
  · rw [show (Profile.single P).code = .l200 by simp [Profile.code,h]]
    exact h2
  · rw [show (Profile.single P).code = .l100 by simp [Profile.code,h]]
    exact h1 (safe.resolve_left h)

theorem single_zero_ker {j : J} (q : D.SinglePair j) (P : D.SinglePair q.i)
    {u : Fin 4 → F}
    (hu : combination (D.pairRows P.i P.k P.b P.c) u = D.mark q.k)
    (x : Mask A) (ha : x (D.mark q.i) = 0) :
    x (D.mark q.k) = 0 ↔ DonorPanels.ker (normalS u)
      (rawBitsS (observe (D.singleRows q.i P.i P.k P.zero P.b P.c) x)) = true := by
  have hp : x (D.value P.k P.c) = x (D.value P.i P.b) := by
    rw [P.pair,map_add] at ha
    exact add_left_cancel (ha.trans (double_zero _).symm)
  change x (D.mark q.k) = 0 ↔ DonorPanels.ker (normalS u)
      (threeCode (x (D.value P.i P.b)) (x (D.mark P.i)) (x (D.mark P.k))) = true
  rw [normalS,threeCode_ker]
  have h := congrArg x hu
  change x (∑ t, u t • D.pairRows P.i P.k P.b P.c t) = x (D.mark q.k) at h
  rw [Fin.sum_univ_four] at h
  simp only [pairRows,Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
    map_add,map_smul,smul_eq_mul,hp] at h
  rw [← h]
  ring_nf

theorem lowQuarter_single_span (reg : D.Regular) (hh : D.Distinct)
    {j : J} (q : D.SinglePair j) (P : D.SinglePair q.i) {u : Fin 4 → F}
    (hu : combination (D.pairRows P.i P.k P.b P.c) u = D.mark q.k)
    (safe : D.pairedChild q.i ∨ normalS u ≠ 7) :
    LowQuarter q (.single P) := by
  let t := (Profile.single P).zero != q.b
  let k := normalS u
  let ys := (sampleS (Profile.single P).code 2 t).filter (fun e => DonorPanels.ker k e.1)
  obtain ⟨h1,h2⟩ := rawLink_samples reg hh P 2 (Or.inr rfl) t (DonorPanels.ker k)
  rw [activeDatum_two] at h1 h2
  have ch : ∀ x s, lowTest q (.single P) x s =
      ((Profile.single P).addr x s = ((0:F),(0:F),t) ∧ DonorPanels.ker k
        (rawBitsS (observe (D.singleRows q.i P.i P.k P.zero P.b P.c) x)) = true) := by
    intro x s
    apply propext
    unfold lowTest
    have hc : (Profile.single P).addr x s = ((0:F),(0:F),t) → x (D.mark q.i) = 0 :=
      fun ha => (symbol_five.mp ((addr_low_gen (Profile.single P) q.b x s).mp ha)).1
    exact and_congr_right fun h => single_zero_ker q P hu x (hc h)
  have ih : 50000000000 * (ys.length : ℤ) ≤
      4 * DonorPanels.total ys (fun e => DonorPanels.clip e.2.2) :=
    quarter_single P t k (threeCode_lt _ _ _) safe
  have rh : (50000000000 : ℝ) * (ys.length : ℝ) ≤
      4 * (DonorPanels.total ys (fun e => DonorPanels.clip e.2.2) : ℝ) := by exact_mod_cast ih
  unfold LowQuarter
  simp only [ch]
  unfold ys at rh
  linarith only [h1,h2,rh]

/-- A single lower donor suffices for category 4 unless layout 100 has normal 7. -/
theorem meanBounds_single_safe (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {P : D.SinglePair q.i}
    (hZ : Z q.i = .single P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (safe : ∀ u : Fin 4 → F, combination (D.pairRows P.i P.k P.b P.c) u = D.mark q.k →
      D.pairedChild q.i ∨ normalS u ≠ 7)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hout : ∀ u : Fin 4 → F,
      combination (D.pairRows P.i P.k P.b P.c) u ≠ D.mark q.k
  · exact meanBounds_mid_span reg hh Z w q hpc hZ top hml hout
      (by linarith) (by linarith) b C
  · push Not at hout
    obtain ⟨u,hu⟩ := hout
    refine meanBounds_low_quarter reg hh Z w q hpc
      (below_of_top_lt top (by omega)) ?_ hα hβ b C
    rw [hZ]
    exact lowQuarter_single_span reg hh q P hu (safe u hu)

end System
end Reservations.Selection
end
