import Reservations.Quartic

/-!
# The uniform mask with all ordinary exceptions

This is a second comparison obtained from the same scan as the biased
mask. Its mark loss and the zero-order joint slot estimate are proved
without a bound on the number of opposite tests. The represented-mark
witness gains of the paper are separate, stronger estimates.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000
variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

theorem fair {j : J} : 0 ≤ (0 : J → ℝ) j ∧ (0 : J → ℝ) j ≤ 1 := by simp

theorem fair_coeff {k : ℕ} {a : A} (ht : D.Top k a) (hk : k < D.n) :
    D.coeff 0 a = 0 := by
  cases h : D.owner k with
  | none => exact D.unmarked_zero 0 hk ht h
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp h
    rw [D.coeff_step 0 i ht]
    simp

theorem fair_nonzero (complete : D.Coordinates) {a : A} (hb : D.Below D.n a)
    (hne : a ≠ 0) : D.coeff 0 a = 0 := by
  obtain ⟨k,hk⟩ := complete _ hne
  exact D.fair_coeff hk (D.lower_top hk hb)

theorem fair_mark (hh : D.Distinct) (complete : D.Coordinates) (j : J) :
    D.coeff 0 (D.mark j) = 0 := D.fair_nonzero complete (D.mark_below j) (hh.nz j)

theorem fair_two (hh : D.Distinct) (complete : D.Coordinates)
    {j k : J} (hne : j ≠ k) :
    D.E 0 (fun x => miss (D.mark j) x * miss (D.mark k) x) = 1/4 := by
  have h (x : Mask A) : miss (D.mark j) x * miss (D.mark k) x =
      (1+char (D.mark j) x+char (D.mark k) x+char (D.mark j+D.mark k) x)/4 := by
    rw [miss_char,miss_char,char_add]
    ring
  have he : D.mark j+D.mark k ≠ 0 :=
    fun e => hne (hh.inj (add_right_cancel (e.trans (double_zero _).symm)))
  have h₁ := D.fair_nonzero complete (D.below_add (D.mark_below j) (D.mark_below k)) he
  have h₂ := D.fair_mark hh complete j
  have h₃ := D.fair_mark hh complete k
  unfold coeff at h₁ h₂ h₃
  rw [funext h,D.E_div]
  simp only [D.E_add,D.E_const,h₁,h₂,h₃,add_zero]

theorem fair_draw {k : ℕ} {a : A} (ha : D.Top k a) (hk : k < D.n)
    {f : Mask A → ℝ} (hf : D.Earlier k f) :
    D.E 0 (fun x => miss a x*f x) = D.E 0 f/2 := by
  rw [← D.E_div]
  refine D.E_step 0 hk ?_ ?_ ?_
  · intro m hm x
    dsimp only
    rw [D.earlier_miss ha.1 m hm,hf m (by omega)]
  · intro m hm x
    dsimp only
    rw [hf m hm]
  · intro x
    have hp : D.prob 0 k x = 1/2 := by
      unfold prob
      cases D.owner k <;> simp
    rw [change,hp,hf k le_rfl,miss_char,miss_char,D.toggled ha]
    ring

variable [Fintype J]

theorem earlier_mass (j : J) {a : A} (ht : D.Top (D.ht j) a) :
    D.Earlier (D.ht j) (fun x => D.mass x a) := by
  intro k hk x
  refine sum_congr rfl fun s _ => ?_
  have hr := D.earlier_run j k hk x s
  have hm : (x+D.test k) (D.mark j) = x (D.mark j) := by
    rw [LinearMap.add_apply,D.mark_lower j k hk,add_zero]
  simp only [D.entry _ _ j ht,Allowed,L,hr,hm]

theorem nonslot_fair (hh : D.Distinct) (complete : D.Coordinates)
    {j : J} {a : A} (ht : D.Top (D.ht j) a) (hs : D.Nonslot a) :
    16*D.E 0 (fun x => D.mass x a) ≤ samples J := by
  by_cases h : D.Represented a
  · obtain ⟨i,l,b,d,hl,he⟩ := h
    have hm : D.E 0 (fun x => 4*D.mass x a) ≤
        D.E 0 (fun x => miss (D.mark i) x * miss (D.mark l) x * samples J) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      rw [he]
      exact D.represented_cap x i l b d hl
    rw [D.E_mul,D.E_mul',D.fair_two hh complete (fun e => hl.ne (congrArg D.ht e.symm))] at hm
    linarith only [hm]
  have hchild (b : Bool) :
      16*D.E 0 (fun x => miss (D.mark j) x * D.mass x (a+D.value j b)) ≤ samples J := by
    obtain ⟨m,hm⟩ := complete _ (D.translate_ne hs j b)
    cases ho : D.owner m with
    | none =>
      simp only [fun x => D.outside x hm ho,mul_zero,D.E_const]
      exact samples_pos.le
    | some k =>
      obtain rfl := (D.owner_eq _ _).mp ho
      have hk := D.lower_top hm (D.translate j ht b)
      have hn : D.Nonslot (a+D.value j b) :=
        fun l d he => h ((D.represented_iff ht).mpr ⟨b,l,d,he⟩)
      have he : D.E 0 (fun x => 4*(miss (D.mark j) x * D.mass x (a+D.value j b))) ≤
          D.E 0 (fun x => miss (D.mark j) x * miss (D.mark k) x * samples J) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        have hc : 4*D.mass x (a+D.value j b) ≤ miss (D.mark k) x * samples J :=
          D.nonslot_cap x complete hm hn
        linarith only [mul_le_mul_of_nonneg_left hc (miss_bounds (D.mark j) x).1]
      rw [D.E_mul,D.E_mul',D.fair_two hh complete (fun e => hk.ne (congrArg D.ht e.symm))] at he
      linarith only [he]
  have he : D.E 0 (fun x => 2*D.mass x a) ≤ D.E 0 (fun x =>
      miss (D.mark j) x * D.mass x (a+D.value j true) +
      miss (D.mark j) x * D.mass x (a+D.value j false)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [← mul_add]
    exact D.recurrence x j ht
  rw [D.E_mul,D.E_add] at he
  linarith only [he,hchild true,hchild false]

def collapse (j : J) := 2*D.loss 0 (D.mark j)
def gain (j : J) := 1-4*D.loss 0 (D.mark j)-8*D.loss 0 (D.value j true)

theorem uniform_cap (hh : D.Distinct) (complete : D.Coordinates) (j : J) :
    D.collapse j ≤ 1/16 := by
  obtain ⟨k,hk⟩ := complete _ (hh.nz j)
  cases ho : D.owner k with
  | none =>
    rw [collapse,D.no_loss 0 _ (fun x s => D.unmarked x s hk ho)]
    norm_num
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hi := (D.lower_top hk (D.mark_lower j)).trans (D.bound j)
    have hm := D.nonslot_fair hh complete hk (hh.sep j)
    rw [collapse,loss,D.fair_draw hk hi (D.earlier_mass i hk)]
    have hp := samples_pos (J := J)
    field_simp
    linarith only [hm]

theorem uniform_double (j : J) (hd : D.Double j) : D.collapse j = 0 := by
  obtain ⟨i,k,l,b,d,e,hk,hl,h₁,h₂⟩ := hd
  have hz : D.loss 0 (D.mark j) = 0 := by
    apply D.no_loss
    intro x s
    exact D.double_survives x s i b (D.slot k d) (D.slot l e)
      (fun t h => (D.top k d).1 t (hk.trans_le h))
      (fun t h => (D.top l e).1 t (hl.trans_le h)) rfl rfl h₁ h₂
  rw [collapse,hz,mul_zero]

theorem gain_nonneg (hh : D.Distinct) (complete : D.Coordinates) (j : J) :
    0 ≤ D.gain j := by
  have h := D.slot_saving 0 (fun _ => fair) complete j (hh.nz j) true
  rw [D.fair_mark hh complete j,Pi.zero_apply] at h
  unfold gain
  linarith only [h]

def picked (j : J) := D.E 0 (fun x => D.mass x (D.value j true)) / samples J

theorem picked_eq (j : J) (b : Bool) :
    D.picked j = D.E 0 (fun x => D.mass x (D.value j b)) / samples J := by
  have h (x : Mask A) : D.mass x (D.value j true) = D.mass x (D.value j b) :=
    mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
      ((D.slot_mass x j true).trans (D.slot_mass x j b).symm)
  exact congrArg (fun f => D.E 0 f / samples J) (funext h)

theorem picked_loss (j : J) (b : Bool) : D.picked j = 2*D.loss 0 (D.value j b) := by
  rw [D.picked_eq j b,loss,D.fair_draw (D.top j b) (D.bound j) (D.slot_earlier j b)]
  ring

theorem witness_union (x : Mask A) (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d) :
    D.accepted x j + D.mass x (D.value i b) + D.mass x (D.value l d) ≤
      samples J + D.mass x (D.mark j) := by
  have hlt' := D.lower_top (D.repr_top b d hlt ha) (D.mark_lower j)
  have step (s : J → Bool) :
      ind (D.Clear j (D.run x s (D.ht j))) +
        ind (D.Falls x s (D.value i b)) + ind (D.Falls x s (D.value l d)) ≤
      1 + ind (D.Falls x s (D.mark j)) := by
    have ho : D.Falls x s (D.value i b) → ¬D.Clear j (D.run x s (D.ht j)) := by
      intro hf hc
      have hb : D.Below (D.ht j) (D.value i b) := fun t h => (D.top i b).1 t (by omega)
      have hw := (D.stable x s hb (D.bound j).le).mp hf
      apply hc.2 (D.slot l d)
      change D.mark j + D.value l d ∈ D.L x s (D.ht j)
      rw [ha,add_assoc,double_zero,add_zero]
      exact hw
    have ho' := D.witness_excludes x s j i l b d hlt ha
    have hprod : D.Falls x s (D.mark j) ↔
        D.Falls x s (D.value i b) ∧ D.Falls x s (D.value l d) := by
      rw [ha,D.product x s i l b d hlt]
    by_cases h₁ : D.Falls x s (D.value i b)
    · by_cases h₂ : D.Falls x s (D.value l d) <;> norm_num [ind,hprod,h₁,h₂,ho h₁]
    by_cases h₂ : D.Falls x s (D.value l d)
    · norm_num [ind,hprod,h₁,h₂,ho' h₂]
    · simpa [ind,hprod,h₁,h₂] using ind_le_one (D.Clear j (D.run x s (D.ht j)))
  have h := sum_le_sum (s := univ) fun s _ => step s
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,accepted,mass,samples] using h

theorem witness_gain (hh : D.Distinct) (complete : D.Coordinates) (j i l : J)
    (b d : Bool) (hlt : D.ht l < D.ht i) (ha : D.mark j = D.value i b+D.value l d) :
    D.picked i+D.picked l-3*D.collapse j ≤ D.gain j := by
  have ht := D.repr_top b d hlt ha
  have h (x : Mask A) :
      D.count x j + miss (D.mark j) x * D.mass x (D.value i b)
          + miss (D.mark j) x * D.mass x (D.value l d) ≤
        miss (D.mark j) x * samples J + miss (D.mark j) x * D.mass x (D.mark j) := by
    rw [D.count_eq]
    change miss (D.mark j) x * _ + _ + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left (D.witness_union x j i l b d hlt ha)
      (miss_bounds (D.mark j) x).1]
  have hm := D.ev_mono 0 (fun _ => fair) D.n h
  change D.E 0 _ ≤ D.E 0 _ at hm
  rw [D.E_add,D.E_add,D.E_add,
    D.fair_draw ht (D.bound i) (D.slot_earlier i b),
    D.fair_draw ht (D.bound i) (f := fun x => D.mass x (D.value l d))
      (fun t hit => D.slot_earlier l d t (hlt.le.trans hit)),
    D.E_mul',D.miss_mean,D.fair_mark hh complete j] at hm
  rw [D.picked_eq i b,D.picked_eq l d,gain,D.slot_loss,collapse,loss,Pi.zero_apply]
  have hp := samples_pos (J := J)
  field_simp
  linarith only [hm]

theorem high_collapse (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d)
    {m : ℕ} (hm : D.Top m (D.mark i)) (hl : D.ht l ≤ m) :
    4*D.collapse j ≤ D.picked l := by
  have ht := D.repr_top b d hlt ha
  have h (x : Mask A) : 2*D.mass x (D.mark j) ≤ miss (D.mark i) x * D.mass x (D.value l d) := by
    rw [ha]
    exact D.mass_product x i l b d hlt
  have he := D.ev_mono 0 (fun _ => fair) D.n h
  change D.E 0 _ ≤ D.E 0 _ at he
  rw [D.E_mul,D.fair_draw hm ((D.lower_top hm (D.mark_lower i)).trans (D.bound i))
    (f := fun x => D.mass x (D.value l d)) (fun k hk => D.slot_earlier l d k (hl.trans hk))] at he
  rw [collapse,loss,D.fair_draw ht (D.bound i) (D.earlier_mass i ht),D.picked_eq l d]
  have hp := samples_pos (J := J)
  field_simp
  linarith only [he]

theorem high_gain (hh : D.Distinct) (complete : D.Coordinates) (j i l : J)
    (b d : Bool) (hlt : D.ht l < D.ht i) (ha : D.mark j = D.value i b+D.value l d)
    {m : ℕ} (hm : D.Top m (D.mark i)) (hl : D.ht l ≤ m) :
    D.picked i+D.picked l/4 ≤ D.gain j := by
  linarith only [D.witness_gain hh complete j i l b d hlt ha,
    D.high_collapse j i l b d hlt ha hm hl]

theorem double_gain (hh : D.Distinct) (complete : D.Coordinates) (j i l : J)
    (b d : Bool) (hlt : D.ht l < D.ht i) (ha : D.mark j = D.value i b+D.value l d)
    (hd : D.Double j) : D.picked i+D.picked l ≤ D.gain j := by
  linarith only [D.witness_gain hh complete j i l b d hlt ha,D.uniform_double j hd]

theorem uniform_prices (hh : D.Distinct) (complete : D.Coordinates) (j : J) (b : Bool) :
    D.averagePrice 0 (D.mark j) = 7/12-D.collapse j/3 ∧
    D.averagePrice 0 (D.value j b) = 1/2+(2*D.collapse j+D.gain j)/12 := by
  have hs := D.fair_coeff (D.top j b) (D.bound j)
  rw [averagePrice,averagePrice,D.fair_mark hh complete j,hs,gain,collapse]
  constructor
  · ring
  · linarith only [D.picked_loss j true,D.picked_loss j b]

/-- Exact second prices with the actual graph-dependent joint gain. -/
theorem second_comparison {V E : Type} [Fintype V] [Fintype E] [Fintype I]
    {G : MGraph V E} {edge : E ↪ I} (hg : Cographic G edge D.raw)
    (hh : D.Distinct) (complete : D.Coordinates)
    (u : I → ℝ) (r t w : J → ℝ)
    (hu : ∀ i, u i ≠ 0 → ∃ k < D.n, D.Top k (D.raw i) ∧ D.owner k = none) :
    ∃ y : Mask A, (∑ i, u i*(7/12)) +
      (∑ j, (w j*(7/12-D.collapse j/3)+(r j+t j)*(1/2+(2*D.collapse j+D.gain j)/12))) ≤
      (∑ i, u i * bit (y (D.raw i))) +
      (∑ j, (w j * bit (y (D.mark j)) + r j * bit (y (D.value j true)) +
        t j * bit (y (D.value j false)))) := by
  let weight := Sum.elim (fun i => u i + collect D.p r i + collect D.v t i) w
  obtain ⟨y,hy⟩ := D.biased_score 0 hg (fun _ => fair) weight
  have eq (f : A → ℝ) :
      (∑ i, weight i * f (augmented D.raw D.p D.v i)) =
      (∑ i, u i * f (D.raw i)) +
      (∑ j, (w j * f (D.mark j) + r j * f (D.value j true) +
        t j * f (D.value j false))) := by
    simp only [weight,Fintype.sum_sum_type,augmented,Sum.elim_inl,Sum.elim_inr,add_mul,
      sum_add_distrib,collect_sum]
    simp only [mark,value,slot,↓reduceIte,Bool.false_eq_true]
    ring
  have h₁ : (∑ i, u i*(7/12)) = ∑ i, u i*D.averagePrice 0 (D.raw i) := by
    apply sum_congr rfl
    intro i _
    by_cases hz : u i = 0
    · simp [hz]
    · obtain ⟨k,hk,ht,ho⟩ := hu i hz
      rw [averagePrice,D.unmarked_zero 0 hk ht ho,
        D.no_loss 0 _ (fun x s => D.unmarked x s ht ho)]
      ring
  unfold score at hy
  rw [eq,eq (fun a => bit (y a))] at hy
  rw [h₁]
  refine ⟨y,le_trans (add_le_add le_rfl (sum_le_sum (fun j _ => ?_))) hy⟩
  rw [(D.uniform_prices hh complete j true).1,
    (D.uniform_prices hh complete j true).2,(D.uniform_prices hh complete j false).2]
  exact le_of_eq (by ring)


/-! ## A bound on the cost of rejection tests

The tests are allowed to reference higher slots processed before the owner.
The top of the tested sum determines the mask factor in the upper bound.
-/

theorem mass_below (complete : D.Coordinates) {k : ℕ} {a : A}
    (ha : D.Below k a) (hne : a ≠ 0) : D.Earlier k (fun x => D.mass x a) := by
  obtain ⟨m,hm⟩ := complete _ hne
  have hmk := D.lower_top hm ha
  cases h : D.owner m with
  | none =>
    intro l _ x
    exact (D.outside _ hm h).trans (D.outside _ hm h).symm
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp h
    exact fun l hl => D.earlier_mass i hm l (hmk.le.trans hl)

theorem fair_mass (hh : D.Distinct) (complete : D.Coordinates) {a : A} (hne : a ≠ 0) :
    4*D.E 0 (fun x => D.mass x a) ≤ samples J := by
  obtain ⟨k,hk⟩ := complete _ hne
  cases h : D.owner k with
  | none =>
    simp only [fun x => D.outside x hk h,mul_zero,D.E_const]
    exact samples_pos.le
  | some j =>
    obtain rfl := (D.owner_eq _ _).mp h
    have he : D.E 0 (fun x => 2*D.mass x a) ≤
        D.E 0 (fun x => miss (D.mark j) x * samples J) :=
      D.ev_mono 0 (fun _ => fair) D.n (fun x =>
        (D.mass_le_count x j hk).trans (D.count_le x j))
    rw [D.E_mul,D.E_mul',D.miss_mean,D.fair_mark hh complete j] at he
    linarith only [he]


theorem conditioned_mass (hh : D.Distinct) (complete : D.Coordinates) (j : J)
    {a : A} (hne : a ≠ 0) (hlo : D.Below (D.ht j) a) :
    8*D.E 0 (fun x => miss (D.mark j) x * D.mass x a) ≤ samples J := by
  obtain ⟨k,hk⟩ := complete _ hne
  cases h : D.owner k with
  | none =>
    simp only [fun x => D.outside x hk h,mul_zero,D.E_const]
    exact samples_pos.le
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp h
    have hne' : j ≠ i := fun e => (D.lower_top hk hlo).ne (congrArg D.ht e.symm)
    have he : D.E 0 (fun x => 2*(miss (D.mark j) x * D.mass x a)) ≤
        D.E 0 (fun x => miss (D.mark j) x * miss (D.mark i) x * samples J) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have hb : 2*D.mass x a ≤ miss (D.mark i) x * samples J :=
        (D.mass_le_count x i hk).trans (D.count_le x i)
      linarith only [mul_le_mul_of_nonneg_left hb (miss_bounds (D.mark j) x).1]
    rw [D.E_mul,D.E_mul',D.fair_two hh complete hne'] at he
    linarith only [he]

theorem conditioned_nonslot (hh : D.Distinct) (complete : D.Coordinates) (j : J)
    {a : A} (hne : a ≠ 0) (hlo : D.Below (D.ht j) a) (ha : D.Nonslot a) :
    16*D.E 0 (fun x => miss (D.mark j) x * D.mass x a) ≤ samples J := by
  obtain ⟨k,hk⟩ := complete _ hne
  cases h : D.owner k with
  | none =>
    simp only [fun x => D.outside x hk h,mul_zero,D.E_const]
    exact samples_pos.le
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp h
    have hne' : j ≠ i := fun e => (D.lower_top hk hlo).ne (congrArg D.ht e.symm)
    have he : D.E 0 (fun x => 4*(miss (D.mark j) x * D.mass x a)) ≤
        D.E 0 (fun x => miss (D.mark j) x * miss (D.mark i) x * samples J) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have hb : 4*D.mass x a ≤ miss (D.mark i) x * samples J :=
        D.nonslot_cap x complete hk ha
      linarith only [mul_le_mul_of_nonneg_left hb (miss_bounds (D.mark j) x).1]
    rw [D.E_mul,D.E_mul',D.fair_two hh complete hne'] at he
    linarith only [he]

def testCost (a : A) : ℝ := if D.Nonslot a then 1/32 else 1/16

theorem picked_bound (hh : D.Distinct) (complete : D.Coordinates) (j : J)
    (S : Finset A) (hS : ∀ a ∈ S, a ≠ 0 ∧ D.Below (D.ht j) a)
    (cover : ∀ (x : Mask A) (s : J → Bool), ¬D.Clear j (D.run x s (D.ht j)) →
      ∃ a ∈ S, D.Falls x s a) :
    1/4 - (∑ a ∈ S, D.testCost a) ≤ D.picked j := by
  have hu (x : Mask A) (s : J → Bool) :
      1 ≤ ind (D.Clear j (D.run x s (D.ht j))) + ∑ a ∈ S, ind (D.Falls x s a) := by
    by_cases h : D.Clear j (D.run x s (D.ht j))
    · rw [show ind _ = 1 from ite_eq_left h]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => ind_nonneg _)
    obtain ⟨a,ha,hf⟩ := cover x s h
    have hc := single_le_sum (s := S) (f := fun a => ind (D.Falls x s a))
      (fun _ _ => ind_nonneg _) ha
    rw [show ind _ = 1 from ite_eq_left hf] at hc
    exact hc.trans (le_add_of_nonneg_left (ind_nonneg _))
  have hm (x : Mask A) :
      miss (D.mark j) x * samples J ≤ 2*D.mass x (D.value j true) +
        ∑ a ∈ S, miss (D.mark j) x * D.mass x a := by
    have h := sum_le_sum (s := univ) (fun s _ => hu x s)
    rw [sum_const,nsmul_eq_mul,mul_one,card_univ,sum_add_distrib,
      sum_comm (s := univ) (t := S)] at h
    rw [D.slot_mass,D.count_eq,← mul_sum]
    change _ ≤ miss (D.mark j) x * _ + _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h (miss_bounds (D.mark j) x).1
  have he := D.ev_mono 0 (fun _ => fair) D.n hm
  change D.E 0 _ ≤ D.E 0 _ at he
  rw [D.E_mul',D.miss_mean,D.fair_mark hh complete j,D.E_add,D.E_mul,
    D.E_sum 0 S (fun a x => miss (D.mark j) x * D.mass x a)] at he
  have hcost (a : A) (ha : a ∈ S) :
      D.E 0 (fun x => miss (D.mark j) x * D.mass x a) ≤ D.testCost a*(2*samples J) := by
    obtain ⟨hn,hlo⟩ := hS a ha
    unfold testCost
    split
    next hs => linarith only [D.conditioned_nonslot hh complete j hn hlo hs]
    next => linarith only [D.conditioned_mass hh complete j hn hlo]
  have ht := sum_le_sum (s := S) hcost
  rw [← sum_mul] at ht
  rw [picked]
  apply (le_div_iff₀ samples_pos).mpr
  linarith only [he,ht]

end System
end Reservations.Selection
