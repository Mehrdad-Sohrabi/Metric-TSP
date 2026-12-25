import Reservations.Selection

/-!
# Biasing the mask and evaluating the actual signed join

A mask is a functional. The functional is updated by one chord-coordinate
functional at a time. Since a pivot may have nonzero lower coordinates, the
chance of toggling it depends on its old bit. The new pivot bit has exactly
the conditional probability in Section 13.
-/

noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

set_option maxHeartbeats 1000000
variable {I J A : Type} [AddCommGroup A] [Module F A]
abbrev Mask (A : Type) [AddCommGroup A] [Module F A] := A →ₗ[F] F

def char (a : A) (x : Mask A) : ℝ := if x a = 0 then 1 else -1
def miss (a : A) (x : Mask A) := ind (x a = 0)

theorem char_zero (x : Mask A) : char 0 x = 1 := by simp [char]
theorem char_add (a b : A) (x : Mask A) : char (a+b) x = char a x * char b x := by
  rcases binary (x a) with h|h <;> rcases binary (x b) with e|e <;>
    norm_num [char,map_add,h,e,double_zero]

theorem miss_char (a : A) (x : Mask A) : miss a x = (1+char a x)/2 := by
  by_cases h : x a = 0 <;> norm_num [miss,ind,char,h]

theorem miss_bounds (a : A) (x : Mask A) : 0 ≤ miss a x ∧ miss a x ≤ 1 :=
  ⟨ind_nonneg _,ind_le_one _⟩

namespace System

variable (D : System I J A) (z : J → ℝ)

/-- Probability of toggling the next coordinate. -/
def prob (k : ℕ) (x : Mask A) : ℝ :=
  match D.owner k with
  | none => 1/2
  | some j => (1+z j * miss (D.mark j) x * char (D.value j true) x)/2

theorem prob_eq (j : J) (x : Mask A) :
    D.prob z (D.ht j) x =
      (1+z j * miss (D.mark j) x * char (D.value j true) x)/2 := by
  rw [prob,(D.owner_eq _ j).mpr rfl]

theorem prob_bounds (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (k : ℕ) (x : Mask A) :
    0 ≤ D.prob z k x ∧ D.prob z k x ≤ 1 := by
  unfold prob
  cases D.owner k with
  | none => norm_num
  | some j =>
    have h := hz j
    dsimp only
    unfold miss ind char
    split <;> split <;> constructor <;> linarith

def change (k : ℕ) (f : Mask A → ℝ) (x : Mask A) : ℝ :=
  (1-D.prob z k x)*f x + D.prob z k x*f (x+D.test k)

/-- Finite expectation over the first k pivot draws. -/
def ev : ℕ → (Mask A → ℝ) → ℝ
  | 0,f => f 0
  | k+1,f => ev k (D.change z k f)

def E (f : Mask A → ℝ) := D.ev z D.n f

theorem ev_same (k : ℕ) (c : ℝ) : D.ev z k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ev,show D.change z k (fun _ => c) = (fun _ => c) by ext; unfold change; ring,ih]

theorem ev_linear (k : ℕ) (u v : ℝ) (f g : Mask A → ℝ) :
    D.ev z k (fun x => u*f x+v*g x) = u*D.ev z k f + v*D.ev z k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have eq : D.change z k (fun x => u*f x+v*g x) =
        (fun x => u*D.change z k f x + v*D.change z k g x) := by
      ext
      unfold change
      ring
    rw [ev,eq,ih,ev,ev]

theorem ev_mono (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (k : ℕ)
    {f g : Mask A → ℝ} (h : ∀ x, f x ≤ g x) : D.ev z k f ≤ D.ev z k g := by
  induction k generalizing f g with
  | zero => exact h 0
  | succ k ih =>
    rw [ev,ev]
    apply ih
    intro x
    obtain ⟨lo,hi⟩ := D.prob_bounds z hz k x
    exact add_le_add (mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (h (x+D.test k)) lo)

theorem ev_le_some (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (k : ℕ) (f : Mask A → ℝ) :
    ∃ x, D.ev z k f ≤ f x := by
  induction k generalizing f with
  | zero => exact ⟨0,le_rfl⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih (D.change z k f)
    rw [ev]
    unfold change at hx ⊢
    obtain ⟨lo,hi⟩ := D.prob_bounds z hz k x
    rcases le_total (f x) (f (x+D.test k)) with h|h
    · exact ⟨x+D.test k,by linarith only [hx,
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)]⟩
    · exact ⟨x,by linarith only [hx,mul_le_mul_of_nonneg_left h lo]⟩

theorem E_const (c : ℝ) : D.E z (fun _ => c) = c := D.ev_same z D.n c

theorem E_add (f g : Mask A → ℝ) :
    D.E z (fun x => f x + g x) = D.E z f + D.E z g := by
  simpa only [E,one_mul] using D.ev_linear z D.n 1 1 f g

theorem E_sub (f g : Mask A → ℝ) :
    D.E z (fun x => f x - g x) = D.E z f - D.E z g := by
  simpa only [E,one_mul,neg_one_mul,sub_eq_add_neg] using D.ev_linear z D.n 1 (-1) f g

theorem E_mul (u : ℝ) (f : Mask A → ℝ) : D.E z (fun x => u*f x) = u*D.E z f := by
  simpa only [E,zero_mul,add_zero] using D.ev_linear z D.n u 0 f f

theorem E_mul' (f : Mask A → ℝ) (u : ℝ) : D.E z (fun x => f x*u) = D.E z f*u := by
  simpa only [mul_comm u] using D.E_mul z u f

theorem E_div (f : Mask A → ℝ) (u : ℝ) : D.E z (fun x => f x/u) = D.E z f/u := by
  simpa only [div_eq_mul_inv] using D.E_mul' z f u⁻¹

theorem E_sum {T : Type} (s : Finset T) (f : T → Mask A → ℝ) :
    D.E z (fun x => ∑ t ∈ s, f t x) = ∑ t ∈ s, D.E z (f t) := by
  induction s using Finset.induction_on with
  | empty => simp [D.E_const]
  | @insert t s h ih =>
    simp only [sum_insert h,D.E_add,ih]

def Earlier (k : ℕ) (f : Mask A → ℝ) : Prop := ∀ l, k ≤ l → ∀ x, f (x+D.test l) = f x

theorem earlier_char {a : A} {k : ℕ} (ha : D.Below k a) : D.Earlier k (char a) := by
  intro l hl x
  simp [char,ha l hl]

theorem earlier_miss {a : A} {k : ℕ} (ha : D.Below k a) : D.Earlier k (miss a) := by
  intro l hl x
  simp [miss,ha l hl]

theorem earlier_ev {k m : ℕ} {f : Mask A → ℝ} (hf : D.Earlier k f) (hm : k ≤ m) :
    D.ev z m f = D.ev z k f := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have he : D.change z m f = f := by
      ext x
      rw [change,hf m hm]
      ring
    rw [ev,he,ih]

theorem E_step {k : ℕ} {f g : Mask A → ℝ} (hk : k < D.n)
    (hf : D.Earlier (k+1) f) (hg : D.Earlier k g) (h : ∀ x, D.change z k f x = g x) :
    D.E z f = D.E z g := by
  rw [E,E,D.earlier_ev z hf hk,D.earlier_ev z hg hk.le,ev,funext h]

def coeff (a : A) := D.E z (char a)

theorem coeff_zero : D.coeff z 0 = 1 := by
  rw [coeff,show char (0:A) = (fun _ => 1) from funext char_zero,D.E_const]

theorem miss_mean (a : A) : D.E z (miss a) = (1+D.coeff z a)/2 := by
  rw [show miss a = (fun x => (1+char a x)/2) from funext (miss_char a),
    D.E_div,D.E_add,D.E_const,coeff]

theorem toggled {a : A} {k : ℕ} (ha : D.Top k a) (x : Mask A) :
    char a (x+D.test k) = -char a x := by
  rcases binary (x a) with h|h <;> norm_num [char,h,ha.2,double_zero]

theorem unmarked_zero {a : A} {k : ℕ} (hk : k < D.n) (ha : D.Top k a)
    (hu : D.owner k = none) : D.coeff z a = 0 := by
  rw [coeff,← D.E_const z 0]
  apply D.E_step z hk (D.earlier_char ha.1) (fun _ _ _ => rfl)
  intro x
  rw [change,D.toggled ha,prob,hu]
  dsimp only
  ring

theorem char_update {a : A} (j : J) (ha : D.Top (D.ht j) a) (x : Mask A) :
    D.change z (D.ht j) (char a) x =
      -(z j)/2 * (char (a+D.value j true) x + char (a+D.value j false) x) := by
  have hv : D.value j false = D.value j true + D.mark j := by
    rw [← D.partner j true,← add_assoc,double_zero,zero_add]
    rfl
  rw [change,D.prob_eq,D.toggled ha,miss_char,hv,char_add,char_add,char_add]
  ring

/-- Equation (13.15) (`sig:char`), derived from the mask generator. -/
theorem coeff_step {a : A} (j : J) (ha : D.Top (D.ht j) a) :
    D.coeff z a =
      -(z j)/2 * (D.coeff z (a+D.value j true) + D.coeff z (a+D.value j false)) := by
  unfold coeff
  rw [← D.E_add,← D.E_mul]
  refine D.E_step z (D.bound j) (D.earlier_char ha.1) ?_ (D.char_update z j ha)
  intro l hl x
  dsimp only
  rw [D.earlier_char (D.translate j ha true) l hl,D.earlier_char (D.translate j ha false) l hl]

theorem coeff_step' {a : A} (j : J) (ha : D.Top (D.ht j) a) (b : Bool) :
    D.coeff z a =
      -(z j)/2 * (D.coeff z (a+D.value j b) + D.coeff z (a+D.value j (!b))) := by
  cases b
  · rw [D.coeff_step z j ha]
    rw [Bool.not_false,add_comm (D.coeff z (a+D.value j true))]
  · exact D.coeff_step z j ha

theorem coeff_slot (j : J) (b : Bool) :
    D.coeff z (D.value j b) = -(z j)/2 * (1+D.coeff z (D.mark j)) := by
  rw [D.coeff_step' z j (D.top j b) b,double_zero,D.partner,D.coeff_zero]

theorem miss_same {x : Mask A} (j : J) (b : Bool) (h : x (D.mark j) = 0) :
    miss (D.value j b) x = miss (D.value j true) x := by
  cases b
  · rw [← D.partner j true,map_add] at h
    have e : x (D.value j false) = x (D.value j true) :=
      add_left_cancel (h.trans (double_zero _).symm)
    simp [miss,e]
  · rfl

theorem slot_toggle (j : J) (b : Bool) (x : Mask A) :
    miss (D.value j b) (x+D.test (D.ht j)) = 1-miss (D.value j b) x := by
  rw [miss_char,miss_char,D.toggled (D.top j b)]
  ring

theorem marked_step (j : J) (b : Bool) (x : Mask A) :
    D.change z (D.ht j) (fun y => miss (D.value j b) y * miss (D.mark j) y) x =
      (1-z j)/2 * miss (D.mark j) x := by
  rw [change,D.prob_eq,D.slot_toggle,
    D.earlier_miss (D.mark_lower j) (D.ht j) le_rfl]
  by_cases hx : x (D.mark j) = 0
  · rw [D.miss_same j b hx]
    have h : miss (D.mark j) x = 1 := ite_eq_left hx
    rw [h,miss_char]
    unfold char
    split <;> ring
  · have h : miss (D.mark j) x = 0 := ite_eq_right hx
    rw [h]
    ring

/-- A multiplier determined before the draw at j may be carried through
the conditional probability of the common slot bit. -/
theorem slot_draw (j : J) (b : Bool) (f : Mask A → ℝ) (hf : D.Earlier (D.ht j) f) :
    D.E z (fun x => miss (D.value j b) x * miss (D.mark j) x * f x) =
      (1-z j)/2 * D.E z (fun x => miss (D.mark j) x*f x) := by
  rw [← D.E_mul]
  have hs := D.earlier_miss (D.top j b).1
  have hm := D.earlier_miss (D.mark_lower j)
  refine D.E_step z (D.bound j) ?_ ?_ ?_
  · intro k hk x
    dsimp only
    rw [hs k hk,hm k (by omega),hf k (by omega)]
  · intro k hk x
    dsimp only
    rw [hm k hk,hf k hk]
  · intro x
    have t := D.marked_step z j b x
    rw [change] at t ⊢
    rw [hf (D.ht j) le_rfl]
    linarith only [congrArg (fun c => c*f x) t]

variable [Fintype J]

omit [Fintype J] in
theorem earlier_run (j : J) (k : ℕ) (hk : D.ht j ≤ k) (x : Mask A) (s : J → Bool) :
    D.run (x+D.test k) s (D.ht j) = D.run x s (D.ht j) := by
  apply D.agree
  · intro i hi
    rw [LinearMap.add_apply,D.mark_lower i k (by omega),add_zero]
  · exact fun _ _ => rfl

theorem earlier_accept (j : J) : D.Earlier (D.ht j) (fun x => D.accepted x j) := by
  intro k hk x
  simp only [accepted,D.earlier_run j k hk]

def loss (a : A) := D.E z (fun x => miss a x * D.mass x a) / samples J

theorem slot_loss (j : J) (b : Bool) :
    D.loss z (D.value j b) =
      (1-z j)/4 * D.E z (fun x => D.count x j) / samples J := by
  have eq (x : Mask A) : miss (D.value j b) x * miss (D.mark j) x * D.accepted x j =
      2*(miss (D.value j b) x * D.mass x (D.value j b)) := by
    have h : 2*D.mass x (D.value j b) = miss (D.mark j) x * D.accepted x j :=
      (D.slot_mass x j b).trans (D.count_eq x j)
    linarith only [congrArg (fun c => c*miss (D.value j b) x) h]
  have h := D.slot_draw z j b (fun x => D.accepted x j) (D.earlier_accept j)
  simp only [eq,D.E_mul] at h
  have hcount : (fun x => D.count x j) = (fun x => miss (D.mark j) x * D.accepted x j) :=
    funext (fun x => D.count_eq x j)
  rw [loss,hcount]
  congr 1
  linarith only [h]

theorem samples_pos : 0 < samples J := by
  unfold samples
  positivity

/-- The joint credit in the third comparison. -/
theorem slot_saving (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (complete : D.Coordinates)
    (j : J) (hn : D.mark j ≠ 0) (b : Bool) :
    D.loss z (D.value j b) ≤ (1-z j)*(1+D.coeff z (D.mark j))/8 -
      (1-z j)/2 * D.loss z (D.mark j) := by
  have hx (x : Mask A) :
      D.count x j + 2*(miss (D.mark j) x * D.mass x (D.mark j)) ≤
        miss (D.mark j) x * samples J := by
    rw [D.count_eq]
    change miss (D.mark j) x * _ + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left (D.joint x complete j hn)
      (miss_bounds (D.mark j) x).1]
  have he : D.E z (fun x => D.count x j + 2*(miss (D.mark j) x * D.mass x (D.mark j))) ≤
      D.E z (fun x => miss (D.mark j) x * samples J) :=
    D.ev_mono z hz D.n hx
  rw [D.E_add,D.E_mul,D.E_mul',D.miss_mean] at he
  rw [D.slot_loss,loss]
  have hi := samples_pos (J := J)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (hz j).2)]

theorem loss_nonneg (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (a : A) : 0 ≤ D.loss z a := by
  apply div_nonneg _ (samples_pos.le)
  rw [← D.E_const z 0]
  apply D.ev_mono z hz
  intro x
  exact mul_nonneg (miss_bounds a x).1 (sum_nonneg fun _ _ => ind_nonneg _)

theorem no_loss (a : A) (h : ∀ (x : Mask A) (s : J → Bool), ¬ D.Falls x s a) :
    D.loss z a = 0 := by
  have hem (x : Mask A) : D.mass x a = 0 :=
    sum_eq_zero (fun s _ => by simp [ind,h x s])
  simp [loss,hem,D.E_const]

theorem represented_loss (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (j k : J)
    (b c : Bool) (hlt : D.ht k < D.ht j) {a : A} (ha : a = D.value j b+D.value k c) :
    4*D.loss z a ≤ D.E z (fun x => miss a x * miss (D.mark j) x * miss (D.mark k) x) := by
  have he (x : Mask A) :
      4*(miss a x * D.mass x a) ≤
        (miss a x * miss (D.mark j) x * miss (D.mark k) x) * samples J := by
    have t : 4*D.mass x a ≤ miss (D.mark j) x * miss (D.mark k) x * samples J :=
      ha.symm ▸ D.represented_cap x j k b c hlt
    linarith only [mul_le_mul_of_nonneg_left t (miss_bounds a x).1]
  have h : D.E z (fun x => 4*(miss a x * D.mass x a)) ≤
      D.E z (fun x => (miss a x * miss (D.mark j) x * miss (D.mark k) x) * samples J) :=
    D.ev_mono z hz D.n he
  rw [D.E_mul,D.E_mul'] at h
  rw [loss,← mul_div_assoc]
  exact (div_le_iff₀ samples_pos).mpr h

def averagePrice (a : A) := 7/12 + D.coeff z a/12 - 2/3*D.loss z a

theorem average_price_eq (a : A) :
    D.averagePrice z a =
      D.E z (fun x => (∑ s : J → Bool, selectionPrice (D.L x s D.n) x a) / samples J) := by
  have he (x : Mask A) : (∑ s : J → Bool, selectionPrice (D.L x s D.n) x a) / samples J =
      1/2 + miss a x/6 - 2/3*(miss a x * D.mass x a)/samples J := by
    have h (s : J → Bool) : selectionPrice (D.L x s D.n) x a =
        1/2 + miss a x/6 - 2/3*miss a x*ind (D.Falls x s a) := by
      unfold selectionPrice miss ind Falls
      dsimp only; congr 5
    simp only [h,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
    have hp := samples_pos (J := J)
    unfold mass
    unfold samples at *
    field_simp
  simp only [he]
  rw [D.E_sub,D.E_add,D.E_const,D.E_div,D.miss_mean,D.E_div,D.E_mul]
  unfold averagePrice loss
  ring

/-- A mask and designation sequence attaining the full vector of expected
prices in the signed objective, followed by the actual cographic join. -/
theorem biased_score {V E : Type} [Fintype V] [Fintype E] [Fintype I]
    {G : MGraph V E} {edge : E ↪ I} (hg : Cographic G edge D.raw)
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (w : I ⊕ J → ℝ) :
    ∃ y : Mask A, (∑ t, w t * D.averagePrice z (augmented D.raw D.p D.v t)) ≤
      score (augmented D.raw D.p D.v) w y := by
  let r := augmented D.raw D.p D.v
  let price (x : Mask A) (s : J → Bool) (t : I ⊕ J) :=
    selectionPrice (D.L x s D.n) x (r t)
  let g (x : Mask A) (s : J → Bool) := ∑ t, w t * price x s t
  let f (x : Mask A) := (∑ s : J → Bool, g x s) / samples J
  have hf (x : Mask A) :
      f x = ∑ t, w t*((∑ s : J → Bool, price x s t) / samples J) := by
    unfold f g
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun t _ => by rw [← mul_sum,mul_div_assoc]
  have he : (∑ t, w t * D.averagePrice z (r t)) = D.E z f := by
    rw [funext hf]
    rw [D.E_sum z univ (fun t x => w t * ((∑ s : J → Bool, price x s t) / samples J))]
    exact sum_congr rfl (fun t _ => by rw [D.average_price_eq,D.E_mul])
  obtain ⟨x,hx⟩ := D.ev_le_some z hz D.n f
  obtain ⟨s,_,hs⟩ := univ.exists_max_image (g x) univ_nonempty
  have hmax : f x ≤ g x s := by
    apply (div_le_iff₀ samples_pos).mpr
    have hh := sum_le_sum (s := univ) hs
    rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at hh
    exact hh
  obtain ⟨y,hy⟩ := D.actual_score x s hg w
  exact ⟨y,he.le.trans (hx.trans (hmax.trans hy))⟩

/-- A negative slot can always omit its collapse penalty. -/
theorem slot_upper (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (j : J) (b : Bool) :
    D.averagePrice z (D.value j b) ≤ 7/12 := by
  have hn : 0 ≤ D.E z (miss (D.mark j)) := by
    rw [← D.E_const z 0]
    apply D.ev_mono z hz
    exact fun x => (miss_bounds (D.mark j) x).1
  rw [D.miss_mean] at hn
  rw [averagePrice,D.coeff_slot]
  linarith only [D.loss_nonneg z hz (D.value j b),mul_nonneg (hz j).1 hn]

/-- The two joint prices before truncating a negative loss coefficient.
This is exact on the mark, and a lower bound on each positive slot. -/
theorem joint_prices (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (complete : D.Coordinates)
    (j : J) (hn : D.mark j ≠ 0) (b : Bool) :
    let c := D.coeff z (D.mark j)
    let L := D.loss z (D.mark j)
    let a := 8*L-c
    let u := (2-z j)*c-8*(1-z j)*L
    D.averagePrice z (D.mark j) = 7/12-a/12 ∧
      1/2+(z j-u)/24 ≤ D.averagePrice z (D.value j b) := by
  dsimp only
  rw [averagePrice,averagePrice,D.coeff_slot]
  constructor
  · ring
  · linarith only [D.slot_saving z hz complete j hn b]

/-! ## Uniform character estimates. -/

section Characters

omit [Fintype J]

def q : ℝ := 497792/1000000
def sig : ℝ := 291142/1000000
def eta : ℝ := 138214262451171875/1873099570460181204
def u := q*eta
def lowQ := q^2*eta
def highQ := q*(1+lowQ)/2
def highS := sig*(1+eta)/2

theorem eta_formula :
    eta = max (q*sig/(2-q^3*sig)) (q^2/(4-2*q^2-q^4)) := by
  norm_num [eta,q,sig,max_def]

def Represented (a : A) : Prop :=
  ∃ j k b c, D.ht k < D.ht j ∧ a = D.value j b + D.value k c

def bias (j : J) := if D.Represented (D.mark j) then sig else q
def cap (j : J) := if D.Represented (D.mark j) then highS else highQ
def capL (j : J) := if D.Represented (D.mark j) then eta else lowQ

theorem bias_cases (j : J) : D.bias j = sig ∨ D.bias j = q := by
  unfold bias
  split <;> simp

theorem bias_range (j : J) : 0 ≤ D.bias j ∧ D.bias j ≤ 1 := by
  rcases D.bias_cases j with h|h <;> norm_num [h,sig,q]

theorem cap_le (j : J) : D.cap j ≤ highQ := by
  unfold cap
  split <;> norm_num [highS,highQ,lowQ,eta,sig,q]

/-- The owners represent distinct nonzero marks, none of which is a
slot. No restriction on the auxiliary representation graph is used. -/
structure Distinct : Prop where
  nz : ∀ j, D.mark j ≠ 0
  sep : ∀ j, D.Nonslot (D.mark j)
  inj : Function.Injective D.mark

theorem unique_top {a : A} {k n : ℕ} (h₁ : D.Top k a) (h₂ : D.Top n a) : k = n :=
  by have := D.lower_top h₁ h₂.1; have := D.lower_top h₂ h₁.1; omega

theorem repr_top {a : A} {j k : J} (b c : Bool) (hlt : D.ht k < D.ht j)
    (he : a = D.value j b + D.value k c) : D.Top (D.ht j) a := by
  rw [he]
  constructor
  · intro l hl
    rw [map_add,(D.top j b).1 l hl,(D.top k c).1 l (by omega),zero_add]
  · rw [map_add,(D.top j b).2,(D.top k c).1 _ hlt,add_zero]

theorem represented_iff {a : A} {j : J} (ha : D.Top (D.ht j) a) :
    D.Represented a ↔ ∃ b k c, a+D.value j b = D.value k c := by
  constructor
  · rintro ⟨i,k,b,c,hlt,he⟩
    obtain rfl := D.inj (D.unique_top ha (D.repr_top b c hlt he))
    exact ⟨b,k,c,by rw [he,add_right_comm,double_zero,zero_add]⟩
  · rintro ⟨b,k,c,he⟩
    obtain ⟨eq,hlt⟩ := D.repr_from ha b c he
    exact ⟨j,k,b,c,hlt,eq⟩

theorem both_slots (hh : D.Distinct) {a : A} {j : J} (ha : D.Top (D.ht j) a)
    (b : Bool) {k l : J} {c d : Bool} (h₁ : a+D.value j b = D.value k c)
    (h₂ : a+D.value j (!b) = D.value l d) : D.Represented (D.mark j) := by
  have eq : D.mark j = D.value k c + D.value l d := by
    rw [← h₁,← h₂,add_add_add_comm,double_zero,zero_add,D.partner]
  rcases lt_trichotomy (D.ht l) (D.ht k) with h|h|h
  · exact ⟨k,l,c,d,h,eq⟩
  · obtain rfl := D.inj h
    by_cases e : d = c
    · rw [e,double_zero] at eq
      exact (hh.nz j eq).elim
    · have e' : d = !c := by cases c <;> cases d <;> simp_all
      rw [e',D.partner] at eq
      exact (ne_of_lt (D.repr_from ha b c h₁).2 (congrArg D.ht (hh.inj eq).symm)).elim
  · exact ⟨l,k,d,c,h,eq.trans (add_comm _ _)⟩

def c (a : A) := D.coeff D.bias a

structure Bounds (a : A) : Prop where
  slot : ∀ j b, a = D.value j b → -D.cap j ≤ D.c a ∧ D.c a ≤ -sig/2
  unrep : D.Nonslot a → ¬ D.Represented a → -u ≤ D.c a ∧ D.c a ≤ lowQ
  rep : D.Nonslot a → D.Represented a → 0 ≤ D.c a ∧ D.c a ≤ eta

theorem weak {a : A} (h : D.Bounds a) : -highQ ≤ D.c a ∧ D.c a ≤ eta := by
  by_cases h' : D.Nonslot a
  · by_cases hr : D.Represented a
    · have hb := h.rep h' hr
      exact ⟨le_trans (by norm_num [highQ,q,lowQ,eta]) hb.1,hb.2⟩
    · have hb := h.unrep h' hr
      exact ⟨le_trans (by norm_num [highQ,q,lowQ,eta,u]) hb.1,
        hb.2.trans (by norm_num [lowQ,q,eta])⟩
  · unfold Nonslot at h'
    push Not at h'
    obtain ⟨j,b,e⟩ := h'
    have hb := h.slot j b e
    exact ⟨(neg_le_neg (D.cap_le j)).trans hb.1,hb.2.trans (by norm_num [sig,eta])⟩

theorem weak_ns {a : A} (h : D.Bounds a) (hs : D.Nonslot a) :
    -u ≤ D.c a ∧ D.c a ≤ eta := by
  by_cases hr : D.Represented a
  · exact ⟨le_trans (by norm_num [u,q,eta]) (h.rep hs hr).1,(h.rep hs hr).2⟩
  · exact ⟨(h.unrep hs hr).1,(h.unrep hs hr).2.trans (by norm_num [lowQ,q,eta])⟩

theorem good_slot (hh : D.Distinct) (j : J) (b : Bool) (h : D.Bounds (D.mark j)) :
    -D.cap j ≤ D.c (D.value j b) ∧ D.c (D.value j b) ≤ -sig/2 := by
  have he : D.c (D.value j b) = -(D.bias j)/2 * (1 + D.c (D.mark j)) :=
    D.coeff_slot D.bias j b
  rw [he]
  by_cases hr : D.Represented (D.mark j)
  · obtain ⟨h₁,h₂⟩ := h.rep (hh.sep j) hr
    simp only [cap,bias,hr,↓reduceIte,highS,sig]
    constructor <;> linarith only [h₁,h₂]
  · obtain ⟨h₁,h₂⟩ := h.unrep (hh.sep j) hr
    simp only [cap,bias,hr,↓reduceIte,highQ]
    have h' : sig ≤ q*(1-u) := by norm_num [sig,q,u,eta]
    unfold q at *
    constructor <;> linarith only [h₁,h₂,h']

theorem good_unrep {a : A} {j : J} (ha : D.Top (D.ht j) a)
    (hr : ¬D.Represented a) (h : ∀ b, D.Bounds (a+D.value j b)) :
    -u ≤ D.c a ∧ D.c a ≤ lowQ := by
  have n : ∀ b, D.Nonslot (a+D.value j b) := by
    intro b k c h
    exact hr ((D.represented_iff ha).mpr ⟨b,k,c,h⟩)
  obtain ⟨h₁,h₂⟩ := D.weak_ns (h true) (n true)
  obtain ⟨h₃,h₄⟩ := D.weak_ns (h false) (n false)
  have he : D.c a = -(D.bias j)/2*(D.c (a+D.value j true) + D.c (a+D.value j false)) :=
    D.coeff_step D.bias j ha
  rw [he]
  rcases D.bias_cases j with h|h <;> rw [h] <;>
    norm_num [u,lowQ,q,sig,eta] at h₁ h₂ h₃ h₄ ⊢ <;>
    constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem good_rep (hh : D.Distinct) {a : A} {j : J} (ha : D.Top (D.ht j) a)
    (hr : D.Represented a) (h : ∀ b, D.Bounds (a+D.value j b)) :
    0 ≤ D.c a ∧ D.c a ≤ eta := by
  obtain ⟨b,k,c,hb⟩ := (D.represented_iff ha).mp hr
  have he : D.c a = -(D.bias j)/2*(D.c (a+D.value j b) + D.c (a+D.value j (!b))) :=
    D.coeff_step' D.bias j ha b
  rw [he]
  have h₁ := (D.weak (h b)).1
  have h₂ := ((h b).slot k c hb).2
  obtain ⟨h₃,h₄⟩ := D.weak (h (!b))
  constructor
  · apply mul_nonneg_of_nonpos_of_nonpos
    · linarith [(D.bias_range j).1]
    · have h' : eta ≤ sig/2 := by norm_num [eta,sig]
      linarith only [h₂,h₄,h']
  · by_cases hn : D.Nonslot (a+D.value j (!b))
    · have h₅ := (D.weak_ns (h (!b)) hn).1
      rcases D.bias_cases j with h|h <;> rw [h] <;>
        norm_num [u,highQ,lowQ,q,sig,eta] at h₁ h₅ ⊢ <;> linarith only [h₁,h₅]
    · unfold Nonslot at hn
      push Not at hn
      obtain ⟨l,d,he'⟩ := hn
      have hz : D.bias j = sig := ite_eq_left (D.both_slots hh ha b hb he')
      rw [hz]
      norm_num [highQ,lowQ,q,sig,eta] at h₁ h₃ ⊢
      linarith only [h₁,h₃]

theorem character_bounds (hh : D.Distinct) (complete : D.Coordinates)
    (k : ℕ) (hk : k < D.n) {a : A} (ha : D.Top k a) : D.Bounds a := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    have lower (t : A) (hne : t ≠ 0) (hlo : D.Below k t) : D.Bounds t := by
      obtain ⟨l,hl⟩ := complete t hne
      have hlt := D.lower_top hl hlo
      exact ih l hlt (hlt.trans hk) hl
    cases ho : D.owner k with
    | none =>
      have hc : D.c a = 0 := D.unmarked_zero D.bias hk ha ho
      have no : ∀ j b, a ≠ D.value j b := by
        intro j b h
        have he := (D.owner_eq k j).mpr (D.unique_top (D.top j b) (h ▸ ha))
        rw [ho] at he
        contradiction
      exact ⟨fun j b e => (no j b e).elim,fun _ _ => by norm_num [hc,u,lowQ,q,eta],
        fun _ _ => by norm_num [hc,eta]⟩
    | some j =>
      obtain rfl := (D.owner_eq k j).mp ho
      have hn (hs : D.Nonslot a) (b : Bool) : D.Bounds (a+D.value j b) :=
        lower _ (D.translate_ne hs j b) (D.translate j ha b)
      refine ⟨?_,fun hs hr => D.good_unrep ha hr (hn hs),
        fun hs hr => D.good_rep hh ha hr (hn hs)⟩
      intro i b he
      obtain rfl := D.inj (D.unique_top ha (he.symm ▸ D.top i b))
      rw [he]
      exact D.good_slot hh j b (lower _ (hh.nz j) (D.mark_lower j))

theorem mark_bounds (hh : D.Distinct) (complete : D.Coordinates) (j : J) :
    -u ≤ D.c (D.mark j) ∧ D.c (D.mark j) ≤ D.capL j := by
  obtain ⟨k,hk⟩ := complete _ (hh.nz j)
  have hb := D.character_bounds hh complete k
    (lt_trans (D.lower_top hk (D.mark_lower j)) (D.bound j)) hk
  refine ⟨(D.weak_ns hb (hh.sep j)).1,?_⟩
  unfold capL
  split
  next h => exact (hb.rep (hh.sep j) h).2
  next h => exact (hb.unrep (hh.sep j) h).2

end Characters

/-! ## Specialization to the manuscript's numerical comparison -/

def b₀ := (1+3*eta)/4
def b₁ : ℝ := 310927/1000000
def b₃ := -(sig^2)/2
def D₀ := q*b₀ - sig^2*(highS-eta)/2
def D₁ := (q^2+sig)*(1+2*lowQ+eta)/4
def D₃ := (1-sig)*eta

def debit (j : J) := 8*D.loss D.bias (D.mark j)-D.c (D.mark j)
def pairDebit (j : J) := D.c (D.mark j)+D.bias j*D.debit j

def Valid (j : J) (b d : ℝ) : Prop :=
  -D.capL j ≤ D.debit j ∧ D.debit j ≤ b ∧ D.pairDebit j ≤ d

theorem debit_lower (hh : D.Distinct) (complete : D.Coordinates) (j : J) :
    -D.capL j ≤ D.debit j := by
  unfold debit c
  have hb : D.coeff D.bias (D.mark j) ≤ D.capL j := (D.mark_bounds hh complete j).2
  linarith only [hb,D.loss_nonneg D.bias D.bias_range (D.mark j)]

theorem ordinary_unmarked {a : A} {k : ℕ} (ha : D.Top k a) (hk : k < D.n)
    (ho : D.owner k = none) : D.averagePrice D.bias a = 7/12 := by
  rw [averagePrice,D.unmarked_zero D.bias hk ha ho,
    D.no_loss D.bias a (fun x s => D.unmarked x s ha ho)]
  ring

theorem mark_unmarked (hh : D.Distinct) (complete : D.Coordinates)
    (j : J) {k : ℕ} (ha : D.Top k (D.mark j)) (ho : D.owner k = none) :
    D.Valid j b₀ D₀ := by
  have hk := lt_trans (D.lower_top ha (D.mark_lower j)) (D.bound j)
  have hz : D.c (D.mark j) = 0 := D.unmarked_zero D.bias hk ha ho
  refine ⟨D.debit_lower hh complete j,?_⟩
  have hl := D.no_loss D.bias _ (fun x s => D.unmarked x s ha ho)
  norm_num [debit,pairDebit,hz,hl,b₀,D₀,q,sig,eta,highS]

omit [Fintype J] in
theorem slot_character_bounds (hh : D.Distinct) (complete : D.Coordinates)
    (j : J) (b : Bool) : -D.cap j ≤ D.c (D.value j b) ∧ D.c (D.value j b) ≤ -sig/2 :=
  (D.character_bounds hh complete _ (D.bound j) (D.top j b)).slot _ _ rfl

/-- A mark with representations through both top slots has no loss.
Its character has a positive lower bound because both translates are slots. -/
theorem double_bounds (hh : D.Distinct) (complete : D.Coordinates) (j i k l : J)
    (b d e : Bool) (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht i)
    (h₁ : D.mark j = D.value i b + D.value k d)
    (h₂ : D.mark j = D.value i (!b) + D.value l e) :
    D.Valid j b₃ D₃ := by
  have ht := D.repr_top b d hk h₁
  have t₁ : D.mark j + D.value i b = D.value k d := by
    rw [h₁,add_right_comm,double_zero,zero_add]
  have t₂ : D.mark j + D.value i (!b) = D.value l e := by
    rw [h₂,add_right_comm,double_zero,zero_add]
  have hri := D.both_slots hh ht b t₁ t₂
  have hrj : D.Represented (D.mark j) := ⟨i,k,b,d,hk,h₁⟩
  have hzi : D.bias i = sig := ite_eq_left hri
  have hzj : D.bias j = sig := ite_eq_left hrj
  have he : D.c (D.mark j) = -(D.bias i)/2 *
      (D.c (D.mark j + D.value i b) + D.c (D.mark j + D.value i (!b))) :=
    D.coeff_step' D.bias i ht b
  rw [t₁,t₂,hzi] at he
  have hi : D.c (D.mark j) ≤ eta := by
    simpa only [capL,hrj,↓reduceIte] using (D.mark_bounds hh complete j).2
  have lo : sig^2/2 ≤ D.c (D.mark j) := by
    have hu := (D.slot_character_bounds hh complete k d).2
    have hv := (D.slot_character_bounds hh complete l e).2
    unfold sig at *
    linarith only [he,hu,hv]
  have hzero : D.loss D.bias (D.mark j) = 0 := by
    apply D.no_loss
    intro x s
    exact D.double_survives x s i b (D.slot k d) (D.slot l e)
      (fun t h => (D.top k d).1 t (hk.trans_le h))
      (fun t h => (D.top l e).1 t (hl.trans_le h)) rfl rfl h₁ h₂
  refine ⟨D.debit_lower hh complete j,?_,?_⟩
  · rw [debit,hzero,b₃]
    linarith only [lo]
  · rw [pairDebit,debit,hzero,hzj,D₃]
    unfold sig
    linarith only [hi]

theorem priced_pair (hh : D.Distinct) (complete : D.Coordinates)
    (j : J) (b : Bool) :
    D.averagePrice D.bias (D.mark j) = 7/12-D.debit j/12 ∧
    1/2+(D.bias j+D.debit j-D.pairDebit j)/24 ≤ D.averagePrice D.bias (D.value j b) := by
  obtain ⟨hm,hs⟩ := D.joint_prices D.bias D.bias_range complete j (hh.nz j) b
  refine ⟨hm,?_⟩
  unfold pairDebit debit c
  linarith only [hs]

def delta (j : J) (b w s : ℝ) := if 2*w < s then b+D.capL j else 0

/-- After the Section 13 transfer, the verified comparison prices follow
from the two local budget inequalities. -/
theorem transfer (hh : D.Distinct) (complete : D.Coordinates)
    {j : J} {b d : ℝ} (hv : D.Valid j b d) (w r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    w*(7/12-b/12)+(r+t)*(1/2+(D.bias j+b-d)/24) ≤
      w*D.averagePrice D.bias (D.mark j)+r*D.averagePrice D.bias (D.value j true) +
      t*D.averagePrice D.bias (D.value j false) + (r+t-2*w)*D.delta j b w (r+t)/24 := by
  have hm := (D.priced_pair hh complete j true).1
  have h₁ := mul_le_mul_of_nonneg_left (D.priced_pair hh complete j true).2 hr
  have h₂ := mul_le_mul_of_nonneg_left (D.priced_pair hh complete j false).2 ht
  have h₃ := mul_le_mul_of_nonneg_left hv.2.2 (add_nonneg hr ht)
  rw [hm,delta]
  split
  next h =>
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.mpr h.le)]
  next h =>
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hv.2.1 (sub_nonneg.mpr (le_of_not_gt h))]

end System
end Reservations.Selection
