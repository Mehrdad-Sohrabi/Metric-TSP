import Reservations.Biased

/-!
# Single representations and joint losses

Compute the three-indicator moment by character identities. The recovered
slot reward also counts exceptions when a lower witness is selected while
the intermediate mark bit is one.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000
variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

theorem miss_product (a b t : A) :
    8*D.E D.bias (fun x => miss a x * miss b x * miss t x) =
      1+D.c b+D.c t+D.c (b+t)+D.c a+D.c (a+b)+D.c (a+t)+D.c ((a+t)+b) := by
  have h (x : Mask A) :
      8*(miss a x * miss b x * miss t x) = 1+char b x+char t x+char (b+t) x+
        char a x+char (a+b) x+char (a+t) x+char ((a+t)+b) x := by
    simp only [miss_char,char_add]
    ring
  rw [← D.E_mul,funext h]
  simp only [D.E_add,D.E_const,c,coeff]

theorem mark_partner (i : J) (b : Bool) :
    D.value i b+D.mark i = D.value i (!b) := by
  rw [← D.partner i b,← add_assoc,double_zero,zero_add]

theorem c_slot_swap (i : J) (b : Bool) :
    D.c (D.value i b) = D.c (D.value i (!b)) := by
  rw [c,c,D.coeff_slot,D.coeff_slot]

theorem c_slot_plus (i : J) (b : Bool) {a : A} (ha : D.Below (D.ht i) a) :
    D.c (D.value i b + a) = -(D.bias i)/2 * (D.c a + D.c (a+D.mark i)) := by
  have ht : D.Top (D.ht i) (D.value i b + a) := by
    constructor
    · intro k hk
      rw [map_add,(D.top i b).1 k hk,ha k (by omega),zero_add]
    · rw [map_add,(D.top i b).2,ha _ le_rfl,add_zero]
  unfold c
  rw [D.coeff_step' D.bias i ht b,add_right_comm,double_zero,zero_add,
    add_right_comm,D.partner,add_comm (D.mark i)]

theorem triple_formula (i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    {a : A} (ha : a = D.value i b + D.value l d) :
    8*D.E D.bias (fun x => miss a x * miss (D.mark i) x * miss (D.mark l) x) -
    4*D.c a =
      1+D.c (D.mark i)+D.c (D.mark l)+D.c (D.mark i+D.mark l) +
      D.bias i * (D.c (D.mark i+D.value l d)-D.c (D.mark i+D.value l (!d))) := by
  have hlo (e : Bool) : D.Below (D.ht i) (D.value l e) :=
    fun k hk => (D.top l e).1 k (hlt.trans_le hk)
  have e₁ : a + D.mark i = D.value i (!b) + D.value l d := by
    rw [ha,add_right_comm,D.mark_partner]
  have e₂ : a + D.mark l = D.value i b+D.value l (!d) := by
    rw [ha,add_assoc,D.mark_partner]
  have e₃ : a + D.mark l + D.mark i = D.value i (!b)+D.value l (!d) := by
    rw [e₂,add_right_comm,D.mark_partner]
  rw [D.miss_product,e₃,e₁,e₂,ha,D.c_slot_plus i b (hlo d),
    D.c_slot_plus i (!b) (hlo d),D.c_slot_plus i b (hlo (!d)),
    D.c_slot_plus i (!b) (hlo (!d)),D.c_slot_swap l d,add_comm (D.value l d) (D.mark i),
    add_comm (D.value l (!d)) (D.mark i)]
  ring

theorem low_formula (i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (hlow : D.Below (D.ht l) (D.mark i))
    {a : A} (ha : a = D.value i b+D.value l d) :
    D.c (D.mark i+D.value l d) = D.c (D.mark i+D.value l (!d)) ∧
    4*D.c a = D.bias i*D.bias l*
      (1+D.c (D.mark i)+D.c (D.mark l)+D.c (D.mark i+D.mark l)) := by
  have hlo : D.Below (D.ht i) (D.value l d) :=
    fun k hk => (D.top l d).1 k (hlt.trans_le hk)
  rw [ha,D.c_slot_plus i b hlo,add_comm (D.mark i) (D.value l d),
    add_comm (D.mark i) (D.value l (!d)),D.c_slot_plus l d hlow,D.c_slot_plus l (!d) hlow]
  have ht : D.c (D.value l d) = -(D.bias l)/2*(1+D.c (D.mark l)) :=
    D.coeff_slot D.bias l d
  rw [ht]
  exact ⟨rfl,by ring⟩

def X (i l : J) (d : Bool) :=
  D.c (D.mark i)+D.c (D.mark l)+D.c (D.mark i+D.mark l) +
  D.bias i * (D.c (D.mark i+D.value l d)-D.c (D.mark i+D.value l (!d)))

variable [Fintype J]

theorem triple_bound (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d) :
    4*D.debit j ≤ 1+D.X i l d := by
  have hl := D.represented_loss D.bias D.bias_range i l b d hlt ha
  have h := D.triple_formula i l b d hlt ha
  unfold debit X
  linarith only [hl,h]

theorem low_single (hh : D.Distinct) (complete : D.Coordinates)
    (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d)
    (hlow : D.Below (D.ht l) (D.mark i)) :
    D.Valid j b₁ D₁ := by
  have hri : D.Represented (D.mark j) := ⟨i,l,b,d,hlt,ha⟩
  have hzj : D.bias j = sig := ite_eq_left hri
  have hi := (D.mark_bounds hh complete i).2
  have hl := (D.mark_bounds hh complete l).2
  have hne : D.mark i+D.mark l ≠ 0 := by
    intro e
    have h : i = l := hh.inj (add_right_cancel (e.trans (double_zero _).symm))
    exact hlt.ne (congrArg D.ht h.symm)
  obtain ⟨k,hk⟩ := complete _ hne
  have hlow' : D.Below (D.ht l) (D.mark i+D.mark l) := by
    intro t h
    rw [map_add,hlow t h,D.mark_lower l t h,zero_add]
  have ht := (D.weak (D.character_bounds hh complete k
    ((D.lower_top hk hlow').trans (D.bound l)) hk)).2
  obtain ⟨e₁,e₂⟩ := D.low_formula i l b d hlt hlow ha
  have hA := D.triple_bound j i l b d hlt ha
  rw [X,e₁,sub_self,mul_zero,add_zero] at hA
  refine ⟨D.debit_lower hh complete j,?_⟩
  rw [pairDebit,hzj]
  by_cases h₁ : D.Represented (D.mark i) <;> by_cases h₂ : D.Represented (D.mark l) <;>
    simp only [bias,capL,h₁,h₂,↓reduceIte] at hi hl e₂ <;>
    norm_num [b₁,D₁,sig,q,lowQ,eta] at hi hl ht e₂ ⊢ <;>
    constructor <;> linarith only [hi,hl,ht,hA,e₂]

section Upper
omit [Fintype J]

theorem X_partner (i l : J) (d : Bool) :
    D.mark i+D.value l (!d) = (D.mark i+D.value l d) + D.mark l := by
  rw [add_assoc,D.mark_partner]

theorem below_add {a t : A} {k : ℕ} (ha : D.Below k a) (ht : D.Below k t) :
    D.Below k (a+t) := by
  intro l hl
  rw [map_add,ha l hl,ht l hl,zero_add]

theorem mark_below (j : J) : D.Below D.n (D.mark j) :=
  fun k h => D.mark_lower j k ((D.bound j).le.trans h)

theorem value_below (j : J) (b : Bool) : D.Below D.n (D.value j b) :=
  fun k h => (D.top j b).1 k ((D.bound j).trans_le h)

theorem all_bounds (hh : D.Distinct) (complete : D.Coordinates)
    {a : A} (ha : D.Below D.n a) (hne : a ≠ 0) : D.Bounds a := by
  obtain ⟨k,hk⟩ := complete a hne
  exact D.character_bounds hh complete k (D.lower_top hk ha) hk

theorem mark_pair_bounds (hh : D.Distinct) (complete : D.Coordinates)
    {i l : J} (h : D.ht l < D.ht i) : D.Bounds (D.mark i + D.mark l) := by
  apply D.all_bounds hh complete (D.below_add (D.mark_below i) (D.mark_below l))
  intro e
  have he := hh.inj (add_right_cancel (e.trans (double_zero _).symm))
  exact h.ne (congrArg D.ht he.symm)

theorem mark_value_bounds (hh : D.Distinct) (complete : D.Coordinates)
    (i l : J) (d : Bool) : D.Bounds (D.mark i+D.value l d) :=
  D.all_bounds hh complete (D.below_add (D.mark_below i) (D.value_below l d))
    (D.translate_ne (hh.sep i) l d)

theorem mark_upper (hh : D.Distinct) (complete : D.Coordinates) (i : J) :
    D.c (D.mark i) ≤ eta :=
  (D.weak (D.all_bounds hh complete (D.mark_below i) (hh.nz i))).2

theorem mark_value_not_self (hh : D.Distinct) {i k : J} (h : D.ht k < D.ht i)
    (b d : Bool) : D.mark i + D.value k b ≠ D.value k d := by
  intro he
  have ho : D.mark i = D.value k d + D.value k b := by
    rw [← he,add_assoc,double_zero,add_zero]
  by_cases hbd : b = d
  · rw [hbd,double_zero] at ho
    exact hh.nz i ho
  · have e : b = !d := by cases b <;> cases d <;> simp_all
    rw [e,D.partner] at ho
    exact h.ne (congrArg D.ht (hh.inj ho).symm)

theorem repr_pair {k l : J} (h : D.ht k ≠ D.ht l) (b d : Bool) :
    D.Represented (D.value k b + D.value l d) := by
  rcases h.lt_or_gt with h|h
  · exact ⟨l,k,d,b,h,add_comm _ _⟩
  · exact ⟨k,l,b,d,h,rfl⟩

theorem pair_nonslot (hh : D.Distinct) {k l : J} (h : D.ht k < D.ht l)
    (b d : Bool) : D.Nonslot (D.value l d + D.value k b) := by
  intro i e he
  have ht := D.repr_top d b h (a := D.value l d + D.value k b) rfl
  have hr := D.top i e
  rw [← he] at hr
  obtain rfl := D.inj (D.unique_top ht hr)
  have hv : D.value k b = D.value l d + D.value l e := by
    rw [← he,← add_assoc,double_zero,zero_add]
  by_cases hde : d = e
  · rw [hde,double_zero] at hv
    have hz := (D.top k b).2
    rw [hv,map_zero] at hz
    exact zero_ne_one hz
  · have e' : e = !d := by cases e <;> cases d <;> simp_all
    rw [e',D.partner] at hv
    exact hh.sep l k b hv.symm

theorem pair_nonneg (hh : D.Distinct) (complete : D.Coordinates)
    {k l : J} (h : D.ht k ≠ D.ht l) (b d : Bool) : 0 ≤ D.c (D.value k b+D.value l d) := by
  have hrep := D.repr_pair h b d
  rcases h.lt_or_gt with h|h
  · rw [add_comm] at hrep ⊢
    exact (D.character_bounds hh complete _ (D.bound l) (D.repr_top d b h rfl)).rep
      (D.pair_nonslot hh h b d) hrep |>.1
  · exact (D.character_bounds hh complete _ (D.bound k) (D.repr_top b d h rfl)).rep
      (D.pair_nonslot hh h d b) hrep |>.1

theorem partner_or_rep (hh : D.Distinct) {i k l : J} (h : D.ht l < D.ht i)
    {b d : Bool} (he : D.mark i+D.value l d = D.value k b) :
    D.ht k ≠ D.ht l ∧ D.Represented (D.mark i) := by
  have hne : D.ht k ≠ D.ht l := by
    intro eq
    obtain rfl := D.inj eq
    exact D.mark_value_not_self hh h d b he
  refine ⟨hne,?_⟩
  have ht : D.mark i = D.value k b+D.value l d := by
    rw [← he,add_assoc,double_zero,add_zero]
  rw [ht]
  exact D.repr_pair hne b d

theorem c_aux_high (hh : D.Distinct) (complete : D.Coordinates)
    {k : J} {a : A} (ht : D.Top (D.ht k) a) (b : Bool)
    (hp : 0 ≤ D.c (a+D.value k b)) : D.c a ≤ q*highQ/2 := by
  have h₁ : -highQ ≤ D.c (a+D.value k (!b)) := by
    by_cases h : a+D.value k (!b) = 0
    · rw [h,c,D.coeff_zero]
      norm_num [highQ,q,lowQ,eta]
    · exact (D.weak (D.all_bounds hh complete
        (fun t hit => D.translate k ht (!b) t ((D.bound k).le.trans hit)) h)).1
  have e : D.c a = -(D.bias k)/2 * (D.c (a+D.value k b)+D.c (a+D.value k (!b))) :=
    D.coeff_step' D.bias k ht b
  rw [e]
  rcases D.bias_cases k with hz|hz <;> rw [hz] <;>
    norm_num [highQ,q,sig,lowQ,eta] at h₁ ⊢ <;> linarith only [h₁,hp]

theorem high_pair_sum (hh : D.Distinct) (complete : D.Coordinates)
    (i l : J) (d : Bool) (hlt : D.ht l < D.ht i) {m : ℕ} (hm : D.Top m (D.mark i))
    (hl : D.ht l ≤ m) (hZ : D.Nonslot (D.mark i+D.value l (!d)))
    (hd : D.Nonslot (D.mark i+D.value l d))
    (hH : D.Represented (D.mark i)) (hD : D.Represented (D.mark i+D.value l d)) :
    D.c (D.mark i)+D.c (D.mark i+D.mark l) ≤ q*highQ := by
  have hlm : D.ht l < m := by
    rcases hl.eq_or_lt with eq|lt
    · have ht : D.Top (D.ht l) (D.mark i) := eq.symm ▸ hm
      obtain ⟨b,k,c,he⟩ := (D.represented_iff ht).mp hH
      by_cases hb : b = d
      · exact (hd k c (hb ▸ he)).elim
      · have e : b = !d := by cases b <;> cases d <;> simp_all
        exact (hZ k c (e ▸ he)).elim
    · exact lt
  obtain ⟨k,t,b,e,hkt,he⟩ := hD
  have hT : D.Top m (D.mark i+D.value l d) := by
    refine ⟨D.below_add hm.1 (fun u hu => (D.top l d).1 u (by omega)),?_⟩
    rw [map_add,hm.2,(D.top l d).1 m hlm,add_zero]
  obtain rfl := D.unique_top hT (D.repr_top b e hkt he)
  have eq : D.mark i+D.value k b = D.value t e+D.value l d := by
    have hs := congrArg (fun y => y + D.value l d + D.value k b) he
    rwa [add_assoc (D.mark i),double_zero,add_zero,add_right_comm _ (D.value l d),
      add_right_comm (D.value k b),double_zero,zero_add] at hs
  have eq' : D.mark i+D.mark l+D.value k b = D.value t e+D.value l (!d) := by
    rw [add_right_comm,eq,add_assoc,D.mark_partner]
  have h' : D.Top (D.ht k) (D.mark i+D.mark l) := by
    refine ⟨D.below_add hm.1 (fun u hu => D.mark_lower l u (by omega)),?_⟩
    rw [map_add,hm.2,D.mark_lower l _ hlm.le,add_zero]
  by_cases h : D.ht t = D.ht l
  · obtain rfl := D.inj h
    have hzero (a : A) (he : a + D.value k b = 0) : a = D.value k b :=
      add_right_cancel (he.trans (double_zero _).symm)
    have hb := (D.slot_character_bounds hh complete k b).2
    have hu : eta ≤ q*highQ := by norm_num [eta,q,highQ,lowQ]
    by_cases hed : e = d
    · rw [hed,double_zero] at eq
      exact (hh.sep i k b (hzero _ eq)).elim
    · have hne : e = !d := by cases e <;> cases d <;> simp_all
      rw [hne,double_zero] at eq'
      rw [hzero _ eq']
      have hs : 0 < sig := by norm_num [sig]
      linarith only [hb,hu,hs,D.mark_upper hh complete i]
  · have h1 := D.c_aux_high hh complete hm b (by rw [eq]; exact D.pair_nonneg hh complete h e d)
    have h2 := D.c_aux_high hh complete h' b (by rw [eq']; exact D.pair_nonneg hh complete h e (!d))
    linarith only [h1,h2]

theorem X_nonslot (hh : D.Distinct) (complete : D.Coordinates)
    (i l : J) (d : Bool) (hlt : D.ht l < D.ht i) {m : ℕ} (hm : D.Top m (D.mark i))
    (hl : D.ht l ≤ m) (hZ : D.Nonslot (D.mark i+D.value l (!d)))
    (hd : D.Nonslot (D.mark i+D.value l d)) : D.X i l d ≤ 4*b₁-1 := by
  have hs := (D.weak_ns (D.mark_value_bounds hh complete i l (!d)) hZ).1
  have ht := (D.weak (D.mark_pair_bounds hh complete hlt)).2
  have hi := D.mark_upper hh complete i
  have hu := D.mark_upper hh complete l
  have hw := D.mark_value_bounds hh complete i l d
  have hv := (D.weak_ns hw hd).2
  rw [X]
  by_cases hH : D.Represented (D.mark i)
  · rw [show D.bias i = sig from ite_eq_left hH]
    by_cases hD : D.Represented (D.mark i+D.value l d)
    · have hf := D.high_pair_sum hh complete i l d hlt hm hl hZ hd hH hD
      norm_num [highQ,lowQ,u,q,sig,eta,b₁] at hf hu hs hv ⊢
      linarith only [hf,hu,hs,hv]
    · have hf := (hw.unrep hd hD).2
      norm_num [lowQ,u,q,sig,eta,b₁] at hf hu hs hi ht ⊢
      linarith only [hf,hu,hs,hi,ht]
  · rw [show D.bias i = q from ite_eq_right hH]
    have hf := (D.mark_bounds hh complete i).2
    rw [capL,ite_eq_right hH] at hf
    norm_num [lowQ,u,q,eta,b₁] at hf hu hs hv ht ⊢
    linarith only [hf,hu,hs,hv,ht]

theorem Z_rel (i l n : J) (d c : Bool)
    (he : D.mark i + D.value l (!d) = D.value n c) :
    D.mark i = D.value n c + D.value l (!d) ∧
    D.mark i + D.mark l = D.value n c + D.value l d ∧
    D.mark i + D.value l d = D.value n c + D.mark l := by
  rw [← he]
  constructor
  · rw [add_assoc,double_zero,add_zero]
  constructor
  · rw [add_assoc,add_comm (D.value l (!d)),D.partner]
  · rw [add_assoc,D.mark_partner,Bool.not_not]

theorem X_Z_low (hh : D.Distinct) (complete : D.Coordinates)
    (i l n : J) (d c : Bool) (hlt : D.ht l < D.ht i) (hn : D.ht n < D.ht l)
    (hd : D.Nonslot (D.mark i+D.value l d))
    (he : D.mark i + D.value l (!d) = D.value n c) : D.X i l d ≤ 4*b₁-1 := by
  have hri := (D.partner_or_rep hh hlt he).2
  have hz : D.bias i = sig := ite_eq_left hri
  obtain ⟨e₁,e₂,e₃⟩ := D.Z_rel i l n d c he
  have hb : D.Below (D.ht l) (D.value n c) := fun t h => (D.top n c).1 t (hn.trans_le h)
  have hf : D.X i l d = D.c (D.mark l) + (sig-D.bias l)*D.c (D.mark i+D.value l d)
      - (sig+D.bias l)*D.c (D.value n c) := by
    rw [X,hz,he,e₂,e₃,e₁,add_comm (D.value n c) (D.value l (!d)),
      add_comm (D.value n c) (D.value l d),D.c_slot_plus l (!d) hb,D.c_slot_plus l d hb]
    ring
  have ha := (D.mark_bounds hh complete l).2
  have hc := (D.weak_ns (D.mark_value_bounds hh complete i l d) hd).1
  have hu := (neg_le_neg (D.cap_le n)).trans (D.slot_character_bounds hh complete n c).1
  rw [hf]
  by_cases hr : D.Represented (D.mark l) <;>
    simp only [bias,capL,hr,↓reduceIte] at ha ⊢ <;>
    norm_num [b₁,q,sig,u,lowQ,highQ,eta] at ha hc hu ⊢ <;>
    linarith only [ha,hc,hu]

def negCap (n : J) := if D.Represented (D.mark n) then highQ else u

theorem mark_value_lower (hh : D.Distinct) (complete : D.Coordinates)
    {n l : J} (hn : D.ht l < D.ht n) (d : Bool) :
    -D.negCap n ≤ D.c (D.mark n+D.value l d) := by
  have hb := D.mark_value_bounds hh complete n l d
  unfold negCap
  split
  · exact (D.weak hb).1
  next hr =>
    have hs : D.Nonslot (D.mark n+D.value l d) :=
      fun _ _ he => hr (D.partner_or_rep hh hn he).2
    exact (D.weak_ns hb hs).1

theorem lower_when_slot (hh : D.Distinct) (complete : D.Coordinates)
    {n l k : J} (hn : D.ht l < D.ht n) (d b : Bool)
    (he : D.mark n+D.mark l = D.value k b) :
    0 ≤ D.c (D.mark n+D.value l d) := by
  have hk : D.ht k ≠ D.ht l := by
    intro eq
    obtain rfl := D.inj eq
    have hs : D.mark n = D.value k (!b) := by
      rw [← D.mark_partner,← he,add_assoc,double_zero,add_zero]
    exact hh.sep n k (!b) hs
  rw [show D.mark n+D.value l d = D.value k b+D.value l (!d) by
    rw [← he,add_assoc,add_comm (D.mark l),D.mark_partner,Bool.not_not]]
  exact D.pair_nonneg hh complete hk b (!d)

theorem X_Z_high (hh : D.Distinct) (complete : D.Coordinates)
    (i l n : J) (d c : Bool) (hlt : D.ht l < D.ht i) (hn : D.ht l < D.ht n)
    (he : D.mark i + D.value l (!d) = D.value n c) : D.X i l d ≤ 4*b₁-1 := by
  have hri := (D.partner_or_rep hh hlt he).2
  have hz : D.bias i = sig := ite_eq_left hri
  obtain ⟨e₁,e₂,e₃⟩ := D.Z_rel i l n d c he
  have hb (b : Bool) : D.Below (D.ht n) (D.value l b) :=
    fun t h => (D.top l b).1 t (hn.trans_le h)
  have hm : D.Below (D.ht n) (D.mark l) :=
    fun t h => D.mark_lower l t (hn.le.trans h)
  have hf : D.X i l d =
      D.bias n*(-D.c (D.value l d) - (D.c (D.mark n+D.value l d)+
        D.c (D.mark n+D.value l (!d)))/2) +
      (1-sig*D.bias n/2)*D.c (D.mark l) -
      sig*D.bias n * D.c (D.mark n+D.mark l)/2 - sig*D.c (D.value n c) := by
    rw [X,hz,he,e₂,e₃,e₁,D.c_slot_plus n c (hb (!d)),D.c_slot_plus n c (hb d),
      D.c_slot_plus n c hm,D.c_slot_swap l d,add_comm (D.value l d) (D.mark n),
      add_comm (D.value l (!d)) (D.mark n),add_comm (D.mark l) (D.mark n)]
    ring
  have ha := (D.mark_bounds hh complete l).2
  have hs := (D.slot_character_bounds hh complete l d).1
  have hu := (D.slot_character_bounds hh complete n c).1
  have hc := D.mark_pair_bounds hh complete hn
  rw [hf]
  by_cases hns : D.Nonslot (D.mark n+D.mark l)
  · have hk := (D.weak_ns hc hns).1
    have h₁ := D.mark_value_lower hh complete hn d
    have h₂ := D.mark_value_lower hh complete hn (!d)
    by_cases hr : D.Represented (D.mark l) <;> by_cases ht : D.Represented (D.mark n) <;>
      simp only [cap,negCap,bias,capL,hr,ht,↓reduceIte] at ha hs hu h₁ h₂ ⊢ <;>
      norm_num [b₁,q,sig,u,lowQ,highQ,highS,eta] at ha hs hu h₁ h₂ hk ⊢ <;>
      linarith only [ha,hs,hu,h₁,h₂,hk]
  · unfold Nonslot at hns
    push Not at hns
    obtain ⟨k,b,h⟩ := hns
    have hk := (D.weak hc).1
    have h₁ := D.lower_when_slot hh complete hn d b h
    have h₂ := D.lower_when_slot hh complete hn (!d) b h
    by_cases hr : D.Represented (D.mark l) <;> by_cases ht : D.Represented (D.mark n) <;>
      simp only [cap,bias,capL,hr,ht,↓reduceIte] at ha hs hu ⊢ <;>
      norm_num [b₁,q,sig,u,lowQ,highQ,highS,eta] at ha hs hu hk ⊢ <;>
      linarith only [ha,hs,hu,h₁,h₂,hk]

theorem X_high (hh : D.Distinct) (complete : D.Coordinates)
    (i l : J) (d : Bool) (hlt : D.ht l < D.ht i) {m : ℕ} (hm : D.Top m (D.mark i))
    (hl : D.ht l ≤ m) (hd : D.Nonslot (D.mark i+D.value l d)) : D.X i l d ≤ 4*b₁-1 := by
  by_cases h : D.Nonslot (D.mark i+D.value l (!d))
  · exact D.X_nonslot hh complete i l d hlt hm hl h hd
  · unfold Nonslot at h
    push Not at h
    obtain ⟨n,c,he⟩ := h
    rcases (D.partner_or_rep hh hlt he).1.lt_or_gt with hn|hn
    · exact D.X_Z_low hh complete i l n d c hlt hn hd he
    · exact D.X_Z_high hh complete i l n d c hlt hn he
end Upper

end System
end Reservations.Selection
