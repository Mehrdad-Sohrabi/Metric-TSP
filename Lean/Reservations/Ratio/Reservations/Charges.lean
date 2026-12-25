import Reservations.Early

/-!
# Primitive charges for the remaining local events

A mixed four-cut needs half a unit, and a two-pair five-cut one full unit,
when its singleton is positive in C. A three-slot representation needs one
unit only on the even-sign active triple. The conditional expectations
below use just the independent mask and orientation source.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1200000
variable {I J A : Type} [AddCommGroup A] [Module F A]
namespace System
variable (D : System I J A) [Fintype J]

def singleCharge (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  miss (D.value i b) x * miss (D.mark i) x * ind (s i = b)

def evenSigns (i k l : J) (b d e : Bool) (s : J → Bool) : Prop :=
  Even (pop (decide (s i = b))+pop (decide (s k = d))+pop (decide (s l = e)))

def tripleCharge (i k l : J) (b d e : Bool) (x : Mask A) (s : J → Bool) :=
  miss (D.mark i) x*miss (D.mark k) x*miss (D.mark l) x*
    ind (evenSigns i k l b d e s)

omit [Fintype J] in
theorem single_early {i j : J} (h : D.ht i < D.ht j) (b : Bool) :
    D.early j (D.singleCharge i b) := by
  constructor
  · intro s k hk x
    simp only [singleCharge,miss,LinearMap.add_apply,(D.top i b).1 k (by omega),
      D.mark_lower i k (by omega),add_zero]
  · intro x s
    have he : i ≠ j := fun e => h.ne (congrArg D.ht e)
    simp [singleCharge,flip,he]

omit [Fintype J] in
theorem triple_early {i k l j : J}
    (hi : D.ht i < D.ht j) (hk : D.ht k < D.ht j) (hl : D.ht l < D.ht j)
    (b d e : Bool) : D.early j (D.tripleCharge i k l b d e) := by
  constructor
  · intro s t ht x
    simp only [tripleCharge,miss,LinearMap.add_apply,D.mark_lower i t (by omega),
      D.mark_lower k t (by omega),D.mark_lower l t (by omega),add_zero]
  · intro x s
    have ei : i ≠ j := fun e => hi.ne (congrArg D.ht e)
    have ek : k ≠ j := fun e => hk.ne (congrArg D.ht e)
    have el : l ≠ j := fun e => hl.ne (congrArg D.ht e)
    simp [tripleCharge,evenSigns,flip,ei,ek,el]

omit [Fintype J] in
theorem disjoint_char (complete : D.Coordinates) {a b c : A}
    (ha : D.Below D.n a) (hb : D.Below D.n b) (hc : D.Below D.n c)
    (h₁ : a ≠ 0) (h₂ : b ≠ 0) (h₃ : c ≠ 0)
    (h₄ : a ≠ b) (h₅ : a ≠ c) (h₆ : b ≠ c) (h₇ : a ≠ b+c) :
    D.E 0 (fun x => miss a x*miss b x*miss c x) = 1/8 := by
  have eq (x : Mask A) : miss a x*miss b x*miss c x =
      (1+char a x+char b x+char c x+char (a+b) x+char (a+c) x+char (b+c) x+
        char (a+(b+c)) x)/8 := by
    simp only [miss_char,char_add]
    ring
  have no {v w : A} (h : v ≠ w) : v+w ≠ 0 :=
    fun e => h (add_right_cancel (e.trans (double_zero _).symm))
  have p (a : A) (h : D.Below D.n a) (h' : a ≠ 0) : D.E 0 (char a) = 0 :=
    D.fair_nonzero complete h h'
  rw [funext eq]
  simp only [D.E_div,D.E_add,D.E_const,p a ha h₁,p b hb h₂,p c hc h₃,
    p _ (D.below_add ha hb) (no h₄),p _ (D.below_add ha hc) (no h₅),
    p _ (D.below_add hb hc) (no h₆),p _ (D.below_add ha (D.below_add hb hc)) (no h₇),add_zero]

theorem single_mean (hh : D.Distinct) (g : D.Regular) {j i : J}
    (h : D.ht i < D.ht j) (b : Bool) : D.chargeMean j (D.singleCharge i b) = 1/8 := by
  have h₃ : D.mark j ≠ D.mark i := fun e => h.ne (congrArg D.ht (hh.inj e).symm)
  have hx : D.mark j ≠ D.value i b+D.mark i := by
    rw [D.mark_partner]; exact hh.sep j i _
  have he := D.disjoint_char g.complete (D.mark_below j) (D.value_below i b)
    (D.mark_below i) (hh.nz j) (D.slot_ne _ _) (hh.nz i)
    (hh.sep j i b) h₃ (hh.sep i i b).symm hx
  have eq (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x * D.singleCharge i b x s =
      (miss (D.mark j) x*miss (D.value i b) x*miss (D.mark i) x)*ind (s i=b) := by
    unfold singleCharge
    ring
  simp only [chargeMean,eq]
  rw [D.coin_half i (fun x => miss (D.mark j) x*miss (D.value i b) x*miss (D.mark i) x) b,he]
  norm_num

theorem parity_half (i k l : J) (b d e : Bool) (hik : k ≠ i) (hil : l ≠ i)
    (f : Mask A → ℝ) :
    D.mean (fun x s => f x*ind (evenSigns i k l b d e s)) = D.E 0 f/2 := by
  apply D.mean_half i f (evenSigns i k l b d e)
  intro s
  have hk : flip i s k = s k := by simp [flip,hik]
  have hl : flip i s l = s l := by simp [flip,hil]
  have hi : flip i s i = !(s i) := by simp [flip]
  unfold evenSigns
  rw [hk,hl,hi]
  have opp : pop (decide (s i = b))+pop (decide ((!s i) = b)) = 1 := by
    cases b <;> cases hs : s i <;> simp [pop]
  unfold ind
  split_ifs <;> norm_num
  all_goals rename_i h₁ h₂
  all_goals simp only [Nat.even_iff] at h₁ h₂
  all_goals omega

theorem triple_mean (hh : D.Distinct) (g : D.Regular)
    (j i k l : J) (b d e : Bool) (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht i)
    (hne : k ≠ l) (ht : D.Top (D.ht i) (D.mark j)) :
    D.chargeMean j (D.tripleCharge i k l b d e) =
        if D.mark i = D.mark k+D.mark l then 1/8 else 1/16 := by
  have hki := fun he : k = i => hk.ne (congrArg D.ht he)
  have hli := fun he : l = i => hl.ne (congrArg D.ht he)
  let H := fun x => miss (D.mark i) x * miss (D.mark k) x * miss (D.mark l) x
  have h₀ : D.Earlier (D.ht i) H := by
    intro m hm x
    simp only [H,miss,LinearMap.add_apply,D.mark_lower i m hm,
      D.mark_lower k m (by omega),D.mark_lower l m (by omega),add_zero]
  have he (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x * D.tripleCharge i k l b d e x s =
      (miss (D.mark j) x*H x)*ind (evenSigns i k l b d e s) := by
    unfold tripleCharge H
    ring
  simp only [chargeMean,he]
  rw [D.parity_half i k l b d e hki hli (fun x => miss (D.mark j) x*H x),
    D.fair_draw ht (D.bound i) h₀]
  split
  next heq =>
    have ht' (x : Mask A) : H x = miss (D.mark k) x*miss (D.mark l) x := by
      by_cases h₁ : x (D.mark k) = 0 <;> by_cases h₂ : x (D.mark l) = 0 <;>
        simp [H,heq,miss,ind,h₁,h₂]
    rw [funext ht',D.fair_two hh g.complete hne]
    norm_num
  next hno =>
    have hp : D.E 0 H = 1/8 :=
      D.disjoint_char g.complete (D.mark_below i) (D.mark_below k) (D.mark_below l)
        (hh.nz i) (hh.nz k) (hh.nz l) (hh.inj.ne (Ne.symm hki)) (hh.inj.ne (Ne.symm hli))
        (hh.inj.ne hne) hno
    rw [hp]; norm_num

section Payments
omit [Fintype J]

variable {q : J → Draw J A} {u : I → ℝ} {w : J → Bool → ℝ}
    {x : Mask A} {s : J → Bool}

theorem positive_active (hh : D.Distinct) {i : J} {b : Bool}
    (hp : D.preferred x s (D.value i b) = true)
    (hsmall : D.tariff u w (negative q) x s (D.value i b) < 1)
    (hx : x (D.value i b) = 0) :
    D.singleCharge i b x s = 1 := by
  have hm : x (D.mark i) = 0 := by
    by_contra h
    rw [D.pay_slot hh,ite_eq_right h,ite_eq_left hx,payA] at hsmall
    split at hsmall <;> linarith
  have hb := ((D.prefer_slot hh x s i b).mp hp).resolve_left (not_not.mpr hm)
  simp [singleCharge,miss,ind,hx,hm,hb]

theorem active_only (hh : D.Distinct) {i : J} {b : Bool}
    (ht : D.tariff u w (negative q) x s (D.value i b) < 1) :
    x (D.mark i) = 0 := by
  by_contra h
  rw [D.pay_slot hh,ite_eq_right h] at ht
  unfold payA at ht
  split_ifs at ht <;> linarith

theorem mixed_bound (hh : D.Distinct) {i : J} {b : Bool} {a : A}
    (hq : Bounded (negative q)) (hn : ¬D.slotRow a)
    (he : D.preferred x s (D.value i b) = D.preferred x s a)
    (hx : x (D.value i b + a) = 0) :
    2 ≤ (1/2)*D.singleCharge i b x s + D.tariff u w (negative q) x s (D.value i b)
      + D.tariff u w (negative q) x s a := by
  have hu := (D.tariff_range (u := u) (w := w) hq x s (D.value i b)).1
  have hv := D.tariff_not_slot (u := u) (w := w) (f := negative q) x s hn
  have hc : 0 ≤ D.singleCharge i b x s :=
    mul_nonneg (mul_nonneg (miss_bounds _ _).1 (miss_bounds _ _).1) (ind_nonneg _)
  by_cases h : D.tariff u w (negative q) x s (D.value i b) < 1
  · by_cases hx' : x a = 0
    · have hx'' : x (D.value i b) = 0 := by rw [map_add,hx',add_zero] at hx; exact hx
      rw [D.positive_active hh (he.trans (D.prefer_not_slot x s hn)) h hx'']
      linarith only [hu,hv]
    · have heq : D.tariff u w (negative q) x s a = 2 := by
        rw [tariff,D.by_other _ _ hn]
        simp [hx']
      rw [heq]
      linarith only [hu,hc]
  · linarith only [hc,h,hv]

theorem triple_bound_direct (hh : D.Distinct)
    (hq : Bounded (negative q)) (i k l : J) (b d e : Bool)
    (he : Even (pop (D.preferred x s (D.value i b)) +
      pop (D.preferred x s (D.value k d)) + pop (D.preferred x s (D.value l e)))) :
    1 ≤ D.tripleCharge i k l b d e x s +
        D.tariff u w (negative q) x s (D.value i b) +
        D.tariff u w (negative q) x s (D.value k d) +
        D.tariff u w (negative q) x s (D.value l e) := by
  have hi := (D.tariff_range (u := u) (w := w) hq x s (D.value i b)).1
  have hk := (D.tariff_range (u := u) (w := w) hq x s (D.value k d)).1
  have hl := (D.tariff_range (u := u) (w := w) hq x s (D.value l e)).1
  have ht : 0 ≤ D.tripleCharge i k l b d e x s :=
    mul_nonneg (mul_nonneg (mul_nonneg (miss_bounds _ _).1 (miss_bounds _ _).1)
      (miss_bounds _ _).1) (ind_nonneg _)
  by_contra! hbad
  have hp (n : J) (z : Bool) (hs : D.tariff u w (negative q) x s (D.value n z) < 1) :
      D.preferred x s (D.value n z) = decide (s n = z) := by
    apply Bool.eq_iff_iff.mpr
    simp [D.prefer_slot hh,D.active_only hh hs]
  have h₁ : D.tariff u w (negative q) x s (D.value i b) < 1 := by linarith
  have h₂ : D.tariff u w (negative q) x s (D.value k d) < 1 := by linarith
  have h₃ : D.tariff u w (negative q) x s (D.value l e) < 1 := by linarith
  rw [hp i b h₁,hp k d h₂,hp l e h₃] at he
  have he' : evenSigns i k l b d e s := he
  simp [tripleCharge,miss,ind,he',D.active_only hh h₁,D.active_only hh h₂,D.active_only hh h₃] at hbad
  linarith

end Payments

/-- The concrete event types and the share charged at one owner. -/
inductive Event (J : Type)
| pair (i l : J) (b d : Bool)
| single (i : J) (b : Bool) (share : ℝ)
| triple (i k l : J) (b d e : Bool)

def applicable (j : J) : Event J → Prop
  | .pair i l b d => D.ht l < D.ht i ∧ D.mark j = D.value i b+D.value l d
  | .single i _ a => D.ht i < D.ht j ∧ 0 ≤ a ∧ a ≤ 1
  | .triple i k l b d e => D.ht k < D.ht i ∧ D.ht l < D.ht i ∧ k ≠ l ∧
    D.mark j = D.value i b+(D.value k d+D.value l e)

def charge : Event J → Draw J A
  | .pair i l b d => D.repCharge i l b d
  | .single i b a => fun x s => a*D.singleCharge i b x s
  | .triple i k l b d e => D.tripleCharge i k l b d e

def rate : Event J → ℝ
  | .pair .. => 3/8
  | .single _ _ a => a/8
  | .triple i k l .. => if D.mark i = D.mark k+D.mark l then 1/8 else 1/16

section Basic
omit [Fintype J]

theorem triple_top {j i k l : J} {b d e : Bool} (hk : D.ht k < D.ht i)
    (hl : D.ht l < D.ht i) (he : D.mark j = D.value i b + (D.value k d+D.value l e)) :
    D.Top (D.ht i) (D.mark j) := by
  rw [he]
  exact D.add_lower_top (D.top i b) (D.below_add
    (fun m h => (D.top k d).1 m (hk.trans_le h)) (fun m h => (D.top l e).1 m (hl.trans_le h)))

theorem charge_early {j : J} {e : Event J} (h : D.applicable j e) :
    D.early j (D.charge e) := by
  cases e with
  | pair i l b d => exact D.repCharge_early h.1 h.2
  | single i b a =>
    obtain ⟨he,hf⟩ := D.single_early h.1 b
    refine ⟨fun s k hk x => congrArg (a * ·) (he s k hk x),fun x s => congrArg (a * ·) (hf x s)⟩
  | triple i k l b d e =>
    obtain ⟨hk,hl,_,he⟩ := h
    have hi := D.lower_top (D.triple_top hk hl he) (D.mark_lower j)
    exact D.triple_early hi (hk.trans hi) (hl.trans hi) b d e

theorem product_range {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a*b ∧ a*b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

theorem single_range (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ D.singleCharge i b x s ∧ D.singleCharge i b x s ≤ 1 :=
  product_range (product_range (miss_bounds _ _) (miss_bounds _ _)) ⟨ind_nonneg _,ind_le_one _⟩

theorem charge_range {j : J} {e : Event J} (h : D.applicable j e) (x : Mask A) (s : J → Bool) :
    0 ≤ D.charge e x s ∧ D.charge e x s ≤ 2 := by
  cases e with
  | pair i l b d => exact D.repCharge_range i l b d x s
  | single i b a =>
    have ht := product_range h.2 (D.single_range i b x s)
    exact ⟨ht.1,ht.2.trans (by norm_num)⟩
  | triple i k l b d e =>
    have ht : 0 ≤ D.tripleCharge i k l b d e x s ∧ D.tripleCharge i k l b d e x s ≤ 1 :=
      product_range (product_range (product_range (miss_bounds _ _) (miss_bounds _ _))
        (miss_bounds _ _)) ⟨ind_nonneg _,ind_le_one _⟩
    exact ⟨ht.1,ht.2.trans (by norm_num)⟩

end Basic

theorem rate_exact (hh : D.Distinct) (g : D.Regular)
    {j : J} {e : Event J} (h : D.applicable j e) : D.chargeMean j (D.charge e) = D.rate e := by
  cases e with
  | pair i l b d => exact D.rep_mean hh g h.1 h.2
  | single i b a =>
    rw [charge,D.charge_mul,D.single_mean hh g h.1,rate]
    ring
  | triple i k l b d e =>
    obtain ⟨hk,hl,hne,he⟩ := h
    exact D.triple_mean hh g _ _ _ _ b d e hk hl hne (D.triple_top hk hl he)

abbrev Bills (J : Type) := J → Finset (Event J)

def charges (S : Bills J) (j : J) (x : Mask A) (s : J → Bool) :=
  min 2 (∑ e ∈ S j, D.charge e x s)

def legitimate (S : Bills J) : Prop := ∀ j e, e ∈ S j → D.applicable j e

def takes (S : Bills J) (j i : J) (b : Bool) (t : ℝ) : Prop :=
  t = 0 ∨ Event.single i b t ∈ S j

structure Assignment (S : Bills J) : Prop where
  checked : D.legitimate S
  pairs : ∀ j i l b d, D.ht l < D.ht i → D.mark j = D.value i b+D.value l d →
    Event.pair i l b d ∈ S j
  mixed : ∀ j i b a, D.Ordinary a → ¬D.slotRow a → D.mark j = D.value i b+a →
    ∃ t, 1/2 ≤ t ∧ takes S j i b t
  shared : ∀ j k i b, D.mark j = D.mark k + D.value i b →
    ∃ r t, takes S j i b r ∧ takes S k i b t ∧ 1 ≤ r+t
  triples : ∀ j i k l b d e, D.ht k < D.ht i → D.ht l < D.ht i → k ≠ l →
    D.mark j = D.value i b+(D.value k d+D.value l e) →
    (Event.triple i k l b d e ∈ S j ∨ Event.triple i l k b e d ∈ S j)

variable {S : Bills J}

omit [Fintype J] in
theorem charges_early (hs : D.legitimate S) (j : J) : D.early j (D.charges S j) := by
  constructor
  · intro s k hk x
    exact congrArg (min 2) (sum_congr rfl fun e he => (D.charge_early (hs j e he)).1 s k hk x)
  · intro x s
    exact congrArg (min 2) (sum_congr rfl fun e he => (D.charge_early (hs j e he)).2 x s)

omit [Fintype J] in
theorem charges_range (hs : D.legitimate S) (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ D.charges S j x s ∧ D.charges S j x s ≤ 2 :=
  ⟨le_min (by norm_num) (sum_nonneg fun e he => (D.charge_range (hs j e he) x s).1),
    min_le_left _ _⟩

omit [Fintype J] in
theorem charges_ge (hs : D.legitimate S) {j : J} {e : Event J} (he : e ∈ S j)
    (x : Mask A) (s : J → Bool) : D.charge e x s ≤ D.charges S j x s :=
  le_min (D.charge_range (hs j e he) x s).2
    (single_le_sum (fun t ht => (D.charge_range (hs j t ht) x s).1) he)

omit [Fintype J] in
theorem covers_single (hs : D.legitimate S) {j i : J} {b : Bool} {t : ℝ} (ha : takes S j i b t)
    (x : Mask A) (s : J → Bool) : t*D.singleCharge i b x s ≤ D.charges S j x s := by
  rcases ha with h|h
  · rw [h,zero_mul]
    exact (D.charges_range hs j x s).1
  · exact D.charges_ge hs h x s

theorem charges_bound (hh : D.Distinct) (g : D.Regular) (hs : D.legitimate S) (j : J) :
    D.chargeMean j (D.charges S j) ≤ ∑ e ∈ S j, D.rate e := by
  have h := D.charge_mono j (a := D.charges S j)
    (b := fun x s => ∑ e ∈ S j, D.charge e x s) (fun x s => min_le_right _ _)
  rw [D.charge_sum] at h
  exact h.trans_eq (sum_congr rfl fun e he => D.rate_exact hh g (hs j e he))

section Fund
omit [Fintype J]

variable (u : I → ℝ) (w : J → Bool → ℝ) (x : Mask A) (s : J → Bool)

def contribution (S : Bills J) := D.tariff u w (negative (D.charges S)) x s

theorem contribution_nonneg (hs : D.Assignment S) (a : A) :
    0 ≤ D.contribution u w x s S a :=
  (D.tariff_range (neg_bound (D.charges_range hs.checked)) x s a).1

theorem four_rep (hh : D.Distinct) (hs : D.Assignment S)
    (j i k : J) (b d : Bool) (hlt : D.ht k < D.ht i) (hm : x (D.mark j) = 0)
    (he : D.value i b+D.value k d = D.mark j)
    (hp : D.preferred x s (D.value i b) = D.preferred x s (D.value k d)) :
    2 ≤ D.charges S j x s+D.contribution u w x s S (D.value i b) +
      D.contribution u w x s S (D.value k d) := by
  have hcharge : D.repCharge i k b d x s ≤ D.charges S j x s :=
    D.charges_ge hs.checked (hs.pairs j i k b d hlt he.symm) x s
  exact (D.rep_protect hh u w (neg_bound (D.charges_range hs.checked)) x s i k b d
    (by rw [he,hm]) hp).trans (add_le_add (add_le_add hcharge le_rfl) le_rfl)

theorem four_other (hh : D.Distinct) (hs : D.Assignment S)
    (j i : J) (b : Bool) (a : A) (ha : D.Ordinary a) (hn : ¬ D.slotRow a)
    (hm : x (D.mark j) = 0) (he : D.value i b + a = D.mark j)
    (hp : D.preferred x s (D.value i b) = D.preferred x s a) :
    2 ≤ D.charges S j x s+D.contribution u w x s S (D.value i b) +
      D.contribution u w x s S a := by
  obtain ⟨t,ht,hq⟩ := hs.mixed j i b a ha hn he.symm
  have hcharge := (mul_le_mul_of_nonneg_right ht (D.single_range i b x s).1).trans
    (D.covers_single hs.checked hq x s)
  have h := D.mixed_bound (u := u) (w := w) hh (neg_bound (D.charges_range hs.checked)) hn hp
    (by rw [he,hm])
  exact h.trans (add_le_add (add_le_add hcharge le_rfl) le_rfl)

theorem charged_four (hh : D.Distinct) (hs : D.Assignment S)
    (j : J) (a b : A) (hm : x (D.mark j) = 0) (ha : D.Ordinary a) (hb : D.Ordinary b)
    (hne : a ≠ b) (he : a+b = D.mark j)
    (hp : a ≠ D.value j true) (hv : a ≠ D.value j false)
    (hpref : D.preferred x s a = D.preferred x s b) :
    2 ≤ D.charges S j x s+D.contribution u w x s S a+D.contribution u w x s S b := by
  by_cases h : D.slotRow a
  · obtain ⟨i,c,rfl⟩ := h
    by_cases h' : D.slotRow b
    · obtain ⟨k,d,rfl⟩ := h'
      rcases lt_trichotomy (D.ht k) (D.ht i) with hlt|eq|hlt
      · exact D.four_rep u w x s hh hs j i k c d hlt hm he hpref
      · have hi : k = i := D.inj eq
        subst k
        have hcd : d = !c := by
          cases c <;> cases d <;> first | rfl | exact (hne rfl).elim
        rw [hcd,D.partner] at he
        have e := hh.inj he
        subst i
        cases c
        · exact (hv rfl).elim
        · exact (hp rfl).elim
      · rw [add_right_comm]
        exact D.four_rep u w x s hh hs j k i d c hlt hm ((add_comm _ _).trans he) hpref.symm
    · exact D.four_other u w x s hh hs j i c b hb h' hm he hpref
  · by_cases h' : D.slotRow b
    · obtain ⟨i,c,rfl⟩ := h'
      rw [add_right_comm]
      exact D.four_other u w x s hh hs j i c a ha h hm ((add_comm _ _).trans he) hpref.symm
    · have h₁ : 3/2 ≤ D.contribution u w x s S a := D.tariff_not_slot x s h
      have h₂ : 3/2 ≤ D.contribution u w x s S b := D.tariff_not_slot x s h'
      linarith only [h₁,h₂,(D.charges_range hs.checked j x s).1]

theorem preferred_bit (hh : D.Distinct) {k : J} (b : Bool) (h : x (D.mark k) = 0) :
    D.preferred x s (D.value k b) = decide (s k=b) := by
  apply Bool.eq_iff_iff.mpr
  simp [D.prefer_slot hh,h]

theorem charged_shared (hh : D.Distinct) (hs : D.Assignment S)
    (j k i : J) (b d e : Bool) (hm : x (D.mark j) = 0)
    (hne : D.value k b ≠ D.value k d)
    (he : D.value k b + (D.value k d+D.value i e) = D.mark j)
    (hp : Even (pop (D.preferred x s (D.value k b)) +
      pop (D.preferred x s (D.value k d)) + pop (D.preferred x s (D.value i e)))) :
    1 ≤ D.charges S j x s+D.contribution u w x s S (D.value k b)+
      D.contribution u w x s S (D.value k d)+D.contribution u w x s S (D.value i e) := by
  have hd : d = !b := by cases b <;> cases d <;> first | rfl | exact (hne rfl).elim
  subst d
  rw [← add_assoc,D.partner] at he
  obtain ⟨r,t,hr,ht,hst⟩ := hs.shared j k i e he.symm
  have hj := (D.charges_range hs.checked j x s).1
  have h₁ := D.contribution_nonneg u w x s hs (D.value k b)
  have h₂ := D.contribution_nonneg u w x s hs (D.value k (!b))
  have h₃ := D.contribution_nonneg u w x s hs (D.value i e)
  by_contra! bad
  have hk : x (D.mark k) = 0 := D.active_only hh
      (u := u) (w := w) (q := D.charges S) (s := s) (b := b)
      (show D.contribution u w x s S (D.value k b) < 1 by linarith)
  have hact : x (D.value i e) = 0 := by
    rw [← he,map_add,hk,zero_add] at hm
    exact hm
  have pair : pop (D.preferred x s (D.value k b))+
      pop (D.preferred x s (D.value k (!b))) = 1 := by
    rw [D.preferred_bit x s hh b hk,D.preferred_bit x s hh (!b) hk]
    cases b <;> cases h : s k <;> simp [pop]
  rw [pair] at hp
  have hpos : D.preferred x s (D.value i e) = true := by
    cases h : D.preferred x s (D.value i e) <;> simp [h,pop,Nat.even_iff] at hp ⊢
  have hsingle := D.positive_active hh hpos
    (u := u) (w := w) (q := D.charges S)
    (show D.contribution u w x s S (D.value i e) < 1 by linarith) hact
  have hpay : D.contribution u w x s S (D.value k b)+
      D.contribution u w x s S (D.value k (!b)) = D.charges S k x s := by
    unfold contribution; rw [D.pay_slot hh,D.pay_slot hh,ite_eq_left hk,ite_eq_left hk]
    cases b
    · rw [Bool.not_false,add_comm,neg_total]
    · exact neg_total _ _ _ _
  have h₄ := D.covers_single hs.checked hr x s
  have h₅ := D.covers_single hs.checked ht x s
  rw [hsingle,mul_one] at h₄ h₅
  linarith only [hpay,hst,h₃,h₄,h₅,bad]

theorem triple_swap (i k l : J) (b d e : Bool) :
    D.tripleCharge i l k b e d x s = D.tripleCharge i k l b d e x s := by
  unfold tripleCharge evenSigns
  rw [mul_right_comm _ (miss _ _) (miss _ _),add_right_comm]

theorem charged_triple (hh : D.Distinct) (hs : D.Assignment S)
    (j i k l : J) (b d e : Bool) (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht i)
    (hne : k ≠ l) (he : D.value i b + (D.value k d+D.value l e) = D.mark j)
    (hp : Even (pop (D.preferred x s (D.value i b)) +
      pop (D.preferred x s (D.value k d)) + pop (D.preferred x s (D.value l e)))) :
    1 ≤ D.charges S j x s+D.contribution u w x s S (D.value i b)+
      D.contribution u w x s S (D.value k d)+D.contribution u w x s S (D.value l e) := by
  have hcharge : D.tripleCharge i k l b d e x s ≤ D.charges S j x s := by
    rcases hs.triples j i k l b d e hk hl hne he.symm with h|h
    · exact D.charges_ge hs.checked h x s
    · rw [← D.triple_swap x s]
      exact D.charges_ge hs.checked h x s
  have h := D.triple_bound_direct (u := u) (w := w) hh
    (neg_bound (D.charges_range hs.checked)) i k l b d e hp
  exact h.trans (add_le_add (add_le_add (add_le_add hcharge le_rfl) le_rfl) le_rfl)

theorem charged_five (hh : D.Distinct) (hs : D.Assignment S)
    (j : J) (a b c : A) (hm : x (D.mark j) = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (he : a+(b+c) = D.mark j)
    (ha : D.slotRow a) (hb : D.slotRow b) (hc : D.slotRow c)
    (hp : Even (pop (D.preferred x s a)+pop (D.preferred x s b)+pop (D.preferred x s c))) :
    1 ≤ D.charges S j x s + D.contribution u w x s S a +
      D.contribution u w x s S b + D.contribution u w x s S c := by
  obtain ⟨i,y,rfl⟩ := ha
  obtain ⟨k,z,rfl⟩ := hb
  obtain ⟨l,v,rfl⟩ := hc
  have hp₁ : Even (pop (D.preferred x s (D.value k z))+
      pop (D.preferred x s (D.value i y))+pop (D.preferred x s (D.value l v))) := by
    rw [add_comm (pop _) (pop _)]
    exact hp
  have hp₂ : Even (pop (D.preferred x s (D.value l v))+
      pop (D.preferred x s (D.value i y))+pop (D.preferred x s (D.value k z))) := by
    rw [add_assoc,add_comm]
    exact hp
  have h₁ : D.value k z + (D.value i y+D.value l v) = D.mark j := by
    rw [add_left_comm,he]
  have h₂ : D.value l v + (D.value i y + D.value k z) = D.mark j := by
    rw [add_comm,add_assoc,he]
  by_cases hik : i = k
  · subst k
    exact D.charged_shared u w x s hh hs j i l y z v hm hab he hp
  by_cases hil : i = l
  · subst l
    rw [add_right_comm]
    rw [add_comm (D.value k z) (D.value i v)] at he
    rw [add_right_comm] at hp
    exact D.charged_shared u w x s hh hs j i k y v z hm hac he hp
  by_cases hkl : k = l
  · subst l
    rw [add_right_comm] at hp₁
    rw [add_comm (D.value i y) (D.value k v)] at h₁
    have h := D.charged_shared u w x s hh hs j k i z v y hm hbc h₁ hp₁
    linarith only [h]
  rcases (D.inj.ne hik).lt_or_gt with h|h
  · rcases (D.inj.ne hkl).lt_or_gt with h'|h'
    · have h₀ := D.charged_triple u w x s hh hs j l i k v y z (h.trans h') h' hik h₂ hp₂
      linarith only [h₀]
    · have h₀ := D.charged_triple u w x s hh hs j k i l z y v h h' hil h₁ hp₁
      linarith only [h₀]
  · rcases (D.inj.ne hil).lt_or_gt with h'|h'
    · have h₀ := D.charged_triple u w x s hh hs j l i k v y z h' (h.trans h') hik h₂ hp₂
      linarith only [h₀]
    · exact D.charged_triple u w x s hh hs j i k l y z v h h' hkl he hp

theorem bills_funded (hh : D.Distinct) (hs : D.Assignment S) :
    D.Funded u w (negative (D.charges S)) := by
  refine ⟨neg_bound (D.charges_range hs.checked),?_,?_⟩
  · intro x s j a b hm ha hb hn he hp hv hpr
    rw [neg_total]
    exact D.charged_four u w x s hh hs j a b hm ha hb hn he hp hv hpr
  · intro x s j a b c hm hab hac hbc he ha hb hc hp
    rw [neg_total]
    exact D.charged_five u w x s hh hs j a b c hm hab hac hbc he ha hb hc hp

end Fund

/-- A deterministic certificate for the graph alone. No input objective,
mask, or solution functional appears in this condition. -/
def SparseBills : Prop :=
  ∃ S : Bills J, D.Assignment S ∧ ∀ j, (∑ e ∈ S j, D.rate e) ≤ D.ceiling j

theorem pays_of_bills (hh : D.Distinct) (g : D.Regular) (hs : D.Assignment S)
    (hr : ∀ j, (∑ e ∈ S j, D.rate e) ≤ D.ceiling j) : D.Pays (D.charges S) :=
  D.early_pays hh g _ (fun u w => D.bills_funded u w hh hs) (D.charges_early hs.checked)
    (fun j => (D.charges_bound hh g hs.checked j).trans (hr j))

theorem first_of_bills [Fintype I] (hh : D.Distinct) (g : D.Regular)
    (h : D.SparseBills) : D.FirstTarget := by
  obtain ⟨S,hs,hr⟩ := h
  exact D.first_of_charge hh g (D.pays_of_bills hh g hs hr)

end System
end Reservations.Selection
