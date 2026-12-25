import Reservations.Parity

/-!
# The increasing-order selection pass of Section 13

The exception test uses **all** ordinary rows, as in the biased comparison.
The lemmas work before taking any expectations. In particular they prove
the product rule for representations and rule out collapse of doubly
represented rows, with no bipartiteness hypothesis.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A]

/-- The marked owners and their two ordinary rows in a triangular basis.
Only the pivot tests on these ordinary rows are specified. -/
structure System (I J A : Type) [AddCommGroup A] [Module F A] where
  raw : I → A
  p : J → I
  v : J → I
  ht : J → ℕ
  n : ℕ
  test : ℕ → A →ₗ[F] F
  bound : ∀ j, ht j < n
  inj : Function.Injective ht
  first : ∀ j, test (ht j) (raw (p j)) = 1
  second : ∀ j, test (ht j) (raw (v j)) = 1
  later : ∀ j k, ht j < k → test k (raw (p j)) = 0 ∧ test k (raw (v j)) = 0

namespace System
variable (D : System I J A) (x : A →ₗ[F] F) (s : J → Bool)
def slot (j : J) (b : Bool) := if b then D.p j else D.v j
def value (j : J) (b : Bool) := D.raw (D.slot j b)
def mark (j : J) := marked D.raw D.p D.v j
def Below (n : ℕ) (a : A) : Prop := ∀ k, n ≤ k → D.test k a = 0
def Top (n : ℕ) (a : A) : Prop := D.Below (n+1) a ∧ D.test n a = 1

theorem partner (j : J) (b : Bool) :
    D.value j b + D.value j (!b) = D.mark j := by
  cases b <;> simp [value,slot,mark,marked,add_comm]

theorem top (j : J) (b : Bool) : D.Top (D.ht j) (D.value j b) := by
  cases b
  · exact ⟨fun k h => (D.later j k h).2,D.second j⟩
  · exact ⟨fun k h => (D.later j k h).1,D.first j⟩

theorem mark_lower (j : J) : D.Below (D.ht j) (D.mark j) := by
  intro k hk
  unfold mark marked
  rw [map_add]
  rcases hk.eq_or_lt with rfl|h
  · rw [D.first,D.second,double_zero]
  · rw [(D.later j k h).1,(D.later j k h).2,zero_add]

def owner (k : ℕ) : Option J :=
  if h : ∃ j, D.ht j = k then some h.choose else none

theorem owner_eq (k : ℕ) (j : J) : D.owner k = some j ↔ D.ht j = k := by
  unfold owner
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun he => D.inj (h.choose_spec.trans he.symm)⟩
  next h => exact ⟨(fun e => by cases e),fun he => False.elim (h ⟨j,he⟩)⟩

/-- An exception means the mark is already zero or already represented. -/
def Clear (j : J) (P : Finset I) : Prop :=
  D.mark j ∉ pins D.raw P ∧ ∀ i, D.mark j + D.raw i ∉ pins D.raw P

def run : ℕ → Finset I
  | 0 => ∅
  | k+1 =>
    let P := run k
    match D.owner k with
    | none => P
    | some j => if x (D.mark j) = 0 ∧ D.Clear j P then insert (D.slot j (s j)) P else P

def L (k : ℕ) := pins D.raw (D.run x s k)
def Allowed (j : J) := x (D.mark j) = 0 ∧ D.Clear j (D.run x s (D.ht j))

theorem run_step (j : J) :
    D.run x s (D.ht j+1) = if D.Allowed x s j then
      insert (D.slot j (s j)) (D.run x s (D.ht j)) else D.run x s (D.ht j) := by
  rw [run,(D.owner_eq _ _).mpr rfl]
  unfold Allowed
  dsimp only
  split_ifs <;> rfl

theorem run_empty {k : ℕ} (h : D.owner k = none) :
    D.run x s (k+1) = D.run x s k := by rw [run,h]

theorem run_mono : Monotone (D.run x s) := by
  apply monotone_nat_of_le_succ
  intro k
  cases h : D.owner k with
  | none => rw [D.run_empty x s h]
  | some j =>
    obtain rfl := (D.owner_eq k j).mp h
    rw [D.run_step]
    split
    · exact subset_insert _ _
    · exact Subset.rfl

theorem L_mono : Monotone (D.L x s) := by
  intro k m h
  exact Submodule.span_mono (Set.image_mono (D.run_mono x s h))

theorem mem_step (j : J) (a : A) :
    a ∈ D.L x s (D.ht j+1) ↔ a ∈ D.L x s (D.ht j) ∨
      D.Allowed x s j ∧ a + D.value j (s j) ∈ D.L x s (D.ht j) := by
  simp only [L,D.run_step]
  by_cases h : D.Allowed x s j
  · simp only [h,↓reduceIte,true_and,pins,coe_insert,Set.image_insert_eq,
      Submodule.mem_span_insert']
    constructor
    · rintro ⟨b,hb⟩
      rcases binary b with rfl|rfl
      · left; simpa using hb
      · right; simpa [value] using hb
    · rintro (hm|hm)
      · exact ⟨0,by simpa using hm⟩
      · exact ⟨1,by simpa [value] using hm⟩
  · simp [h]

theorem run_lower (k : ℕ) (i : I) (hi : i ∈ D.run x s k) : D.Below k (D.raw i) := by
  induction k with
  | zero => simp [run] at hi
  | succ k ih =>
    cases hk : D.owner k with
    | none =>
      rw [D.run_empty x s hk] at hi
      exact fun t ht => ih hi t (by omega)
    | some j =>
      obtain rfl := (D.owner_eq k j).mp hk
      rw [D.run_step] at hi
      split at hi
      · rcases mem_insert.mp hi with rfl|hi
        · exact (D.top j (s j)).1
        · exact fun t ht => ih hi t (by omega)
      · exact fun t ht => ih hi t (by omega)

theorem lower {k : ℕ} {a : A} (ha : a ∈ D.L x s k) : D.Below k a := by
  intro t ht
  have hs : D.L x s k ≤ LinearMap.ker (D.test t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact D.run_lower x s k i hi t ht
  exact hs ha

theorem stable {k m : ℕ} {a : A} (ha : D.Below k a) (hm : k ≤ m) :
    a ∈ D.L x s m ↔ a ∈ D.L x s k := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    cases hmu : D.owner m with
    | none => simpa only [L,D.run_empty x s hmu] using ih
    | some j =>
      obtain rfl := (D.owner_eq m j).mp hmu
      rw [D.mem_step,ih]
      refine or_iff_left ?_
      rintro ⟨_,hmem⟩
      have bad := D.lower x s hmem _ le_rfl
      rw [map_add,ha _ h,(D.top j (s j)).2,zero_add] at bad
      exact one_ne_zero bad

def Falls (a : A) : Prop := a ∈ D.L x s D.n

theorem entry (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    D.Falls x s a ↔ D.Allowed x s j ∧ a+D.value j (s j) ∈ D.L x s (D.ht j) := by
  unfold Falls
  rw [D.stable x s ha.1 (D.bound j),D.mem_step]
  refine or_iff_right ?_
  intro bad
  exact one_ne_zero (ha.2.symm.trans (D.lower x s bad _ le_rfl))

private theorem other {b c : Bool} (h : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

theorem slot_iff (j : J) (b : Bool) :
    D.Falls x s (D.value j b) ↔ D.Allowed x s j ∧ s j = b := by
  rw [D.entry x s j (D.top j b)]
  by_cases h : s j = b
  · simp [h,double_zero]
  · have e : s j = !b := other h
    rw [show D.value j (s j) = D.value j (!b) by rw [e],D.partner]
    exact ⟨fun he => False.elim (he.1.2.1 he.2), fun he => False.elim (h he.2)⟩

theorem partners_exclusive (j : J) (b : Bool) :
    ¬(D.Falls x s (D.value j b) ∧ D.Falls x s (D.value j (!b))) := by
  simp only [D.slot_iff]
  rintro ⟨⟨_,hb⟩,_,hb'⟩
  rw [hb] at hb'
  cases b <;> contradiction

theorem add_iff (j : J) (b : Bool) {a : A} (ha : D.Below (D.ht j) a) (i : I)
    (hi : a = D.raw i) :
    D.Falls x s (D.value j b+a) ↔ D.Falls x s (D.value j b) ∧ D.Falls x s a := by
  have ht : D.Top (D.ht j) (D.value j b+a) := by
    constructor
    · intro k hk
      rw [map_add,(D.top j b).1 k hk,ha k (by omega),zero_add]
    · rw [map_add,(D.top j b).2,ha _ le_rfl,add_zero]
  rw [D.entry x s j ht,D.slot_iff]
  constructor
  · rintro ⟨hallow,h⟩
    have same : s j = b := by
      by_contra hne
      have e : s j = !b := other hne
      rw [e,add_right_comm,D.partner,hi] at h
      exact hallow.2.2 i h
    rw [same,add_right_comm,double_zero,zero_add] at h
    exact ⟨⟨hallow,same⟩,D.L_mono x s (D.bound j).le h⟩
  · rintro ⟨⟨hallow,same⟩,h⟩
    rw [same,add_right_comm,double_zero,zero_add]
    exact ⟨hallow,(D.stable x s ha (D.bound j).le).mp h⟩

theorem product (j k : J) (b c : Bool) (hlt : D.ht k < D.ht j) :
    D.Falls x s (D.value j b + D.value k c) ↔
      D.Falls x s (D.value j b) ∧ D.Falls x s (D.value k c) :=
  D.add_iff x s j b (fun t ht => (D.top k c).1 t (hlt.trans_le ht)) (D.slot k c) rfl

theorem double_survives {a u v : A} (j : J) (b : Bool) (i k : I)
    (hu : D.Below (D.ht j) u) (hv : D.Below (D.ht j) v)
    (hui : u = D.raw i) (hvk : v = D.raw k)
    (ha : a = D.value j b+u) (ha' : a = D.value j (!b)+v) :
    ¬D.Falls x s a := by
  intro hf
  exact D.partners_exclusive x s j b
    ⟨((D.add_iff x s j b hu i hui).mp (ha ▸ hf)).1,
     ((D.add_iff x s j (!b) hv k hvk).mp (ha' ▸ hf)).1⟩

theorem final_selection : Parity.Selection D.raw D.p D.v x (D.run x s D.n) := by
  intro j hx
  by_cases hc : D.Clear j (D.run x s (D.ht j))
  · have ha : D.Allowed x s j := ⟨hx,hc⟩
    have mem : D.slot j (s j) ∈ D.run x s D.n := by
      apply D.run_mono x s (D.bound j)
      rw [D.run_step,ite_eq_left ha]
      exact mem_insert_self _ _
    unfold slot at mem
    split at mem
    · exact Or.inl mem
    · exact Or.inr (Or.inl mem)
  · right; right
    unfold Clear at hc
    by_cases hz : D.mark j ∈ D.L x s (D.ht j)
    · exact Or.inl (D.L_mono x s (D.bound j).le hz)
    · right
      have h : ¬∀ i, D.mark j + D.raw i ∉ D.L x s (D.ht j) := fun h => hc ⟨hz,h⟩
      push Not at h
      obtain ⟨i,h⟩ := h
      refine ⟨i,?_⟩
      have neg : -D.mark j = D.mark j := neg_eq_of_add_eq_zero_left (double_zero _)
      change D.raw i - D.mark j ∈ D.L x s D.n
      rw [sub_eq_add_neg,neg,add_comm]
      exact D.L_mono x s (D.bound j).le h

theorem actual_score {V E : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    {G : MGraph V E} {edge : E ↪ I} (hg : Cographic G edge D.raw) (w : I ⊕ J → ℝ) :
    ∃ y : A →ₗ[F] F, (∑ t, w t * selectionPrice (D.L x s D.n) x
      (augmented D.raw D.p D.v t)) ≤ score (augmented D.raw D.p D.v) w y :=
  marked_selection_score hg D.p D.v x _ (D.final_selection x s) w

end System
end Reservations.Selection

/-! The fixed-mask averages in the third comparison of Section 13.
Pair the designations differing only at the highest pivot of a row. -/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A]

def flip (j : J) (s : J → Bool) := fun i => if i = j then !(s i) else s i
theorem flip_flip (j : J) (s : J → Bool) : flip j (flip j s) = s := by
  ext i
  by_cases h : i = j <;> simp [flip,h]

def flipEquiv (j : J) : (J → Bool) ≃ (J → Bool) :=
  ⟨flip j,flip j,flip_flip j,flip_flip j⟩

def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [ind,h]

theorem ind_imp {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases h' : P
  · simp [ind,h',h h']
  · simpa [ind,h'] using ind_nonneg Q

namespace System
variable (D : System I J A) (x : A →ₗ[F] F) (s : J → Bool)
theorem agree (k : ℕ) {x' : A →ₗ[F] F} {s' : J → Bool}
    (hx : ∀ j, D.ht j < k → x (D.mark j) = x' (D.mark j))
    (hs : ∀ j, D.ht j < k → s j = s' j) :
    D.run x s k = D.run x' s' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (fun j hj => hx j (by omega)) (fun j hj => hs j (by omega))
    cases hk : D.owner k with
    | none => rw [D.run_empty x s hk,D.run_empty x' s' hk,h]
    | some j =>
      obtain rfl := (D.owner_eq k j).mp hk
      simp only [D.run_step,Allowed,h,hx j (by omega),hs j (by omega)]
      congr 1

theorem flip_run (j : J) :
    D.run x (flip j s) (D.ht j) = D.run x s (D.ht j) := by
  apply D.agree
  · exact fun _ _ => rfl
  · intro k hk
    have ne : k ≠ j := fun h => (lt_irrefl _ (h ▸ hk))
    simp [flip,ne]

theorem flip_allowed (j : J) :
    D.Allowed x (flip j s) j ↔ D.Allowed x s j := by
  simp only [Allowed,D.flip_run]

theorem flip_lower (j : J) {a : A} (ha : D.Below (D.ht j) a) :
    D.Falls x (flip j s) a ↔ D.Falls x s a := by
  unfold Falls
  rw [D.stable x s ha (D.bound j).le,D.stable x (flip j s) ha (D.bound j).le]
  simp only [L,D.flip_run]

theorem translate (j : J) {a : A} (ha : D.Top (D.ht j) a) (b : Bool) :
    D.Below (D.ht j) (a+D.value j b) := by
  intro k hk
  rw [map_add]
  rcases hk.eq_or_lt with rfl|h
  · rw [ha.2,(D.top j b).2,double_zero]
  · rw [ha.1 k h,(D.top j b).1 k h,zero_add]

theorem paired (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    ind (D.Falls x s a) + ind (D.Falls x (flip j s) a) =
    ind (D.Allowed x s j) * (ind (D.Falls x s (a+D.value j true)) +
      ind (D.Falls x s (a+D.value j false))) := by
  rw [D.entry x s j ha,D.entry x (flip j s) j ha,D.flip_allowed]
  unfold Falls
  rw [D.stable x s (D.translate j ha true) (D.bound j).le,
      D.stable x s (D.translate j ha false) (D.bound j).le]
  cases hb : s j <;>
    simp only [L,D.flip_run,flip,↓reduceIte,hb,Bool.not_true,Bool.not_false,
      ind_and,mul_add] ; ring

theorem slot_paired (j : J) (b : Bool) :
    ind (D.Falls x s (D.value j b)) + ind (D.Falls x (flip j s) (D.value j b)) =
      ind (D.Allowed x s j) := by
  rw [D.slot_iff,D.slot_iff,D.flip_allowed]
  cases b <;> cases hs : s j <;> simp [ind,flip,hs]

theorem pair_cap (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    ind (D.Falls x s a) + ind (D.Falls x (flip j s) a) ≤ ind (D.Allowed x s j) := by
  rw [D.paired x s j ha]
  by_cases h : D.Allowed x s j
  · have no : ¬(D.Falls x s (a+D.value j true) ∧ D.Falls x s (a+D.value j false)) := by
      rintro ⟨ht,hf⟩
      have ht' := (D.stable x s (D.translate j ha true) (D.bound j).le).mp ht
      have hf' := (D.stable x s (D.translate j ha false) (D.bound j).le).mp hf
      have hb := (D.L x s (D.ht j)).add_mem ht' hf'
      rw [add_add_add_comm,double_zero,zero_add] at hb
      exact h.2.1 hb
    simp only [ind,ite_eq_left h,one_mul]
    split <;> split <;> norm_num
    exact (no (by constructor <;> assumption)).elim
  · simp [ind,h]

variable [Fintype J]
def mass (a : A) := ∑ s : J → Bool, ind (D.Falls x s a)
def count (j : J) := ∑ s : J → Bool, ind (D.Allowed x s j)
def samples (J : Type) [Fintype J] := (Fintype.card (J → Bool) : ℝ)

theorem mass_pair (a : A) (j : J) :
    2*D.mass x a = ∑ s : J → Bool,
      (ind (D.Falls x s a) + ind (D.Falls x (flip j s) a)) := by
  have h := (flipEquiv j).sum_comp (fun s => ind (D.Falls x s a))
  change (∑ s, ind (D.Falls x (flip j s) a)) = _ at h
  rw [sum_add_distrib,h,two_mul]
  rfl

theorem slot_mass (j : J) (b : Bool) :
    2*D.mass x (D.value j b) = D.count x j := by
  rw [D.mass_pair x _ j]
  exact sum_congr rfl fun s _ => D.slot_paired x s j b

theorem count_le (j : J) :
    D.count x j ≤ ind (x (D.mark j) = 0) * samples J := by
  have h := sum_le_sum (s := (univ : Finset (J → Bool)))
    (fun s _ => ind_imp (P := D.Allowed x s j) (Q := x (D.mark j) = 0) (fun h => h.1))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
  exact h

theorem mass_le_count (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    2*D.mass x a ≤ D.count x j := by
  rw [D.mass_pair x _ j]
  exact sum_le_sum (fun s _ => D.pair_cap x s j ha)

theorem recurrence (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    2*D.mass x a ≤ ind (x (D.mark j) = 0) *
      (D.mass x (a+D.value j true) + D.mass x (a+D.value j false)) := by
  rw [D.mass_pair x _ j]
  unfold mass
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [D.paired x s j ha]
  exact mul_le_mul_of_nonneg_right (ind_imp fun h => h.1)
    (add_nonneg (ind_nonneg _) (ind_nonneg _))

theorem mass_product (j k : J) (b c : Bool) (hlt : D.ht k < D.ht j) :
    2*D.mass x (D.value j b+D.value k c) ≤
      ind (x (D.mark j) = 0) * D.mass x (D.value k c) := by
  rw [D.mass_pair x _ j]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [D.product x s j k b c hlt,D.product x (flip j s) j k b c hlt,
    D.flip_lower x s j (fun t ht => (D.top k c).1 t (hlt.trans_le ht)),
    ind_and,ind_and,← add_mul,D.slot_paired]
  exact mul_le_mul_of_nonneg_right (ind_imp fun h => h.1) (ind_nonneg _)

theorem represented_cap (j k : J) (b c : Bool) (hlt : D.ht k < D.ht j) :
    4*D.mass x (D.value j b+D.value k c) ≤
      ind (x (D.mark j) = 0) * ind (x (D.mark k) = 0) * samples J := by
  have h := D.mass_product x j k b c hlt
  have h' := (D.slot_mass x k c).le.trans (D.count_le x k)
  linarith only [h,mul_le_mul_of_nonneg_left h' (ind_nonneg (x (D.mark j) = 0))]

omit [Fintype J] in
theorem unmarked {a : A} {k : ℕ} (ht : D.Top k a) (hu : D.owner k = none) :
    ¬D.Falls x s a := by
  intro h
  have h' : a ∈ D.L x s k := by
    by_cases hk : k < D.n
    · have h' := (D.stable x s ht.1 hk).mp h
      simpa only [L,D.run_empty x s hu] using h'
    · exact D.L_mono x s (le_of_not_gt hk) h
  exact one_ne_zero (ht.2.symm.trans (D.lower x s h' _ le_rfl))

theorem outside {a : A} {k : ℕ} (ht : D.Top k a) (hu : D.owner k = none) :
    D.mass x a = 0 := by
  exact sum_eq_zero fun s _ => by simp [ind,D.unmarked x s ht hu]

/-- The ordered chord coordinates separate rows. -/
def Coordinates : Prop := ∀ a : A, a ≠ 0 → ∃ k, D.Top k a

def Nonslot (a : A) : Prop := ∀ j b, a ≠ D.value j b

omit [Fintype J] in
theorem translate_ne {a : A} (h : D.Nonslot a) (j : J) (b : Bool) :
    a + D.value j b ≠ 0 :=
  fun e => h j b (add_right_cancel (e.trans (double_zero _).symm))

omit [Fintype J] in
theorem lower_top {a : A} {k n : ℕ} (ha : D.Top k a) (hb : D.Below n a) : k < n :=
  by_contra fun hn => one_ne_zero (ha.2.symm.trans (hb k (le_of_not_gt hn)))

omit [Fintype J] in
theorem repr_from {a : A} {j l : J} (ha : D.Top (D.ht j) a) (b c : Bool)
    (he : a+D.value j b = D.value l c) :
    a = D.value j b+D.value l c ∧ D.ht l < D.ht j := by
  constructor
  · rw [← he,add_comm (D.value j b),add_assoc,double_zero,add_zero]
  · exact D.lower_top (D.top l c) (he ▸ D.translate j ha b)

/-- Fixed-mask bound for every nonslot, including those with no
representation. The zero row is excluded by the top hypothesis. -/
theorem nonslot_aux (complete : D.Coordinates) (k : ℕ) (a : A)
    (ha : D.Top k a) (hs : D.Nonslot a) :
    4*D.mass x a ≤ samples J ∧
      ∀ j, D.ht j = k → 4*D.mass x a ≤ ind (x (D.mark j) = 0) * samples J := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    have ns : 0 ≤ samples J := by unfold samples; positivity
    cases hk : D.owner k with
    | none =>
      rw [D.outside x ha hk,mul_zero]
      exact ⟨ns,fun j _ => mul_nonneg (ind_nonneg _) ns⟩
    | some j =>
      obtain rfl := (D.owner_eq k j).mp hk
      suffices h : 4*D.mass x a ≤ ind (x (D.mark j) = 0) * samples J by
        refine ⟨h.trans (mul_le_of_le_one_left ns (ind_le_one _)),?_⟩
        intro l he
        obtain rfl := D.inj he
        exact h
      by_cases h : ∃ b l c, a+D.value j b = D.value l c
      · obtain ⟨b,l,c,he⟩ := h
        obtain ⟨eq,hlt⟩ := D.repr_from ha b c he
        rw [eq]
        refine (D.represented_cap x j l b c hlt).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ns (ind_le_one _))
          (ind_nonneg _)
      · push Not at h
        have lower_mass (b : Bool) : 4*D.mass x (a+D.value j b) ≤ samples J := by
          obtain ⟨l,hl⟩ := complete _ (D.translate_ne hs j b)
          exact (ih l (D.lower_top hl (D.translate j ha b)) _ hl (h b)).1
        have both : 2*(D.mass x (a+D.value j true)+D.mass x (a+D.value j false)) ≤
            samples J := by linarith only [lower_mass true,lower_mass false]
        linarith only [D.recurrence x j ha,mul_le_mul_of_nonneg_left both
          (ind_nonneg (x (D.mark j) = 0))]

theorem nonslot_cap (complete : D.Coordinates) {a : A} {j : J}
    (ha : D.Top (D.ht j) a) (hs : D.Nonslot a) :
    4*D.mass x a ≤ ind (x (D.mark j) = 0) * samples J :=
  (D.nonslot_aux x complete _ a ha hs).2 j rfl

/-- Every nonslot is bounded by the top indicator and a convex
combination of one or two strictly lower indicators, or zero.
Choosing one coefficient for each translated row leaves only two terms. -/
def pivot (x : A →ₗ[F] F) (j : Option J) : ℝ :=
  match j with
  | none => 0
  | some i => ind (x (D.mark i) = 0)

def earlier (j : J) (t : Option J) : Prop := ∀ i, t = some i → D.ht i < D.ht j

theorem lower_indicator (complete : D.Coordinates) {a : A} {j : J}
    (ha : D.Top (D.ht j) a) (hs : D.Nonslot a) :
    ∃ u v : Option J, D.earlier j u ∧ D.earlier j v ∧
      8*D.mass x a ≤ ind (x (D.mark j) = 0) * (D.pivot x u + D.pivot x v) * samples J := by
  by_cases h : ∃ b l c, a+D.value j b = D.value l c
  · obtain ⟨b,l,c,he⟩ := h
    obtain ⟨eq,hlt⟩ := D.repr_from ha b c he
    have hearlier : D.earlier j (some l) := by rintro i e; cases e; exact hlt
    refine ⟨some l,some l,hearlier,hearlier,?_⟩
    rw [eq]
    simp only [pivot]
    linarith only [D.represented_cap x j l b c hlt]
  · push Not at h
    have lower_mass (b : Bool) : ∃ u, D.earlier j u ∧
        4*D.mass x (a+D.value j b) ≤ D.pivot x u * samples J := by
      obtain ⟨l,hl⟩ := complete _ (D.translate_ne hs j b)
      have hlt := D.lower_top hl (D.translate j ha b)
      cases he : D.owner l with
      | none =>
        refine ⟨none,(fun _ h => by cases h),?_⟩
        rw [D.outside x hl he]
        simp [pivot]
      | some i =>
        obtain rfl := (D.owner_eq l i).mp he
        exact ⟨some i,fun k e => by cases e; exact hlt,D.nonslot_cap x complete hl (h b)⟩
    obtain ⟨u,hu,hmu⟩ := lower_mass true
    obtain ⟨v,hv,hmv⟩ := lower_mass false
    refine ⟨u,v,hu,hv,?_⟩
    linarith only [D.recurrence x j ha,mul_le_mul_of_nonneg_left (add_le_add hmu hmv)
      (ind_nonneg (x (D.mark j) = 0))]

end System
end Reservations.Selection

/-! Shared losses of a mark and its two slots under the exception test. -/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A]
namespace System
variable (D : System I J A) (x : A →ₗ[F] F) (s : J → Bool)

theorem prevents (j i : J) (ht : D.Top (D.ht i) (D.mark j))
    (hf : D.Falls x s (D.mark j)) {t : J → Bool}
    (he : D.run x s (D.ht i) = D.run x t (D.ht i)) :
    ¬D.Clear j (D.run x t (D.ht j)) := by
  intro good
  have hlt := D.lower_top ht (D.mark_lower j)
  have agree := ((D.entry x s i ht).mp hf).2
  simp only [L,he] at agree
  exact good.2 (D.slot i (s i)) (D.L_mono x t hlt.le agree)

theorem paired_loss (j i : J) (ht : D.Top (D.ht i) (D.mark j)) :
    (ind (D.Falls x s (D.mark j)) + ind (D.Falls x (flip i s) (D.mark j))) * 2
      + ind (D.Clear j (D.run x s (D.ht j)))
      + ind (D.Clear j (D.run x (flip i s) (D.ht j))) ≤ 2 := by
  by_cases h : D.Falls x s (D.mark j) ∨ D.Falls x (flip i s) (D.mark j)
  · have bad : ¬D.Clear j (D.run x s (D.ht j)) ∧
        ¬D.Clear j (D.run x (flip i s) (D.ht j)) := by
      rcases h with hs|hs
      · exact ⟨D.prevents x s j i ht hs rfl,D.prevents x s j i ht hs (D.flip_run x s i).symm⟩
      · exact ⟨D.prevents x (flip i s) j i ht hs (D.flip_run x s i),
          D.prevents x (flip i s) j i ht hs rfl⟩
    have hb := (D.pair_cap x s i ht).trans (ind_le_one _)
    have h1 : ind (D.Clear j (D.run x s (D.ht j))) = 0 := ite_eq_right bad.1
    have h2 : ind (D.Clear j (D.run x (flip i s) (D.ht j))) = 0 := ite_eq_right bad.2
    linarith only [h1,h2,hb]
  · push Not at h
    have h1 : ind (D.Falls x s (D.mark j)) = 0 := ite_eq_right h.1
    have h2 : ind (D.Falls x (flip i s) (D.mark j)) = 0 := ite_eq_right h.2
    rw [h1,h2,zero_add,zero_mul,zero_add]
    linarith only [ind_le_one (D.Clear j (D.run x s (D.ht j))),
      ind_le_one (D.Clear j (D.run x (flip i s) (D.ht j)))]

variable [Fintype J]
def accepted (j : J) := ∑ s : J → Bool, ind (D.Clear j (D.run x s (D.ht j)))

theorem count_eq (j : J) : D.count x j = ind (x (D.mark j) = 0) * D.accepted x j := by
  simp only [count,Allowed,ind_and,accepted,mul_sum]

theorem joint (complete : D.Coordinates) (j : J) (hn : D.mark j ≠ 0) :
    2*D.mass x (D.mark j)+D.accepted x j ≤ samples J := by
  obtain ⟨k,hk⟩ := complete _ hn
  cases ho : D.owner k with
  | none =>
    rw [D.outside x hk ho,mul_zero,zero_add]
    have h := sum_le_sum (s := (univ : Finset (J → Bool))) (fun s _ =>
      ind_le_one (D.Clear j (D.run x s (D.ht j))))
    simpa only [sum_const,nsmul_eq_mul,card_univ,mul_one,accepted,samples] using h
  | some i =>
    obtain rfl := (D.owner_eq k i).mp ho
    have h := sum_le_sum (s := (univ : Finset (J → Bool)))
      (fun s _ => D.paired_loss x s j i hk)
    have he := (flipEquiv i).sum_comp (fun s => ind (D.Clear j (D.run x s (D.ht j))))
    change (∑ s, ind (D.Clear j (D.run x (flip i s) (D.ht j)))) = _ at he
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,← D.mass_pair,he,
        sum_const,nsmul_eq_mul,card_univ] at h
    unfold accepted samples
    linarith only [h]

theorem joint_slot (complete : D.Coordinates) (j : J) (hn : D.mark j ≠ 0) (b : Bool) :
    2*D.mass x (D.value j b) + 2*ind (x (D.mark j) = 0)*D.mass x (D.mark j) ≤
      ind (x (D.mark j) = 0) * samples J := by
  rw [D.slot_mass,D.count_eq]
  linarith only [mul_le_mul_of_nonneg_left (D.joint x complete j hn)
    (ind_nonneg (x (D.mark j) = 0))]

end System
end Reservations.Selection
