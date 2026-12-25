import Reservations.First

/-!
# Reduction to the local donor tests

Repeated and zero ordinary rows are harmless. The triangular coordinate
tests alone force a complete pair in every dependence involving at most
one nonslot. Only the four- and five-row corners in Section 13 require
payments beyond the individual floors.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000
variable {I J A : Type} [AddCommGroup A] [Module F A]

def pop (b : Bool) : ℕ := if b then 1 else 0

def dist (p : ℝ) (b : Bool) := if b then 1-p else p

theorem dist_nonneg {p : ℝ} (h : 0 ≤ p ∧ p ≤ 1) (b : Bool) : 0 ≤ dist p b := by
  cases b
  · exact h.1
  · exact sub_nonneg.mpr h.2

theorem compress (r : I → A) (p : A → ℝ) (hz : p 0 = 0) (hr : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hs : ∀ (K : Finset A), 0 ∉ K → (∀ a ∈ K, ∃ i, r i = a) → (∑ a ∈ K, a) = 0 →
      ∀ b : A → Bool, Odd (∑ a ∈ K, pop (b a)) → 1 ≤ ∑ a ∈ K, dist (p a) (b a))
    (K : Finset I) (b : I → Bool) (hk : (∑ i ∈ K, r i) = 0)
    (hb : Odd (∑ i ∈ K, pop (b i))) : 1 ≤ ∑ i ∈ K, dist (p (r i)) (b i) := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    have ha (i : I) (_ : i ∈ K) := dist_nonneg (hr (r i)) (b i)
    by_cases he : ∃ i ∈ K, r i = 0
    · obtain ⟨i,hi,he⟩ := he
      cases h : b i
      · rw [← sum_erase_add _ _ hi,he,add_zero] at hk
        rw [← sum_erase_add _ _ hi,h] at hb
        rw [← sum_erase_add _ _ hi,he,hz,h]
        simpa [dist] using ih _ (erase_ssubset hi) hk (by simpa [pop] using hb)
      · have hl := single_le_sum ha hi
        rwa [he,hz,h,dist,ite_eq_left rfl,sub_zero] at hl
    by_cases hinj : Set.InjOn r K
    · let lift (a : A) := if h : ∃ i ∈ K, r i = a then b h.choose else false
      have hl (i : I) (hi : i ∈ K) : lift (r i) = b i := by
        have h : ∃ j ∈ K, r j = r i := ⟨i,hi,rfl⟩
        rw [show lift (r i) = _ from dite_eq_left h]
        exact congrArg b (hinj h.choose_spec.1 hi h.choose_spec.2)
      have h₀ : 0 ∉ K.image r := fun h => he (mem_image.mp h)
      have ht : ∀ a ∈ K.image r, ∃ i, r i = a := by
        intro a ha
        obtain ⟨i,_,e⟩ := mem_image.mp ha
        exact ⟨i,e⟩
      have hsum : (∑ a ∈ K.image r, a) = 0 := by rw [sum_image hinj]; exact hk
      have hpop : Odd (∑ a ∈ K.image r, pop (lift a)) := by
        rw [sum_image hinj]
        rw [sum_congr rfl (fun i (hi : i ∈ K) => congrArg pop (hl i hi))]
        exact hb
      have hd := hs _ h₀ ht hsum lift hpop
      rw [sum_image hinj] at hd
      exact hd.trans_eq (sum_congr rfl fun i hi => by rw [hl i hi])
    unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨i,hi,j,hj,heq,hne⟩ := hinj
    have hj' : j ∈ K.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
    have sub := (erase_ssubset hj').trans (erase_ssubset hi)
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj',heq,add_assoc,double_zero,add_zero] at hk
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj'] at hb ⊢
    by_cases h : b i = b j
    · have ho : Odd (∑ a ∈ (K.erase i).erase j, pop (b a)) := by
        rw [h,Nat.odd_iff] at hb
        rw [Nat.odd_iff]
        omega
      exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (ih _ sub hk ho) (ha j hj)) (ha i hi))
    · have h₀ := sum_nonneg (s := (K.erase i).erase j)
        (fun a _ => dist_nonneg (hr (r a)) (b a))
      rw [heq,add_assoc]
      have he : dist (p (r j)) (b j) + dist (p (r j)) (b i) = 1 := by
        cases h₁ : b i <;> cases h₂ : b j <;> simp [dist] <;> simp_all
      rw [he]
      exact le_add_of_nonneg_left h₀

theorem compressed_constraints [Fintype I] (r : I → A) (p : A → ℝ)
    (hz : p 0 = 0) (hr : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (hs : ∀ (K : Finset A), 0 ∉ K → (∀ a ∈ K, ∃ i, r i = a) → (∑ a ∈ K, a) = 0 →
      ∀ b : A → Bool, Odd (∑ a ∈ K, pop (b a)) → 1 ≤ ∑ a ∈ K, dist (p a) (b a)) :
    CutConstraints r (p ∘ r) := by
  refine ⟨fun i => hr _,?_⟩
  intro K hk P hp ho
  let b := fun i => decide (i ∈ P)
  have hb : Odd (∑ i ∈ K, pop (b i)) := by
    have he : K.filter (fun i => i ∈ P) = P := by
      ext i
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hp h,h⟩⟩
    simpa only [pop,b,decide_eq_true_eq,← card_filter,he] using
      (show Odd (K.filter (fun i => i ∈ P)).card from he.symm ▸ ho)
  have h := compress r p hz hr hs K b hk hb
  rw [← sum_sdiff hp] at h
  apply h.trans_eq
  refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    simp [dist,b,(mem_sdiff.mp hi).2]
  · intro i hi
    simp [dist,b,hi]

namespace System
variable (D : System I J A)

structure Regular : Prop where
  complete : D.Coordinates
  off : ∀ j i, D.mark j ≠ D.raw i
  only : ∀ j i, D.Top (D.ht j) (D.raw i) → ∃ b, D.raw i = D.value j b

def Ordinary (a : A) := ∃ i, D.raw i = a
def slotRow (a : A) := ∃ j b, a = D.value j b

def height (a : A) : ℕ :=
  if h : ∃ k, D.Top k a then h.choose else 0

theorem height_top (g : D.Regular) {a : A} (ha : a ≠ 0) : D.Top (D.height a) a := by
  have h := g.complete _ ha
  unfold height
  rw [dite_eq_left h]
  exact h.choose_spec

theorem slot_height (j : J) (b : Bool) : D.height (D.value j b) = D.ht j := by
  have h : ∃ k, D.Top k (D.value j b) := ⟨_,D.top j b⟩
  unfold height
  rw [dite_eq_left h]
  exact D.unique_top h.choose_spec (D.top j b)

theorem simultaneous (g : D.Regular) {K : Finset A}
    (hn : 0 ∉ K) (hne : K.Nonempty) (hk : (∑ a ∈ K, a) = 0) :
    ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ D.height a = D.height b := by
  obtain ⟨a,ha,hm⟩ := K.exists_max_image D.height hne
  have hta := D.height_top g (a := a) (fun h => hn (h ▸ ha))
  by_contra h
  have hs : (∑ r ∈ K, D.test (D.height a) r) = D.test (D.height a) a := by
    apply sum_eq_single_of_mem a ha
    intro b hb hb'
    have hneq : D.height b ≠ D.height a := fun e => h ⟨a,ha,b,hb,hb'.symm,e.symm⟩
    exact (D.height_top g (a := b) (fun he => hn (he ▸ hb))).1 _
      (lt_of_le_of_ne (hm b hb) hneq)
  rw [← map_sum,hk,map_zero,hta.2] at hs
  exact zero_ne_one hs

theorem complete_pair (g : D.Regular) {K : Finset A}
    (hn : 0 ∉ K) (hne : K.Nonempty) (ho : ∀ a ∈ K, D.Ordinary a)
    (hk : (∑ a ∈ K, a) = 0)
    (hs : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → D.slotRow a ∨ D.slotRow b) :
    ∃ j, D.value j true ∈ K ∧ D.value j false ∈ K := by
  obtain ⟨a,ha,b,hb,hne',he⟩ := D.simultaneous g hn hne hk
  have same {a b : A} (ha : a ∈ K) (hb : b ∈ K) (hne' : a ≠ b)
      (he : D.height a = D.height b) (hs : D.slotRow a) :
      ∃ j, D.value j true ∈ K ∧ D.value j false ∈ K := by
    obtain ⟨j,c,rfl⟩ := hs
    obtain ⟨i,rfl⟩ := ho b hb
    have ht := D.height_top g (a := D.raw i) (fun h => hn (h ▸ hb))
    rw [← he,D.slot_height] at ht
    obtain ⟨d,hd⟩ := g.only j i ht
    rw [hd] at hb hne'
    cases c <;> cases d
    · contradiction
    · exact ⟨j,hb,ha⟩
    · exact ⟨j,ha,hb⟩
    · contradiction
  rcases hs a ha b hb hne' with h|h
  · exact same ha hb hne' he h
  · exact same hb ha hne'.symm he.symm h

theorem partners_ne (hh : D.Distinct) (j : J) : D.value j true ≠ D.value j false := by
  intro e
  apply hh.nz j
  rw [← D.partner j true,e,Bool.not_true,double_zero]

theorem pair_remainder (hh : D.Distinct) {K : Finset A}
    (hk : (∑ a ∈ K, a) = 0) {j : J} (hp : D.value j true ∈ K)
    (hv : D.value j false ∈ K) :
    let R := K \ {D.value j true,D.value j false}
    R.card+2 = K.card ∧ (∑ a ∈ R, a) = D.mark j := by
  dsimp only
  have sub : ({D.value j true,D.value j false} : Finset A) ⊆ K :=
    insert_subset hp (singleton_subset_iff.mpr hv)
  constructor
  · simpa only [card_pair (D.partners_ne hh j)] using card_sdiff_add_card_eq_card sub
  · rw [← sum_sdiff sub,sum_pair (D.partners_ne hh j)] at hk
    have eq : D.value j true + D.value j false = D.mark j := D.partner j true
    rw [eq] at hk
    exact add_right_cancel (hk.trans (double_zero _).symm)

/-- A sign and the error in units of delta on each distinct ordinary row.
Only values at ordinary rows matter. The price of an omitted row is 1/2. -/
structure Panel (A : Type) where
  sign : A → Bool
  err : A → ℝ

namespace Panel

variable (B : Panel A)

def row (a : A) :=
  if a = 0 then 0 else
  if B.sign a then (4-B.err a)/5 else (1+B.err a)/5

def paid (b : A → Bool) (a : A) := dist (B.row a) (b a)
def pairSum (j : J) := B.err (D.value j true)+B.err (D.value j false)
def single (a : A) := B.err a < 3/2

structure Local : Prop where
  small : ∀ a, -1/6 ≤ B.err a ∧ B.err a ≤ 3/2
  normal : ∀ a, D.Ordinary a → ¬D.slotRow a → 13/12 ≤ B.err a
  signs : ∀ j, B.single (D.value j true) → B.single (D.value j false) →
    B.sign (D.value j true) ≠ B.sign (D.value j false)
  four : ∀ j a b, D.Ordinary a → D.Ordinary b → a ≠ b → a+b = D.mark j →
    a ≠ D.value j true → a ≠ D.value j false →
    B.single (D.value j true) → B.single (D.value j false) →
    B.single a → B.single b → B.sign a = B.sign b →
    1 ≤ B.pairSum D j+B.err a+B.err b
  five : ∀ j a b c, D.slotRow a → D.slotRow b → D.slotRow c →
    a ≠ b → a ≠ c → b ≠ c → a+(b+c) = D.mark j →
    B.single (D.value j true) → B.single (D.value j false) →
    Even (pop (B.sign a)+pop (B.sign b)+pop (B.sign c)) →
    B.err a < 2/3 → B.err b < 2/3 → B.err c < 2/3 →
    0 ≤ B.pairSum D j+B.err a+B.err b+B.err c

theorem row_range (h : B.Local D) (a : A) : 0 ≤ B.row a ∧ B.row a ≤ 1 := by
  have hb := h.small a
  unfold row
  split_ifs <;> constructor <;> linarith [hb.1,hb.2]

theorem paid_floor (h : B.Local D) {a : A} (hn : a ≠ 0) (b : A → Bool) :
    (1+B.err a)/5 ≤ B.paid b a := by
  have hb := h.small a
  unfold paid dist row
  rw [ite_eq_right hn]
  split_ifs <;> linarith [hb.2]

omit [Module F A] in
theorem paid_sign {a : A} (hn : a ≠ 0) (b : A → Bool) :
    b a = B.sign a → B.paid b a = (1+B.err a)/5 := by
  intro h
  unfold paid dist row
  rw [ite_eq_right hn,h]
  split <;> ring

theorem preferred (h : B.Local D) {a : A} (hn : a ≠ 0) {b : A → Bool}
    (hb : B.paid b a < 1/2) : b a = B.sign a ∧ B.single a := by
  have h₁ := B.paid_floor D h hn b
  refine ⟨?_,by unfold single; linarith only [hb,h₁]⟩
  unfold paid dist row at hb
  rw [ite_eq_right hn] at hb
  have h₂ := (h.small a).2
  cases he : b a <;> cases hs : B.sign a <;> simp [he,hs] at hb ⊢ <;> linarith

theorem two (h : B.Local D) {j : J} (hp : B.single (D.value j true))
    (hv : B.single (D.value j false)) :
    pop (B.sign (D.value j true))+pop (B.sign (D.value j false)) = 1 := by
  have hh := h.signs j hp hv
  cases he : B.sign (D.value j true) <;> cases hf : B.sign (D.value j false) <;>
    simp [pop,he,hf] at hh ⊢

theorem excess (h : B.Local D) (K : Finset A) (hn : 0 ∉ K) (b : A → Bool)
    (U : Finset A) (hu : U ⊆ K) :
    (K.card:ℝ)/6+(∑ a ∈ U, (B.paid b a-1/6)) ≤ ∑ a ∈ K, B.paid b a := by
  have hfloor (a : A) (ha : a ∈ K) : 0 ≤ B.paid b a-1/6 := by
    linarith only [B.paid_floor D h (a := a) (fun e => hn (e ▸ ha)) b,(h.small a).1]
  have hs := sum_le_sum_of_subset_of_nonneg hu (fun a ha _ => hfloor a ha)
  rw [sum_sub_distrib (s := K),sum_const,nsmul_eq_mul] at hs
  linarith only [hs]

theorem cost_of_corner (h : B.Local D) {K : Finset A} (hn : 0 ∉ K)
    (b : A → Bool) (hb : ∀ a ∈ K, B.paid b a < 1/2) :
    (∑ a ∈ K, B.paid b a) = ((K.card:ℝ) + ∑ a ∈ K, B.err a)/5 := by
  calc
    _ = ∑ a ∈ K, (1+B.err a)/5 := sum_congr rfl fun a ha =>
      B.paid_sign (a := a) (fun e => hn (e ▸ ha)) b
        (B.preferred D h (a := a) (fun e => hn (e ▸ ha)) (hb a ha)).1
    _ = _ := by rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

theorem finish_four (h : B.Local D) (hh : D.Distinct)
    {K : Finset A} (ho : ∀ a ∈ K, D.Ordinary a)
    (hk : (∑ a ∈ K, a) = 0) (hs : K.card = 4)
    (hpop : Odd (∑ a ∈ K, pop (B.sign a))) (ha : ∀ a ∈ K, B.single a)
    {j : J} (hp : D.value j true ∈ K) (hv : D.value j false ∈ K) :
    1 ≤ ∑ a ∈ K, B.err a := by
  have sub : ({D.value j true,D.value j false} : Finset A) ⊆ K :=
    insert_subset hp (singleton_subset_iff.mpr hv)
  obtain ⟨hc,he⟩ := D.pair_remainder hh hk hp hv
  obtain ⟨a,b,hne,eq⟩ := card_eq_two.mp (show (K \ {D.value j true,D.value j false}).card = 2
    by omega)
  have hi : a ∈ K \ {D.value j true,D.value j false} := by rw [eq]; simp
  have hj : b ∈ K \ {D.value j true,D.value j false} := by rw [eq]; simp
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  have hj := (mem_sdiff.mp hj).1
  have hv' := ha _ hv
  have hp' := ha _ hp
  rw [eq,sum_pair hne] at he
  rw [← sum_sdiff sub,eq,sum_pair hne,sum_pair (D.partners_ne hh j),B.two D h hp' hv'] at hpop
  have same : B.sign a = B.sign b := by
    cases h₁ : B.sign a <;> cases h₂ : B.sign b <;> simp [pop,h₁,h₂,Nat.odd_iff] at hpop ⊢
  have ht := h.four j a b (ho a hi) (ho b hj) hne he (fun e => hi' (by simp [e]))
    (fun e => hi' (by simp [e])) hp' hv' (ha a hi) (ha b hj) same
  rw [← sum_sdiff sub,eq,sum_pair hne,sum_pair (D.partners_ne hh j)]
  unfold pairSum at ht
  linarith only [ht]

theorem finish_five (h : B.Local D) (hh : D.Distinct)
    {K : Finset A} (ho : ∀ a ∈ K, D.slotRow a)
    (hk : (∑ a ∈ K, a) = 0) (hs : K.card = 5)
    (hpop : Odd (∑ a ∈ K, pop (B.sign a))) (ha : ∀ a ∈ K, B.single a)
    {j : J} (hp : D.value j true ∈ K) (hv : D.value j false ∈ K) :
    0 ≤ ∑ a ∈ K, B.err a := by
  have sub : ({D.value j true,D.value j false} : Finset A) ⊆ K :=
    insert_subset hp (singleton_subset_iff.mpr hv)
  obtain ⟨hc,he⟩ := D.pair_remainder hh hk hp hv
  obtain ⟨a,b,c,hab,hac,hbc,eq⟩ := card_eq_three.mp
    (show (K \ {D.value j true,D.value j false}).card = 3 by omega)
  have hi : ({a,b,c} : Finset A) ⊆ K := eq ▸ sdiff_subset
  have hv' := ha _ hv
  have hp' := ha _ hp
  have h₁ : a ∉ ({b,c} : Finset A) := by simp [hab,hac]
  rw [eq,sum_insert h₁,sum_pair hbc] at he
  rw [← sum_sdiff sub,eq,sum_insert h₁,sum_pair hbc,sum_pair (D.partners_ne hh j),
    B.two D h hp' hv',Nat.odd_iff] at hpop
  rw [← sum_sdiff sub,eq,sum_insert h₁,sum_pair hbc,sum_pair (D.partners_ne hh j)]
  have ht := h.five j a b c (ho _ (hi (by simp))) (ho _ (hi (by simp)))
    (ho _ (hi (by simp))) hab hac hbc he hp' hv' (by rw [Nat.even_iff]; omega)
  by_cases h0 : B.err a < 2/3 ∧ B.err b < 2/3 ∧ B.err c < 2/3
  · have h' := ht h0.1 h0.2.1 h0.2.2
    unfold pairSum at h'
    linarith only [h']
  · have cell := not_and_or.mp h0
    rcases cell with hₐ|hbc'
    · linarith only [hₐ,(h.small b).1,(h.small c).1,(h.small (D.value j true)).1,
        (h.small (D.value j false)).1]
    rcases not_and_or.mp hbc' with hb|hc'
    · linarith only [hb,(h.small a).1,(h.small c).1,(h.small (D.value j true)).1,
        (h.small (D.value j false)).1]
    · linarith only [hc',(h.small a).1,(h.small b).1,(h.small (D.value j true)).1,
        (h.small (D.value j false)).1]

theorem small_cut (h : B.Local D) (g : D.Regular) (hh : D.Distinct)
    (K : Finset A) (hn : 0 ∉ K) (ho : ∀ a ∈ K, D.Ordinary a)
    (hk : (∑ a ∈ K, a) = 0) (b : A → Bool) (hb : Odd (∑ a ∈ K, pop (b a))) :
    1 ≤ ∑ a ∈ K, B.paid b a := by
  have hne : K.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,sum_empty,Nat.odd_iff] at hb
    omega
  have h3 : 3 ≤ K.card := by
    obtain ⟨a,ha,c,hc,hne',_⟩ := D.simultaneous g hn hne hk
    have hpair := card_le_card (show ({a,c} : Finset A) ⊆ K from
      insert_subset ha (singleton_subset_iff.mpr hc))
    rw [card_pair hne'] at hpair
    by_contra hnot
    obtain ⟨u,v,hu,eq⟩ := card_eq_two.mp (show K.card = 2 by omega)
    rw [eq,sum_pair hu] at hk
    exact hu (add_right_cancel (hk.trans (double_zero _).symm))
  by_cases h6 : 6 ≤ K.card
  · have ht := B.excess D h K hn b ∅ (empty_subset _)
    rw [sum_empty] at ht
    have hl : (6:ℝ) ≤ K.card := by exact_mod_cast h6
    linarith only [ht,hl]
  have lead (a : A) (ha : a ∈ K) (hn' : ¬D.slotRow a) : 5/12 ≤ B.paid b a := by
    have hi := h.normal _ (ho a ha) hn'
    have ht := B.paid_floor D h (a := a) (fun e => hn (e ▸ ha)) b
    linarith only [hi,ht]
  by_cases h2 : ∃ a ∈ K, ∃ c ∈ K, a ≠ c ∧ ¬D.slotRow a ∧ ¬D.slotRow c
  · obtain ⟨a,ha,c,hc,hn',h₁,h₂⟩ := h2
    have ht := B.excess D h K hn b {a,c} (insert_subset ha (singleton_subset_iff.mpr hc))
    rw [sum_pair hn'] at ht
    have hl : (3:ℝ) ≤ K.card := by exact_mod_cast h3
    linarith only [ht,hl,lead a ha h₁,lead c hc h₂]
  obtain ⟨j,hp,hv⟩ := D.complete_pair g hn hne ho hk
    (fun a ha c hc hne' => by
      by_contra h'
      exact h2 ⟨a,ha,c,hc,hne',(not_or.mp h').1,(not_or.mp h').2⟩)
  have h4 : 4 ≤ K.card := by
    by_contra hnot
    obtain ⟨hc,he⟩ := D.pair_remainder hh hk hp hv
    obtain ⟨a,ha⟩ := card_eq_one.mp
      (show (K \ {D.value j true,D.value j false}).card = 1 by omega)
    have hi : a ∈ K := sdiff_subset (by rw [ha]; simp)
    obtain ⟨i,hi⟩ := ho a hi
    rw [ha,sum_singleton] at he
    exact g.off j i (hi.trans he).symm
  by_cases hbig : ∃ a ∈ K, 1/2 ≤ B.paid b a
  · obtain ⟨a,ha,he⟩ := hbig
    have ht := B.excess D h K hn b {a} (singleton_subset_iff.mpr ha)
    rw [sum_singleton] at ht
    have hl : (4:ℝ) ≤ K.card := by exact_mod_cast h4
    linarith only [ht,hl,he]
  push Not at hbig
  have hs (a : A) (ha : a ∈ K) := B.preferred D h (a := a) (fun e => hn (e ▸ ha)) (hbig a ha)
  have hpop : Odd (∑ a ∈ K, pop (B.sign a)) := by
    rw [sum_congr rfl (fun a (ha : a ∈ K) => congrArg pop (hs a ha).1)] at hb
    exact hb
  by_cases hcard : K.card = 4
  · have ht := B.finish_four D h hh ho hk hcard hpop (fun a ha => (hs a ha).2) hp hv
    rw [B.cost_of_corner D h hn b hbig,hcard]
    norm_num
    linarith
  have h5 : K.card = 5 := by omega
  by_cases hs' : ∀ a ∈ K, D.slotRow a
  · have ht := B.finish_five D h hh hs' hk h5 hpop (fun a ha => (hs a ha).2) hp hv
    rw [B.cost_of_corner D h hn b hbig,h5]
    norm_num
    linarith
  · push Not at hs'
    obtain ⟨a,ha,he⟩ := hs'
    have ht := B.excess D h K hn b {a} (singleton_subset_iff.mpr ha)
    rw [sum_singleton,h5] at ht
    norm_num at ht
    linarith only [ht,lead a ha he]

theorem constraints [Fintype I] (h : B.Local D) (g : D.Regular) (hh : D.Distinct) :
    CutConstraints D.raw (B.row ∘ D.raw) :=
  compressed_constraints D.raw B.row (by simp [row]) (B.row_range D h)
    (B.small_cut D h g hh)

end Panel
end System
end Reservations.Selection
