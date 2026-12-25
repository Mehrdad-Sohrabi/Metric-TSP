import Reservations.Parity
import Reservations.Cover

/-!
# A direct signed projection for bipartite representations

The vertices of the auxiliary graph are the slots. Join two slots whenever
their binary sum is a mark, including the two slots of its owner.
If this graph is bipartite we prove a signed multiplier of 6/11. We use
one application of the first comparison at each of the two complementary
colourings. In particular this proves the desired multiplier when all
marks are of type 0. The graph need not be bipartite in general.

The short-cut proof is a separate application of the hypotheses about
ordinary rows in Lemma 13.4 (`sig:props`) of the manuscript.
-/

noncomputable section
namespace Reservations.Extra
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000

variable {V E I J A : Type} [AddCommGroup A] [Module F A]
  {raw : I → A} {p v : J → I} {S : Finset I}

/-- The rows with indexed partners, as in Lemma 13.4 (`sig:props`). The set S
consists of the slot indices, and p,v index the two slots of each owner. -/
structure Slots (raw : I → A) (p v : J → I) (S : Finset I) : Prop where
  distinct : Function.Injective raw
  nonzero : ∀ i, raw i ≠ 0
  left : ∀ j, p j ∈ S
  right : ∀ j, v j ∈ S
  different : ∀ j, p j ≠ v j
  off : ∀ j i, marked raw p v j ≠ raw i
  pair : ∀ K : Finset I, K.Nonempty → (∑ i ∈ K, raw i) = 0 →
    (K \ S).card ≤ 1 → ∃ j, p j ∈ K ∧ v j ∈ K

/-- A two-colouring of the pairs representing marks, including owner pairs. -/
def Coloring (raw : I → A) (p v : J → I) (S : Finset I) (σ : I → Bool) : Prop :=
  ∀ j i k, i ∈ S → k ∈ S → raw i+raw k = marked raw p v j → σ i ≠ σ k

variable {σ : I → Bool}

omit [Module F A] in
theorem Coloring.reverse (h : Coloring raw p v S σ) :
    Coloring raw p v S (fun i => !(σ i)) := by
  intro j i k hi hk he eq
  exact h j i k hi hk he (by simpa using congrArg Bool.not eq)

omit [Module F A] in
theorem Coloring.partners (h : Coloring raw p v S σ) (g : Slots raw p v S)
    (j : J) : σ (p j) ≠ σ (v j) := h j _ _ (g.left j) (g.right j) rfl

theorem Slots.remainder (g : Slots raw p v S) {K : Finset I}
    (hk : (∑ i ∈ K, raw i) = 0) {j : J} (hp : p j ∈ K) (hv : v j ∈ K) :
    (K \ {p j,v j}).card + 2 = K.card ∧
    (∑ i ∈ K \ {p j,v j}, raw i) = marked raw p v j := by
  have sub : ({p j,v j} : Finset I) ⊆ K := insert_subset hp (singleton_subset_iff.mpr hv)
  constructor
  · simpa [card_pair (g.different j)] using card_sdiff_add_card_eq_card sub
  · rw [← sum_sdiff sub,sum_pair (g.different j)] at hk
    exact add_right_cancel (hk.trans (double_zero (marked raw p v j)).symm)

theorem Slots.triple (g : Slots raw p v S) {K : Finset I}
    (hk : (∑ i ∈ K, raw i) = 0) (hs : K.card = 3) : 2 ≤ (K \ S).card := by
  by_contra! h
  obtain ⟨j,hp,hv⟩ := g.pair K (card_pos.mp (by omega)) hk (by omega)
  obtain ⟨size,he⟩ := g.remainder hk hp hv
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (K \ {p j,v j}).card = 1 by omega)
  rw [hi,sum_singleton] at he
  exact g.off j i he.symm

omit [Module F A] in
theorem opposite_sum {a b : I} (hne : a ≠ b) (h : σ a ≠ σ b) :
    (∑ i ∈ ({a,b} : Finset I), if σ i then (1:ℕ) else 0) = 1 := by
  rw [sum_pair hne]
  cases h₁ : σ a <;> cases h₂ : σ b <;> simp_all

theorem Slots.four (g : Slots raw p v S) (h : Coloring raw p v S σ)
    {K : Finset I} (hk : (∑ i ∈ K, raw i) = 0) (hs : K.card = 4) (sub : K ⊆ S) :
    (K.filter (fun i => σ i)).card = 2 := by
  obtain ⟨j,hp,hv⟩ := g.pair K (card_pos.mp (by omega)) hk
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp)
  obtain ⟨size,he⟩ := g.remainder hk hp hv
  obtain ⟨a,b,hn,hab⟩ := card_eq_two.mp (show (K \ {p j,v j}).card = 2 by omega)
  rw [hab,sum_pair hn] at he
  have hsub : ({a,b} : Finset I) ⊆ S := by rw [← hab]; exact sdiff_subset.trans sub
  have hc := h j a b (hsub (by simp)) (hsub (by simp)) he
  have hpv : ({p j,v j} : Finset I) ⊆ K := insert_subset hp (singleton_subset_iff.mpr hv)
  rw [card_filter,← sum_sdiff hpv,hab,opposite_sum hn hc,
      opposite_sum (g.different j) (h.partners g j)]

def price (S : Finset I) (σ : I → Bool) (i : I) : ℝ :=
  if i ∈ S then (if σ i then 9/11 else 3/11) else 6/11

def distance (S : Finset I) (σ : I → Bool) (P : Finset I) (i : I) : ℝ :=
  if i ∈ P then 1-price S σ i else price S σ i

theorem price_range (S : Finset I) (σ : I → Bool) (i : I) :
    0 ≤ price S σ i ∧ price S σ i ≤ 1 := by
  unfold price
  split_ifs <;> norm_num

theorem price_average (S : Finset I) (σ : I → Bool) (i : I) :
    price S σ i + price S (fun t => !(σ t)) i = 12/11 := by
  cases h : σ i <;> by_cases hi : i ∈ S <;> norm_num [price,hi,h]

theorem distance_min (S : Finset I) (σ : I → Bool) (P : Finset I) (i : I) :
    2/11 ≤ distance S σ P i := by
  unfold distance price
  split_ifs <;> norm_num

theorem distance_out {i : I} (hi : i ∉ S) (σ : I → Bool) (P : Finset I) :
    5/11 ≤ distance S σ P i := by
  unfold distance price
  rw [ite_eq_right hi]
  split <;> norm_num

theorem distance_negative {i : I} (h : σ i = false) (S P : Finset I) :
    3/11 ≤ distance S σ P i := by
  unfold distance price
  rw [h]
  by_cases hs : i ∈ S <;> by_cases hp : i ∈ P <;> norm_num [hs,hp]

theorem small_distance {i : I} {P : Finset I} (hi : i ∈ S)
    (h : distance S σ P i < 5/11) : i ∈ P ↔ σ i = true := by
  by_cases hp : i ∈ P <;> cases hc : σ i <;> simp_all [distance,price] <;> norm_num at h

theorem split_distance {K P S : Finset I} (hp : P ⊆ K) (σ : I → Bool) :
    (∑ i ∈ K, distance S σ P i) =
      (∑ i ∈ K \ P, price S σ i) + ∑ i ∈ P, (1-price S σ i) := by
  rw [← sum_sdiff hp]
  refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
  · intro i hi
    exact ite_eq_right (mem_sdiff.mp hi).2
  · intro i hi
    exact ite_eq_left hi

theorem distance_total (S K P : Finset I) (σ : I → Bool) :
    (K.card:ℝ)*(2/11) + ((K \ S).card:ℝ)*(3/11) ≤ ∑ i ∈ K, distance S σ P i := by
  have h := sum_le_sum (s := K \ S)
    (fun i hi => distance_out (mem_sdiff.mp hi).2 σ P)
  have h' := sum_le_sum (s := K ∩ S) (fun i _ => distance_min S σ P i)
  rw [sum_const,nsmul_eq_mul] at h h'
  have hc : ((K \ S).card:ℝ) + (K ∩ S).card = K.card := by
    exact_mod_cast card_sdiff_add_card_inter K S
  rw [← sum_sdiff (show K ∩ S ⊆ K from inter_subset_left),sdiff_inter_self_left]
  linarith only [h,h',hc]


theorem one_large (S K P : Finset I) (σ : I → Bool) {i : I} (hi : i ∈ K) :
    (K.card:ℝ)*(2/11)+distance S σ P i-2/11 ≤ ∑ j ∈ K, distance S σ P j := by
  have h := single_le_sum (s := K) (f := fun j => distance S σ P j-2/11)
    (fun j _ => sub_nonneg.mpr (distance_min S σ P j)) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h]

/-- On a four-slot cut the preferred pattern has even cardinality.
Every odd corner must disagree with at least one of its four bits. -/
theorem Slots.four_distance (g : Slots raw p v S) (h : Coloring raw p v S σ)
    {K P : Finset I} (hk : (∑ i ∈ K, raw i) = 0) (hs : K.card = 4)
    (sub : K ⊆ S) (hp : P ⊆ K) (ho : Odd P.card) :
    1 ≤ ∑ i ∈ K, distance S σ P i := by
  have high : ∃ i ∈ K, 5/11 ≤ distance S σ P i := by
    by_contra! tiny
    have eq : P = K.filter (fun i => σ i) := by
      ext i
      rw [mem_filter]
      exact ⟨fun hi => ⟨hp hi,(small_distance (sub (hp hi)) (tiny i (hp hi))).mp hi⟩,
        fun hi => (small_distance (sub hi.1) (tiny i hi.1)).mpr hi.2⟩
    rw [eq,g.four h hk hs sub,Nat.odd_iff] at ho
    omega
  obtain ⟨i,hi,hcost⟩ := high
  have boost := one_large S K P σ hi
  rw [hs] at boost
  norm_num at boost
  linarith

/-- The full cut inequalities for the explicit 9/11, 3/11, 6/11
comparison vector. Five-slot cuts are the tight case for these values. -/
theorem Slots.cut_constraints (g : Slots raw p v S) (h : Coloring raw p v S σ) :
    CutConstraints raw (price S σ) := by
  refine ⟨price_range S σ,?_⟩
  intro K hk P hp ho
  rw [← split_distance hp]
  have hn : K.Nonempty := (card_pos.mp (show 0 < P.card by rw [Nat.odd_iff] at ho; omega)).mono hp
  have ht := distance_total S K P σ
  have h3 := dependent_size g.distinct g.nonzero hk hn
  have hard : 11 ≤ 2*K.card+3*(K \ S).card →
      1 ≤ ∑ i ∈ K, distance S σ P i := by
    intro bound
    have hb : (11:ℝ) ≤ 2*K.card + 3*(K \ S).card := by exact_mod_cast bound
    linarith only [ht,hb]
  by_cases h3' : K.card = 3
  · have h' := g.triple hk h3'
    exact hard (by omega)
  by_cases sub : K ⊆ S
  · by_cases h4 : K.card = 4
    · exact g.four_distance h hk h4 sub hp ho
    obtain ⟨j,hp',hv'⟩ := g.pair K hn hk (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp)
    have hex : ∃ i ∈ K, σ i = false := by
      have hne := h.partners g j
      cases h₁ : σ (p j)
      · exact ⟨_,hp',h₁⟩
      · exact ⟨_,hv',by cases h₂ : σ (v j) <;> simp_all⟩
    obtain ⟨i,hi,hn'⟩ := hex
    have h5 : (5:ℝ) ≤ K.card := by exact_mod_cast (show 5 ≤ K.card by omega)
    linarith only [one_large S K P σ hi,distance_negative hn' S P,h5]
  · have hpos : 0 < (K \ S).card := card_pos.mpr (sdiff_nonempty.mpr sub)
    exact hard (by omega)

def plus (σ : I → Bool) (p v : J → I) (j : J) := if σ (p j) then p j else v j
def minus (σ : I → Bool) (p v : J → I) (j : J) := if σ (p j) then v j else p j

omit [Module F A] in
theorem marked_swap (raw : I → A) (p v : J → I) (σ : I → Bool) :
    marked raw (plus σ p v) (minus σ p v) = marked raw p v := by
  funext j
  unfold marked plus minus
  split <;> simp [add_comm]

omit [Module F A] in
theorem oriented_difference (g : Slots raw p v S) (h : Coloring raw p v S σ) (j : J) :
    price S σ (plus σ p v j) - price S σ (minus σ p v j) = 6/11 := by
  have hn := h.partners g j
  cases hp : σ (p j) <;> cases hv : σ (v j) <;>
    simp_all [price,plus,minus,g.left j,g.right j] <;> norm_num

variable [Fintype I] [Fintype J] [Fintype V] [Fintype E]
    {G : MGraph V E} {edge : E ↪ I}

theorem orientation (hg : Cographic G edge raw) (g : Slots raw p v S)
    (h : Coloring raw p v S σ) (w : I → ℝ) (m : J → ℝ) (hm : ∀ j, 0 ≤ m j) :
    ∃ y : A →ₗ[F] F,
      (∑ i, w i*price S σ i) + (∑ j, m j*(6/11)) ≤
        score (augmented raw p v) (Sum.elim w m) y := by
  obtain ⟨y,hy⟩ := first_comparison hg (plus σ p v) (minus σ p v) 0 w m hm
    (g.cut_constraints h)
  simp only [linearPrice,LinearMap.zero_apply,maskedValue,↓reduceIte,
    oriented_difference g h,zero_add,augmented,marked_swap] at hy
  refine ⟨y,?_⟩
  unfold augmented
  linarith only [hy]


/-- Averaging the two complementary orientations restores the price of
each ordinary row exactly, regardless of the sign of its coefficient.
Each mark has already received the difference 9/11 − 3/11. -/
theorem bipartite_projection (hg : Cographic G edge raw) (g : Slots raw p v S)
    (h : Coloring raw p v S σ) (w : I → ℝ) (m : J → ℝ) (hm : ∀ j, 0 ≤ m j) :
    ∃ y : A →ₗ[F] F,
      (6/11)*((∑ i, w i) + ∑ j, m j) ≤ score (augmented raw p v) (Sum.elim w m) y := by
  obtain ⟨y,hy⟩ := orientation hg g h w m hm
  obtain ⟨z,hz⟩ := orientation hg g h.reverse w m hm
  have hcost : (∑ i, w i*price S σ i) + (∑ i, w i*price S (fun i => !(σ i)) i) =
      (∑ i, w i)*(12/11) := by
    rw [← sum_add_distrib,sum_mul]
    exact sum_congr rfl fun i _ => by rw [← mul_add,price_average]
  rw [← sum_mul] at hy hz
  rcases le_total (score (augmented raw p v) (Sum.elim w m) y)
    (score (augmented raw p v) (Sum.elim w m) z) with hle|hle
  · exact ⟨z,by linarith only [hy,hz,hcost,hle]⟩
  · exact ⟨y,by linarith only [hy,hz,hcost,hle]⟩

theorem signed_projection (hg : Cographic G edge raw) (g : Slots raw p v S)
    (h : Coloring raw p v S σ) (w : I → ℝ) (m : J → ℝ) (hm : ∀ j, 0 ≤ m j) :
    ∃ y : A →ₗ[F] F,
      (5453406/10000000)*((∑ i, w i) + ∑ j, m j) ≤
        score (augmented raw p v) (Sum.elim w m) y := by
  by_cases hsum : 0 ≤ (∑ i, w i) + ∑ j, m j
  · obtain ⟨y,hy⟩ := bipartite_projection hg g h w m hm
    exact ⟨y,(mul_le_mul_of_nonneg_right (by norm_num) hsum).trans hy⟩
  · refine ⟨0,?_⟩
    simp only [score,LinearMap.zero_apply,bit,zero_ne_one,↓reduceIte,mul_zero,sum_const_zero]
    linarith

/-- If no mark has a representation by slots of two different owners,
the partition into first and second slots is a two-colouring. -/
theorem unrepresented_projection (hg : Cographic G edge raw) (g : Slots raw p v S)
    (sep : ∀ j k, p j ≠ v k)
    (unique : ∀ j a b, a ∈ S → b ∈ S → raw a+raw b = marked raw p v j →
        ∃ k, (a = p k ∧ b = v k) ∨ (a = v k ∧ b = p k))
    (w : I → ℝ) (m : J → ℝ) (hm : ∀ j, 0 ≤ m j) :
    ∃ y : A →ₗ[F] F,
      (6/11)*((∑ i, w i) + ∑ j, m j) ≤ score (augmented raw p v) (Sum.elim w m) y := by
  let color := fun i => decide (∃ j, p j = i)
  have pos (j : J) : color (p j) = true := decide_eq_true ⟨j,rfl⟩
  have neg (j : J) : color (v j) = false :=
    decide_eq_false (by rintro ⟨k,h⟩; exact sep k j h)
  have h : Coloring raw p v S color := by
    intro j a b ha hb he
    obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := unique j a b ha hb he
    · rw [pos,neg]; decide
    · rw [neg,pos]; decide
  exact bipartite_projection hg g h w m hm

/-! ## Deriving the short-cut hypothesis from the occurrence graph -/

section Transversals

variable {T : Type} {left right : T → E}

/-- The graph formed by a transversal. The endpoint map need not be
injective and the edge choices can have different physical endpoints. -/
def traversal (G : MGraph V E) (left right : T → E) (choose : T → Bool) (u v : V) : Prop :=
  ∃ j, u ∈ G.ends (if choose j then left j else right j) ∧
       v ∈ G.ends (if choose j then left j else right j)

/-- Only reachability between endpoints of slot edges is needed.
Every transversal that spans the cities has this property. -/
def Spanning (G : MGraph V E) (edge : E ↪ I) (left right : T → E) (S : Finset I) : Prop :=
  ∀ choose : T → Bool, ∀ e, edge e ∈ S → ∀ u ∈ G.ends e, ∀ v ∈ G.ends e,
    Relation.ReflTransGen (traversal G left right choose) u v

omit [Fintype I] in
theorem crossing_group (hs : Spanning G edge left right S) (U : Finset V)
    (e : E) (he : edge e ∈ S) (hc : e ∈ G.cut U) :
    ∃ j, left j ∈ G.cut U ∧ right j ∈ G.cut U := by
  obtain ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩ := G.mem_cut.mp hc
  by_contra! avoid
  let choose := fun j => decide (left j ∉ G.cut U)
  have no_edge (j : T) : (if choose j then left j else right j) ∉ G.cut U := by
    by_cases h : left j ∈ G.cut U
    · simp [choose,h,avoid j h]
    · simp [choose,h]
  have path := hs choose e he u hu v hv
  have reach : ∀ a b, Relation.ReflTransGen (traversal G left right choose) a b →
      a ∈ U → b ∈ U := by
    intro a b w
    induction w with
    | refl => exact fun h => h
    | @tail b c _ step ih =>
      intro h
      obtain ⟨j,hb,hc⟩ := step
      by_contra hn
      exact no_edge j (G.mem_cut.mpr ⟨⟨b,hb,ih h⟩,c,hc,hn⟩)
  exact hv' (reach u v path hu')

omit [Fintype I] [Fintype J] in
theorem slots_of_transversals (hg : Cographic G edge raw) (hs : Spanning G edge left right S)
    (types : ∀ t, (∃ j, edge (left t) = p j ∧ edge (right t) = v j) ∨
      (edge (left t) ∉ S ∧ edge (right t) ∉ S ∧ left t ≠ right t))
    (hinj : Function.Injective raw) (hn : ∀ i, raw i ≠ 0)
    (hl : ∀ j, p j ∈ S) (hr : ∀ j, v j ∈ S) (hd : ∀ j, p j ≠ v j)
    (hoff : ∀ j i, marked raw p v j ≠ raw i) :
    Slots raw p v S := by
  refine ⟨hinj,hn,hl,hr,hd,hoff,?_⟩
  intro K hne hk hsmall
  have size := dependent_size hinj hn hk hne
  have hit : ∃ i ∈ K, i ∈ S := by
    by_contra! h
    have hz : K \ S = K := sdiff_eq_self_iff_disjoint.mpr (disjoint_left.mpr h)
    rw [hz] at hsmall
    omega
  obtain ⟨U,rfl⟩ := (hg K).mp hk
  obtain ⟨i,hi,hi'⟩ := hit
  obtain ⟨e,he,rfl⟩ := mem_map.mp hi
  obtain ⟨t,h₁,h₂⟩ := crossing_group hs U e hi' he
  rcases types t with ⟨j,hp,hv⟩|⟨h₃,h₄,h₅⟩
  · exact ⟨j,hp ▸ (mem_map.mpr ⟨_,h₁,rfl⟩),hv ▸ (mem_map.mpr ⟨_,h₂,rfl⟩)⟩
  · have hsub : ({edge (left t),edge (right t)} : Finset I) ⊆ (G.cut U).map edge \ S :=
      insert_subset (mem_sdiff.mpr ⟨(mem_map' edge).mpr h₁,h₃⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_map' edge).mpr h₂,h₄⟩))
    have hcard := (card_le_card hsub).trans hsmall
    rw [card_pair (edge.injective.ne h₅)] at hcard
    omega

end Transversals


/-! ## A fractional relaxation for arbitrary representations

Only the four-slot dependencies with an odd number of positive slots
need an additional allowance. Put a number a_i in [0,1] on each slot.
For each such four-set require two units on its four slots in total.
The multiplier on a mark decreases by the sum of its owners' two
allowances divided by eleven. Both ordinary prices are unchanged after
averaging. The choice a_i = 1/2 always works.
-/

section Fractional

variable {a : I → ℝ}

structure Allowance (raw : I → A) (p v : J → I) (S : Finset I) (σ : I → Bool)
    (a : I → ℝ) : Prop where
  opposite : ∀ j, σ (p j) ≠ σ (v j)
  range : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  four : ∀ K : Finset I, K ⊆ S → (∑ i ∈ K, raw i) = 0 → K.card = 4 →
    Odd (K.filter (fun i => σ i)).card → 2 ≤ ∑ i ∈ K, a i

omit [Fintype I] [Fintype J] [Module F A] in
theorem Allowance.reverse (h : Allowance raw p v S σ a) :
    Allowance raw p v S (fun i => !(σ i)) a := by
  refine ⟨fun j eq => h.opposite j (by simpa using congrArg Bool.not eq),h.range,?_⟩
  intro K sub hk hs ho
  apply h.four K sub hk hs
  have hh := card_filter_add_card_filter_not (s := K) (fun i => σ i = true)
  have eq : K.filter (fun i => (!σ i) = true) = K.filter (fun i => ¬σ i = true) := by
    ext i
    cases h₀ : σ i <;> simp [h₀]
  rw [eq] at ho
  rw [Nat.odd_iff] at ho ⊢
  omega

omit [Fintype I] [Fintype J] [Module F A] in
theorem half_allowance (raw : I → A) (opposite : ∀ j, σ (p j) ≠ σ (v j)) :
    Allowance raw p v S σ (fun _ => 1/2) := by
  refine ⟨opposite,fun i => by norm_num,?_⟩
  intro K _ _ hs _
  rw [sum_const,nsmul_eq_mul,hs]
  norm_num

def modified (S : Finset I) (σ : I → Bool) (a : I → ℝ) (i : I) :=
  if i ∈ S then (if σ i then (9-a i)/11 else (3+a i)/11) else (6/11 : ℝ)

def contribution (S : Finset I) (σ : I → Bool) (a : I → ℝ) (P : Finset I) (i : I) :=
  if i ∈ P then 1-modified S σ a i else modified S σ a i

omit [Fintype I] in
theorem contrib_bounds (S P : Finset I) (σ : I → Bool) (a : I → ℝ) (i : I)
    (h : 0 ≤ a i ∧ a i ≤ 1) :
    (0 ≤ modified S σ a i ∧ modified S σ a i ≤ 1) ∧
    2/11 ≤ contribution S σ a P i ∧
    (i ∉ S → 5/11 ≤ contribution S σ a P i) ∧
    (i ∈ S → (2+a i+(if σ i then 0 else 1))/11 ≤ contribution S σ a P i) ∧
    (i ∈ S → contribution S σ a P i < 5/11 → (i ∈ P ↔ σ i = true)) := by
  by_cases hi : i ∈ S <;> by_cases hp : i ∈ P <;> cases hc : σ i <;>
    simp [modified,contribution,hi,hp,hc] <;> constructor <;> constructor
  all_goals first | linarith [h.1,h.2] | (repeat' apply And.intro) <;> linarith [h.1,h.2]

omit [Fintype I] [Fintype J] [Module F A] in
theorem Allowance.total (h : Allowance raw p v S σ a) (K P : Finset I) :
    (K.card:ℝ)*(2/11)+((K \ S).card:ℝ)*(3/11) ≤ ∑ i ∈ K, contribution S σ a P i := by
  have h₁ := sum_le_sum (s := K \ S)
    (fun i hi => (contrib_bounds S P σ a i (h.range i)).2.2.1 (mem_sdiff.mp hi).2)
  have h₂ := sum_le_sum (s := K ∩ S)
    (fun i _ => (contrib_bounds S P σ a i (h.range i)).2.1)
  rw [sum_const,nsmul_eq_mul] at h₁ h₂
  have hc : ((K \ S).card:ℝ)+(K ∩ S).card = K.card := by
    exact_mod_cast card_sdiff_add_card_inter K S
  rw [← sum_sdiff (show K ∩ S ⊆ K from inter_subset_left),sdiff_inter_self_left]
  linarith only [h₁,h₂,hc]

omit [Fintype I] [Fintype J] [Module F A] in
theorem Allowance.boost (h : Allowance raw p v S σ a) {K : Finset I} (P : Finset I)
    {i : I} (hi : i ∈ K) :
    (K.card:ℝ)*(2/11)+contribution S σ a P i-2/11 ≤ ∑ j ∈ K, contribution S σ a P j := by
  have ht := single_le_sum (s := K) (f := fun j => contribution S σ a P j-2/11)
    (fun j _ => sub_nonneg.mpr (contrib_bounds S P σ a j (h.range j)).2.1) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

omit [Fintype I] [Fintype J] [Module F A] in
theorem Allowance.all_slots (h : Allowance raw p v S σ a) (g : Slots raw p v S)
    {K : Finset I} (hk : (∑ i ∈ K, raw i) = 0) (sub : K ⊆ S) (hne : K.Nonempty)
    (P : Finset I) :
    (2*(K.card:ℝ)+(∑ i ∈ K, a i)+1)/11 ≤ ∑ i ∈ K, contribution S σ a P i := by
  obtain ⟨j,hp,hv⟩ := g.pair K hne hk (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp)
  have hne' : ∃ i ∈ K, σ i = false := by
    have opp := h.opposite j
    cases h₁ : σ (p j)
    · exact ⟨_,hp,h₁⟩
    · exact ⟨_,hv,by cases h₂ : σ (v j) <;> simp_all⟩
  obtain ⟨i,hi,hn⟩ := hne'
  have h₁ := single_le_sum (s := K) (f := fun k => if σ k then (0:ℝ) else 1)
    (fun k _ => by split <;> norm_num) hi
  rw [hn] at h₁
  simp only [Bool.false_eq_true,↓reduceIte] at h₁
  have h₂ := sum_le_sum (s := K) (fun k hk =>
    (contrib_bounds S P σ a k (h.range k)).2.2.2.1 (sub hk))
  rw [← sum_div,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h₂
  linarith only [h₁,h₂]

omit [Fintype I] [Fintype J] in
theorem Allowance.cut_constraints (h : Allowance raw p v S σ a) (g : Slots raw p v S) :
    CutConstraints raw (modified S σ a) := by
  refine ⟨fun i => (contrib_bounds S ∅ σ a i (h.range i)).1,?_⟩
  intro K hk P hp ho
  have eq : (∑ i ∈ K, contribution S σ a P i) =
      (∑ i ∈ K \ P, modified S σ a i) + ∑ i ∈ P, (1-modified S σ a i) := by
    rw [← sum_sdiff hp]
    refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro i hi
      exact ite_eq_right (mem_sdiff.mp hi).2
    · intro i hi
      exact ite_eq_left hi
  rw [← eq]
  have hn : K.Nonempty := (card_pos.mp (show 0 < P.card by rw [Nat.odd_iff] at ho; omega)).mono hp
  have h3 := dependent_size g.distinct g.nonzero hk hn
  have hard : 11 ≤ 2*K.card+3*(K \ S).card →
      1 ≤ ∑ i ∈ K, contribution S σ a P i := by
    intro bound
    have hb : (11:ℝ) ≤ 2*K.card + 3*(K \ S).card := by exact_mod_cast bound
    linarith only [h.total K P,hb]
  by_cases h3' : K.card = 3
  · have h' := g.triple hk h3'
    exact hard (by omega)
  by_cases hsub : K ⊆ S
  · have allcost := h.all_slots g hk hsub hn P
    by_cases h4 : K.card = 4
    · by_cases hbig : ∃ i ∈ K, 5/11 ≤ contribution S σ a P i
      · obtain ⟨i,hi,h₀⟩ := hbig
        have boost := h.boost P hi
        rw [h4] at boost
        norm_num at boost
        linarith
      push Not at hbig
      have corner : P = K.filter (fun i => σ i) := by
        ext i
        rw [mem_filter]
        have test (h₁ : i ∈ K) :=
          (contrib_bounds S P σ a i (h.range i)).2.2.2.2 (hsub h₁) (hbig i h₁)
        exact ⟨fun hi => ⟨hp hi,(test (hp hi)).mp hi⟩,fun hi => (test hi.1).mpr hi.2⟩
      rw [corner] at ho
      have hcost := h.four K hsub hk h4 ho
      rw [h4] at allcost
      norm_num at allcost
      linarith only [allcost,hcost]
    have h5 : (5:ℝ) ≤ K.card := by exact_mod_cast (show 5 ≤ K.card by omega)
    have h0 := sum_nonneg (s := K) (fun i _ => (h.range i).1)
    linarith only [allcost,h5,h0]
  · have hpos : 0 < (K \ S).card := card_pos.mpr (sdiff_nonempty.mpr hsub)
    exact hard (by omega)


omit [Fintype I] [Fintype J] [Module F A] in
theorem Allowance.difference (h : Allowance raw p v S σ a) (g : Slots raw p v S) (j : J) :
    modified S σ a (plus σ p v j) - modified S σ a (minus σ p v j) =
      (6-a (p j)-a (v j))/11 := by
  have hn := h.opposite j
  cases hp : σ (p j) <;> cases hv : σ (v j) <;>
    simp_all [modified,plus,minus,g.left j,g.right j] <;> ring

omit [Fintype I] in
theorem modified_average (S : Finset I) (σ : I → Bool) (a : I → ℝ) (i : I) :
    modified S σ a i + modified S (fun j => !(σ j)) a i = 12/11 := by
  by_cases hi : i ∈ S <;> cases h : σ i <;> simp [modified,hi,h] <;> ring

theorem Allowance.orientation (h : Allowance raw p v S σ a)
    (hg : Cographic G edge raw) (g : Slots raw p v S) (w : I → ℝ) (m : J → ℝ)
    (hm : ∀ j, 0 ≤ m j) :
    ∃ y : A →ₗ[F] F, (∑ i, w i*modified S σ a i) +
      (∑ j, m j*((6-a (p j)-a (v j))/11)) ≤
      score (augmented raw p v) (Sum.elim w m) y := by
  obtain ⟨y,hy⟩ := first_comparison hg (plus σ p v) (minus σ p v) 0 w m hm
    (h.cut_constraints g)
  simp only [linearPrice,LinearMap.zero_apply,maskedValue,↓reduceIte,
    h.difference g,zero_add,augmented,marked_swap] at hy
  refine ⟨y,?_⟩
  unfold augmented
  linarith only [hy]

theorem fractional_projection (h : Allowance raw p v S σ a)
    (hg : Cographic G edge raw) (g : Slots raw p v S) (w : I → ℝ) (m : J → ℝ)
    (hm : ∀ j, 0 ≤ m j) :
    ∃ y : A →ₗ[F] F, (6/11)*((∑ i, w i)+∑ j, m j) -
      (∑ j, m j*(a (p j)+a (v j)))/11 ≤
      score (augmented raw p v) (Sum.elim w m) y := by
  obtain ⟨y,hy⟩ := h.orientation hg g w m hm
  obtain ⟨z,hz⟩ := h.reverse.orientation hg g w m hm
  have hcost : (∑ i, w i*modified S σ a i) + (∑ i, w i*modified S (fun i => !(σ i)) a i) =
      (∑ i, w i)*(12/11) := by
    rw [← sum_add_distrib,sum_mul]
    exact sum_congr rfl fun i _ => by rw [← mul_add,modified_average]
  have hmark : (∑ j, m j*((6-a (p j)-a (v j))/11)) =
      (6/11)*(∑ j, m j) - (∑ j, m j*(a (p j)+a (v j)))/11 := by
    rw [mul_sum,sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rcases le_total (score (augmented raw p v) (Sum.elim w m) y)
    (score (augmented raw p v) (Sum.elim w m) z) with hle|hle
  · exact ⟨z,by linarith only [hy,hz,hcost,hmark,hle]⟩
  · exact ⟨y,by linarith only [hy,hz,hcost,hmark,hle]⟩

theorem target_of_small_allowance (h : Allowance raw p v S σ a)
    (hg : Cographic G edge raw) (g : Slots raw p v S) (w : I → ℝ) (m : J → ℝ)
    (hm : ∀ j, 0 ≤ m j)
    (budget : (∑ j, m j*(a (p j)+a (v j))) ≤
      (12534/10000000)*((∑ i, w i)+∑ j, m j)) :
    ∃ y : A →ₗ[F] F, (5453406/10000000)*((∑ i, w i)+∑ j, m j) ≤
      score (augmented raw p v) (Sum.elim w m) y := by
  obtain ⟨y,hy⟩ := fractional_projection h hg g w m hm
  exact ⟨y,by linarith only [budget,hy]⟩

end Fractional


/-! ## From binary functionals to actual masks in the cover -/

section Masks
variable {T : Type}

def column (t : T) (r : T → F) : Bool := decide (r t = 1)

theorem xor_add (a b : F) :
    (decide (a=1) ^^ decide (b=1)) = decide (a+b=1) := by
  rcases binary a with h|h <;> rcases binary b with k|k <;>
    rw [h,k] <;> decide +kernel

theorem mask_as_sum (l : List T) (r : T → F) :
    Cover.mask column l r = decide ((l.map r).sum = 1) := by
  induction l with
  | nil => simp [Cover.mask]
  | cons t l ih =>
    simp only [Cover.mask,ih,List.map_cons,List.sum_cons,column,xor_add]

variable [Fintype T] [DecidableEq T]

def unit (t : T) : T → F := fun j => if t = j then 1 else 0

theorem sum_units (r : T → F) : (∑ t, r t • unit t) = r := by
  ext j
  simp [unit,smul_eq_mul]

theorem realize (y : (T → F) →ₗ[F] F) :
    ∃ l : List T, ∀ r, Cover.mask column l r = decide (y r = 1) := by
  let D := univ.filter (fun t => y (unit t) = 1)
  refine ⟨D.toList,fun r => ?_⟩
  have h : y r = (D.toList.map r).sum := by
    rw [← List.sum_toFinset r D.nodup_toList,toList_toFinset]
    calc
      _ = y (∑ t, r t • unit t) := congrArg y (sum_units r).symm
      _ = _ := by
        unfold D
        rw [map_sum,sum_filter]
        refine sum_congr rfl fun t _ => ?_
        rw [map_smul,smul_eq_mul]
        rcases binary (y (unit t)) with h|h <;> simp [h]
  rw [mask_as_sum,h]

end Masks

omit [Fintype I] [Fintype J] [Module F A] in
theorem Slots.injective (g : Slots raw p v S)
    (unique : Function.Injective (marked raw p v)) : Function.Injective (augmented raw p v) := by
  rintro (i|j) (k|l) h
  · exact congrArg Sum.inl (g.distinct h)
  · exact False.elim (g.off l i h.symm)
  · exact False.elim (g.off j k h)
  · exact congrArg Sum.inr (unique h)

omit [Fintype I] [Fintype J] in
theorem Slots.augmented_ne (g : Slots raw p v S) (t : I ⊕ J) : augmented raw p v t ≠ 0 := by
  cases t with
  | inl i => exact g.nonzero i
  | inr j =>
    intro h
    change raw (p j)+raw (v j) = 0 at h
    exact g.different j (g.distinct (add_right_cancel (h.trans (double_zero _).symm)))

section CoverProjection
variable {T M K : Type} [Fintype T] [DecidableEq T]
    {rows : I → (T → F)} {R : Cover.Rows M K (T → F)}

theorem enumerate_support (g : Slots rows p v S) (unique : Function.Injective (marked rows p v))
    (hord : ∀ r, r ≠ 0 → R.Ordinary r → ∃ i, rows i = r)
    (hmark : ∀ j, R.mark j ≠ 0 → ¬ R.Ordinary (R.mark j) → ∃ i, marked rows p v i = R.mark j)
    (f : (T → F) → ℚ)
    (hzero : ∀ r, ¬ R.Ordinary r → (∀ j, R.mark j ≠ r) → f r = 0) :
    (∑ r ∈ univ.erase 0, f r) = ∑ i : I ⊕ J, f (augmented rows p v i) := by
  rw [← sum_image (g.injective unique).injOn]
  symm
  apply sum_subset
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact mem_erase.mpr ⟨g.augmented_ne i,mem_univ _⟩
  · intro r hr hn
    have hne := (mem_erase.mp hr).1
    have noOrd : ¬R.Ordinary r := by
      intro h
      obtain ⟨i,hi⟩ := hord r hne h
      exact hn (mem_image.mpr ⟨Sum.inl i,mem_univ _,hi⟩)
    apply hzero r noOrd
    intro j he
    subst r
    obtain ⟨i,hi⟩ := hmark j hne noOrd
    exact hn (mem_image.mpr ⟨Sum.inr i,mem_univ _,hi⟩)

/-- A direct discharge of the cover's signed-projection obligation in the
bipartite case. All nonzero ordinary rows and all distinct additional
marks are enumerated once. -/
theorem cover_projection (hg : Cographic G edge rows)
    (g : Slots rows p v S) (h : Coloring rows p v S σ)
    (unique : Function.Injective (marked rows p v))
    (hord : ∀ r, r ≠ 0 → R.Ordinary r → ∃ i, rows i = r)
    (hmark : ∀ j, R.mark j ≠ 0 → ¬ R.Ordinary (R.mark j) → ∃ i, marked rows p v i = R.mark j) :
    Cover.ProjectionRat R (Cover.mask column) := by
  intro w hw hz
  let d := fun i => (w (rows i) : ℝ)
  let m := fun j => (w (marked rows p v j) : ℝ)
  have hm : ∀ j, 0 ≤ m j := by
    intro j
    have hnon : ¬R.Ordinary (marked rows p v j) := by
      intro hj
      obtain ⟨i,hi⟩ := hord _ (g.augmented_ne (Sum.inr j)) hj
      exact g.off j i hi.symm
    unfold m
    exact_mod_cast hw _ hnon
  obtain ⟨y,hy⟩ := signed_projection hg g h d m hm
  obtain ⟨l,hl⟩ := realize y
  refine ⟨l,?_⟩
  let f := fun r => if Cover.mask column l r then w r else 0
  have hf : ∀ r, ¬R.Ordinary r → (∀ j, R.mark j ≠ r) → f r = 0 := by
    intro r hn he
    simp [f,hz r hn he]
  change _ ≤ ∑ r ∈ univ.erase 0, f r
  rw [enumerate_support g unique hord hmark w hz,enumerate_support g unique hord hmark f hf]
  apply (Rat.cast_le (K := ℝ)).mp
  have ww (r : T → F) : (↑(f r) : ℝ) = (w r : ℝ)*bit (y r) := by
    by_cases hr : y r = 1 <;> simp [f,hl,bit,hr]
  simp only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,
    Rat.cast_ofNat,ww,Fintype.sum_sum_type,augmented,
    Sum.elim_inl,Sum.elim_inr]
  simpa only [d,m,score,Fintype.sum_sum_type,augmented,Sum.elim_inl,Sum.elim_inr] using hy



/-- In the bipartite case the tour conversion consumes no external
projection inequality. The mark equations on full binary rows entail
the individual coordinate equations. -/
theorem tour_of_bipartite_walls {n : ℕ} {W : Type} [Fintype M] [Fintype K]
    (hg : Cographic G edge rows)
    (g : Slots rows p v S) (h : Coloring rows p v S σ)
    (unique : Function.Injective (marked rows p v))
    (hord : ∀ r, r ≠ 0 → R.Ordinary r → ∃ i, rows i = r)
    (hmark : ∀ j, R.mark j ≠ 0 → ¬R.Ordinary (R.mark j) → ∃ i, marked rows p v i = R.mark j)
    (H : Cover.Groups n M K) (c : Cover.Edge n → ℝ)
    (hn : 3 ≤ n) (hc : IsMetric c) (hl : H.Loopless) (hs : Cover.Spans H Set.univ)
    (hm : H.Cheapest c) (hM : H.minimum c ≤ Cover.mu)
    (B : Cover.Basis W M T) (root : W) (hw : B.WallCertificate root)
    (hf : B.Fundamental R column) (hx : ∀ i, R.mark i = R.left i + R.right i)
    (he : ∀ j v, Even (mdeg (H.used (R.read (column j))) v))
    {lp : ℝ} (hcost : Cover.p*H.physical c + (2-3*Cover.p)*H.minimum c ≤ lp) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ lp + Cover.mu*(Cover.p-Cover.pHat) := by
  have hzero : ∀ j : T, column j 0 = false := by intro j; simp [column]
  have hx' : ∀ j i, column j (R.mark i) = (column j (R.left i) ^^ column j (R.right i)) := by
    intro j i
    rw [hx]
    exact (xor_add (R.left i j) (R.right i j)).symm
  exact H.tour_of_walls c hn hc hl hs hm hM B root R column hw hf hzero hx' he
    (cover_projection hg g h unique hord hmark) hcost

end CoverProjection

end Reservations.Extra
