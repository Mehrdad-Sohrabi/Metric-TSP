import TSPGap.Uncrossing

/-!
# The bad-contact budget at a spoke piece (§11, equation (piece))

At a reached piece `K` (a component of final children joined by links
strictly below the cutoff `h`), a contacted child `v` is *good* if
`b_v = x(v, V∖K) ≤ 0.790` and `K - v` is nonempty and connected by low links.
The draft (lines 4236–4274) bounds the spoke weight at a collection of
contacts without a good one by `k + L_K` with `k = 0.734` and
`L_K = 1.10 D_K + 0.55 ∑ (e(v) - 0.045)₊`, where
`D_K = e(K) + 2 x(high labels between children of K)`.

The arithmetic of that argument is in `Sites.Spokes` over `ℚ`. Here the
geometric inputs are proved from the subtour LP and the low graph:

* `sum_demand`: the cut identity `∑_{v ∈ K} d_v = 2 + D_K`, where
  `d_v = b_v + (high internal incidence at v)`;
* `articulation_bound`: one articulation `v` gives `2 d_v - e(v) ≤ D_K`
  (the cuts of the two sides of `K - v`);
* `leaf_bound`: a leaf branch `C` at `v` has `∑_{u ∈ C} d_u ≥ 1 - e(v)/2`
  (the cuts of `C` and `C ∪ v`);
* `two_leaves`: with two or more articulations in a connected low graph,
  two leaf branches at distinct articulations exist, disjoint from each
  other and from all articulations (an extremal argument in place of the
  block-cut tree);
* `articulations_bound`: `∑_{v ∈ A} (d_v - e(v)/2) ≤ D_K` for every set `A`
  of articulations;
* `piece_budget`: equation (piece) for any set of contacts without a good one.
-/
noncomputable section
namespace Reservations.Spokes.PieceBudget
open Finset TSPGap
open scoped Classical

/-! ### Low reachability inside a set of children -/

section Reach
variable {α : Type*} (low : α → α → Prop)

/-- A low link with both ends in `S`. -/
def Step (S : Finset α) (a b : α) : Prop := a ∈ S ∧ b ∈ S ∧ low a b

/-- Reachability by low links inside `S`. -/
def Reach (S : Finset α) : α → α → Prop := Relation.ReflTransGen (Step low S)

/-- `S` is connected by low links. -/
def Connected (S : Finset α) : Prop := ∀ a ∈ S, ∀ b ∈ S, Reach low S a b

/-- The low component of `w` inside `S`. -/
def comp (S : Finset α) (w : α) : Finset α := S.filter fun u => Reach low S w u

variable {low}

theorem Reach.mono {S T : Finset α} (h : S ⊆ T) {a b : α} (r : Reach low S a b) :
    Reach low T a b :=
  Relation.ReflTransGen.mono (fun _ _ st => ⟨h st.1,h st.2.1,st.2.2⟩) _ _ r

theorem Reach.trans {S : Finset α} {a b c : α} (r : Reach low S a b) (r' : Reach low S b c) :
    Reach low S a c :=
  Relation.ReflTransGen.trans r r'

theorem Reach.symm (hs : ∀ a b, low a b → low b a) {S : Finset α} {a b : α}
    (r : Reach low S a b) : Reach low S b a := by
  induction r with
  | refl => exact .refl
  | tail _ st ih => exact Relation.ReflTransGen.head ⟨st.2.1,st.1,hs _ _ st.2.2⟩ ih

theorem Reach.mem {S : Finset α} {a b : α} (r : Reach low S a b) :
    a = b ∨ (a ∈ S ∧ b ∈ S) := by
  induction r with
  | refl => exact .inl rfl
  | tail _ st ih =>
    rcases ih with rfl|⟨ha,_⟩
    · exact .inr ⟨st.1,st.2.1⟩
    · exact .inr ⟨ha,st.2.1⟩

theorem Reach.step {S : Finset α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) (h : low a b) :
    Reach low S a b :=
  Relation.ReflTransGen.single ⟨ha,hb,h⟩

variable [DecidableEq α]

/-- A low path inside `S` from `u ≠ a` either avoids `a`, or reaches a low
neighbour of `a` while avoiding `a`. -/
theorem Reach.first_hit {S : Finset α} {u t a : α} (r : Reach low S u t) (hu : u ≠ a) :
    Reach low (S.erase a) u t ∨
      ∃ y, Reach low (S.erase a) u y ∧ y ∈ S.erase a ∧ a ∈ S ∧ low y a := by
  induction r with
  | refl => exact .inl .refl
  | @tail t t' _ st ih =>
    rcases ih with h|h
    · have ht : t ∈ S.erase a := by
        rcases h.mem with e|⟨_,ht⟩
        · subst e
          exact mem_erase.mpr ⟨hu,st.1⟩
        · exact ht
      by_cases e : t' = a
      · subst e
        exact .inr ⟨t,h,ht,st.2.1,st.2.2⟩
      · exact .inl (.tail h ⟨ht,mem_erase.mpr ⟨e,st.2.1⟩,st.2.2⟩)
    · exact .inr h

omit [DecidableEq α] in
theorem mem_comp {S : Finset α} {w u : α} : u ∈ comp low S w ↔ u ∈ S ∧ Reach low S w u :=
  mem_filter

omit [DecidableEq α] in
theorem comp_sub (S : Finset α) (w : α) : comp low S w ⊆ S := filter_subset _ _

omit [DecidableEq α] in
theorem self_mem_comp {S : Finset α} {w : α} (hw : w ∈ S) : w ∈ comp low S w :=
  mem_comp.mpr ⟨hw,.refl⟩

omit [DecidableEq α] in
/-- No low link leaves a component inside `S`. -/
theorem comp_closed {S : Finset α} {w p q : α} (hp : p ∈ comp low S w) (hq : q ∈ S)
    (h : low p q) : q ∈ comp low S w := by
  obtain ⟨hp,r⟩ := mem_comp.mp hp
  exact mem_comp.mpr ⟨hq,r.tail ⟨hp,hq,h⟩⟩

/-- Some vertex outside `S - a`, avoided by `w`, exists for an articulation `a`. -/
theorem avoid_of_articulation (hs : ∀ a b, low a b → low b a) {K : Finset α} {a t : α}
    (art : ¬ Connected low (K.erase a)) :
    ∃ w ∈ K.erase a, ¬ Reach low (K.erase a) w t := by
  unfold Connected at art
  push Not at art
  obtain ⟨b,hb,b',hb',hn⟩ := art
  by_cases h : Reach low (K.erase a) b t
  · refine ⟨b',hb',fun h' => hn (h.trans (h'.symm hs))⟩
  · exact ⟨b,hb,h⟩

/-- The main step of the extremal argument. If `a` lies in the component of `w`
in `K - v`, every component of `K - a` avoiding `v` lies inside that component,
minus `a`. -/
theorem comp_inside (hs : ∀ a b, low a b → low b a) {K : Finset α} (conn : Connected low K)
    {v a w w' : α} (hv : v ∈ K) (hav : a ≠ v) (ha : Reach low (K.erase v) w a)
    (hw' : ¬ Reach low (K.erase a) w' v) :
    comp low (K.erase a) w' ⊆ (comp low (K.erase v) w).erase a := by
  intro u hu
  obtain ⟨huK,r⟩ := mem_comp.mp hu
  have hua : u ≠ a := (mem_erase.mp huK).1
  have huK' : u ∈ K := (mem_erase.mp huK).2
  have huv : u ≠ v := by
    rintro rfl
    exact hw' r
  rcases (conn u huK' v hv).first_hit hua with h|⟨y,hy,hyK,haK0,hya⟩
  · exact (hw' (r.trans h)).elim
  rcases hy.first_hit huv with h|⟨y',hy',hy'K,hvK,hy'v⟩
  · have hyv : y ≠ v := by
      rintro rfl
      exact hw' (r.trans hy)
    have hyK' : y ∈ K.erase v := mem_erase.mpr ⟨hyv,(mem_erase.mp hyK).2⟩
    have haK : a ∈ K.erase v := mem_erase.mpr ⟨hav,haK0⟩
    have h1 : Reach low (K.erase v) u a :=
      (h.mono (fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1,
        (mem_erase.mp (mem_erase.mp hz).2).2⟩)).tail ⟨hyK',haK,hya⟩
    refine mem_erase.mpr ⟨hua,mem_comp.mpr ⟨mem_erase.mpr ⟨huv,huK'⟩,ha.trans (h1.symm hs)⟩⟩
  · exact (hw' (r.trans ((hy'.mono (erase_subset _ _)).tail ⟨(mem_erase.mp hy'K).2,hvK,hy'v⟩))).elim

/-- No low link leaves the component of `w` in `K - v` except to `v`. -/
theorem comp_isolated {K : Finset α} {v w p q : α} (hp : p ∈ comp low (K.erase v) w)
    (hq : q ∈ K) (hqc : q ∉ comp low (K.erase v) w) (hqv : q ≠ v) : ¬ low p q :=
  fun h => hqc (comp_closed hp (mem_erase.mpr ⟨hqv,hq⟩) h)

/-- Two leaf branches at distinct articulations (lines 4259–4271). In a connected
low graph with two articulations in `A`, there are distinct `v₁, v₂ ∈ A` and
nonempty branches `C₁ ⊆ K - v₁`, `C₂ ⊆ K - v₂`, disjoint from each other and
from `A`, with no low link from `Cᵢ` to `K` outside `Cᵢ ∪ {vᵢ}`. -/
theorem two_leaves (hs : ∀ a b, low a b → low b a) {K A : Finset α} (conn : Connected low K)
    (hA : A ⊆ K) (art : ∀ a ∈ A, ¬ Connected low (K.erase a))
    {a₁ a₂ : α} (h₁ : a₁ ∈ A) (h₂ : a₂ ∈ A) (ne : a₁ ≠ a₂) :
    ∃ v₁ ∈ A, ∃ v₂ ∈ A, v₁ ≠ v₂ ∧ ∃ C₁ C₂ : Finset α,
      C₁.Nonempty ∧ C₂.Nonempty ∧ C₁ ⊆ K.erase v₁ ∧ C₂ ⊆ K.erase v₂ ∧
      Disjoint C₁ A ∧ Disjoint C₂ A ∧ Disjoint C₁ C₂ ∧
      (∀ p ∈ C₁, ∀ q ∈ K, q ∉ C₁ → q ≠ v₁ → ¬ low p q) ∧
      (∀ p ∈ C₂, ∀ q ∈ K, q ∉ C₂ → q ≠ v₂ → ¬ low p q) := by
  -- first leaf: a smallest branch at any articulation of `A`
  let F₁ := (A ×ˢ K).filter fun p : α × α => p.2 ≠ p.1
  have ne₁ : F₁.Nonempty := by
    obtain ⟨w,hw,_⟩ := avoid_of_articulation hs (t := a₁) (art a₁ h₁)
    exact ⟨(a₁,w),mem_filter.mpr ⟨mem_product.mpr ⟨h₁,(mem_erase.mp hw).2⟩,(mem_erase.mp hw).1⟩⟩
  obtain ⟨⟨v₁,w₁⟩,hp₁,min₁⟩ := exists_min_image F₁ (fun p => (comp low (K.erase p.1) p.2).card) ne₁
  obtain ⟨hp₁,hw₁v⟩ := mem_filter.mp hp₁
  obtain ⟨hv₁A,hw₁K⟩ := mem_product.mp hp₁
  simp only at hv₁A hw₁K hw₁v
  have hv₁K : v₁ ∈ K := hA hv₁A
  have hw₁ : w₁ ∈ K.erase v₁ := mem_erase.mpr ⟨hw₁v,hw₁K⟩
  set C₁ := comp low (K.erase v₁) w₁ with hC₁
  have dis₁ : Disjoint C₁ A := by
    refine disjoint_left.mpr fun a ha haA => ?_
    obtain ⟨haK,ra⟩ := mem_comp.mp ha
    have hav : a ≠ v₁ := (mem_erase.mp haK).1
    obtain ⟨w',hw',hn⟩ := avoid_of_articulation hs (t := v₁) (art a haA)
    have sub := comp_inside hs conn hv₁K hav ra hn
    have lt : (comp low (K.erase a) w').card < C₁.card :=
      lt_of_le_of_lt (card_le_card sub) (card_erase_lt_of_mem ha)
    have hm : (a,w') ∈ F₁ :=
      mem_filter.mpr ⟨mem_product.mpr ⟨haA,(mem_erase.mp hw').2⟩,(mem_erase.mp hw').1⟩
    exact absurd (min₁ _ hm) (not_le.mpr lt)
  -- second leaf: a smallest branch avoiding `v₁` at another articulation
  let F₂ := (A ×ˢ K).filter fun p : α × α =>
    p.1 ≠ v₁ ∧ p.2 ≠ p.1 ∧ ¬ Reach low (K.erase p.1) p.2 v₁
  have ne₂ : F₂.Nonempty := by
    obtain ⟨a,haA,hav⟩ : ∃ a ∈ A, a ≠ v₁ := by
      by_cases e : a₁ = v₁
      · exact ⟨a₂,h₂,fun h => ne (e.trans h.symm)⟩
      · exact ⟨a₁,h₁,e⟩
    obtain ⟨w,hw,hn⟩ := avoid_of_articulation hs (t := v₁) (art a haA)
    exact ⟨(a,w),mem_filter.mpr ⟨mem_product.mpr ⟨haA,(mem_erase.mp hw).2⟩,
      hav,(mem_erase.mp hw).1,hn⟩⟩
  obtain ⟨⟨v₂,w₂⟩,hp₂,min₂⟩ := exists_min_image F₂ (fun p => (comp low (K.erase p.1) p.2).card) ne₂
  obtain ⟨hp₂,hv₂₁,hw₂v,hn₂⟩ := mem_filter.mp hp₂
  obtain ⟨hv₂A,hw₂K⟩ := mem_product.mp hp₂
  simp only at hv₂A hw₂K hv₂₁ hw₂v hn₂
  have hv₂K : v₂ ∈ K := hA hv₂A
  have hw₂ : w₂ ∈ K.erase v₂ := mem_erase.mpr ⟨hw₂v,hw₂K⟩
  set C₂ := comp low (K.erase v₂) w₂ with hC₂
  have v₁C₂ : v₁ ∉ C₂ := fun h => hn₂ (mem_comp.mp h).2
  have dis₂ : Disjoint C₂ A := by
    refine disjoint_left.mpr fun a ha haA => ?_
    obtain ⟨haK,ra⟩ := mem_comp.mp ha
    have hav : a ≠ v₂ := (mem_erase.mp haK).1
    have ha₁ : a ≠ v₁ := fun e => v₁C₂ (e ▸ ha)
    obtain ⟨w',hw',hn⟩ := avoid_of_articulation hs (t := v₂) (art a haA)
    have sub := comp_inside hs conn hv₂K hav ra hn
    have hn' : ¬ Reach low (K.erase a) w' v₁ := fun r =>
      v₁C₂ (mem_of_mem_erase (sub (mem_comp.mpr ⟨mem_erase.mpr ⟨fun e => ha₁ e.symm,hv₁K⟩,r⟩)))
    have lt : (comp low (K.erase a) w').card < C₂.card :=
      lt_of_le_of_lt (card_le_card sub) (card_erase_lt_of_mem ha)
    have hm : (a,w') ∈ F₂ :=
      mem_filter.mpr ⟨mem_product.mpr ⟨haA,(mem_erase.mp hw').2⟩,ha₁,(mem_erase.mp hw').1,hn'⟩
    exact absurd (min₂ _ hm) (not_le.mpr lt)
  have hv₁₂ : v₁ ≠ v₂ := fun e => hv₂₁ e.symm
  have dis : Disjoint C₁ C₂ := by
    refine disjoint_left.mpr fun u hu₁ hu₂ => ?_
    obtain ⟨_,r₁⟩ := mem_comp.mp hu₁
    obtain ⟨_,r₂⟩ := mem_comp.mp hu₂
    -- a low neighbour `y` of `v₁` in `C₁`
    obtain ⟨y,ry,hyK,_,hyv⟩ : ∃ y, Reach low (K.erase v₁) w₁ y ∧ y ∈ K.erase v₁ ∧ v₁ ∈ K ∧
        low y v₁ := by
      rcases (conn w₁ hw₁K v₁ hv₁K).first_hit hw₁v with h|h
      · rcases h.mem with e|⟨_,hv⟩
        · exact (hw₁v e).elim
        · exact ((mem_erase.mp hv).1 rfl).elim
      · exact h
    have huy : Reach low (K.erase v₁) u y := (r₁.symm hs).trans ry
    have hu₂v : u ≠ v₂ := fun e => disjoint_left.mp dis₁ hu₁ (e ▸ hv₂A)
    have hyC₁ : y ∈ C₁ := mem_comp.mpr ⟨hyK,ry⟩
    have hy₂ : y ≠ v₂ := fun e => disjoint_left.mp dis₁ hyC₁ (e ▸ hv₂A)
    rcases huy.first_hit hu₂v with h|⟨y',hy',hy'K,hv₂K',hy'v⟩
    · have huv₁ : Reach low (K.erase v₂) u v₁ :=
        (h.mono (fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1,
          (mem_erase.mp (mem_erase.mp hz).2).2⟩)).tail
          ⟨mem_erase.mpr ⟨hy₂,(mem_erase.mp hyK).2⟩,mem_erase.mpr ⟨hv₁₂,hv₁K⟩,hyv⟩
      exact hn₂ (r₂.trans huv₁)
    · have : v₂ ∈ C₁ := mem_comp.mpr ⟨hv₂K',r₁.trans ((hy'.mono (erase_subset _ _)).tail
        ⟨(mem_erase.mp hy'K).2,hv₂K',hy'v⟩)⟩
      exact disjoint_left.mp dis₁ this hv₂A
  refine ⟨v₁,hv₁A,v₂,hv₂A,hv₁₂,C₁,C₂,⟨w₁,self_mem_comp hw₁⟩,⟨w₂,self_mem_comp hw₂⟩,
    comp_sub _ _,comp_sub _ _,dis₁,dis₂,dis,?_,?_⟩
  · intro p hp q hq hqc hqv
    exact comp_isolated hp hq hqc hqv
  · intro p hp q hq hqc hqv
    exact comp_isolated hp hq hqc hqv

end Reach

/-! ### The LP side -/

section LP
variable {n : ℕ} (x : Sym2 (Fin n) → ℝ)

/-- The cities of a family of children. -/
def cities (P : Finset (Finset (Fin n))) : Finset (Fin n) := P.biUnion id

/-- Pairwise disjoint children. -/
def Disjointed (P : Finset (Finset (Fin n))) : Prop :=
  ∀ v ∈ P, ∀ w ∈ P, v ≠ w → Disjoint v w

/-- The excess `e(A) = x(δ(A)) - 2`. -/
def excess (A : Finset (Fin n)) : ℝ := cutSum x A - 2

variable {x}

theorem mem_cities {P : Finset (Finset (Fin n))} {c : Fin n} :
    c ∈ cities P ↔ ∃ v ∈ P, c ∈ v := by
  simp [cities]

theorem cities_mono {P Q : Finset (Finset (Fin n))} (h : P ⊆ Q) : cities P ⊆ cities Q :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem pairSum_cities_left {P : Finset (Finset (Fin n))} (hd : Disjointed P)
    (T : Finset (Fin n)) : pairSum x (cities P) T = ∑ v ∈ P, pairSum x v T := by
  unfold pairSum cities
  rw [sum_biUnion]
  · rfl
  · intro v hv w hw ne
    exact hd v hv w hw ne

theorem pairSum_cities_right {P : Finset (Finset (Fin n))} (hd : Disjointed P)
    (T : Finset (Fin n)) : pairSum x T (cities P) = ∑ v ∈ P, pairSum x T v := by
  rw [pairSum_comm,pairSum_cities_left hd]
  exact sum_congr rfl fun v _ => pairSum_comm x v T

/-- The data of a piece: its children, the low links between children, and the
mass of the high labels between two children. Two children that are not low
neighbours carry only high mass. -/
structure Setting (n : ℕ) (x : Sym2 (Fin n) → ℝ) where
  K : Finset (Finset (Fin n))
  low : Finset (Fin n) → Finset (Fin n) → Prop
  high : Finset (Fin n) → Finset (Fin n) → ℝ
  disjoint : Disjointed K
  nonempty : ∀ v ∈ K, v.Nonempty
  proper : cities K ≠ univ
  low_symm : ∀ v w, low v w → low w v
  high_nn : ∀ v w, 0 ≤ high v w
  high_symm : ∀ v w, high v w = high w v
  only_high : ∀ v ∈ K, ∀ w ∈ K, v ≠ w → ¬ low v w → pairSum x v w = high v w

namespace Setting
variable (S : Setting n x)

/-- `b_v = x(v, V ∖ K)`. -/
def out (v : Finset (Fin n)) : ℝ := pairSum x v (cities S.K)ᶜ
/-- The high internal incidence at `v`. -/
def inner (v : Finset (Fin n)) : ℝ := ∑ w ∈ S.K.erase v, S.high v w
/-- `d_v = b_v + (high internal incidence)`. -/
def demand (v : Finset (Fin n)) : ℝ := S.out v + S.inner v
/-- `D_K = e(K) + 2 x(high labels between children of K)`. -/
def D : ℝ := excess x (cities S.K) + ∑ v ∈ S.K, S.inner v

variable {S}

theorem disjointed_sub {P : Finset (Finset (Fin n))} (h : P ⊆ S.K) : Disjointed P :=
  fun v hv w hw ne => S.disjoint v (h hv) w (h hw) ne

theorem compl_cities {P : Finset (Finset (Fin n))} (hP : P ⊆ S.K) :
    (cities P)ᶜ = (cities S.K)ᶜ ∪ cities (S.K \ P) := by
  ext c
  simp only [mem_compl,mem_union,mem_cities,mem_sdiff]
  constructor
  · intro h
    by_cases hc : ∃ w ∈ S.K, c ∈ w
    · obtain ⟨w,hw,hcw⟩ := hc
      exact .inr ⟨w,⟨hw,fun hwP => h ⟨w,hwP,hcw⟩⟩,hcw⟩
    · exact .inl hc
  · rintro (h|⟨w,⟨hw,hwP⟩,hcw⟩) ⟨p,hp,hcp⟩
    · exact h ⟨p,hP hp,hcp⟩
    · have ne : p ≠ w := fun e => hwP (e ▸ hp)
      exact disjoint_left.mp (S.disjoint p (hP hp) w hw ne) hcp hcw

/-- The cut of a subfamily, child by child. -/
theorem cut_family {P : Finset (Finset (Fin n))} (hP : P ⊆ S.K) :
    cutSum x (cities P) =
      ∑ p ∈ P, S.out p + ∑ p ∈ P, ∑ w ∈ S.K \ P, pairSum x p w := by
  have dis : Disjoint (cities S.K)ᶜ (cities (S.K \ P)) :=
    disjoint_left.mpr fun c hc hc' => mem_compl.mp hc (cities_mono sdiff_subset hc')
  rw [cutSum_eq_pairSum,S.compl_cities hP,pairSum_cities_left (disjointed_sub hP),
    ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [pairSum_union_right x p dis,pairSum_cities_right (disjointed_sub sdiff_subset)]
  rfl

theorem cut_all : cutSum x (cities S.K) = ∑ v ∈ S.K, S.out v := by
  rw [S.cut_family subset_rfl,sdiff_self]
  simp

theorem cut_one {v : Finset (Fin n)} (hv : v ∈ S.K) :
    cutSum x v = S.out v + ∑ w ∈ S.K.erase v, pairSum x v w := by
  have h := S.cut_family (singleton_subset_iff.mpr hv)
  rw [show cities {v} = v by simp [cities],sum_singleton,sum_singleton,
    sdiff_singleton_eq_erase] at h
  exact h

/-- The cut identity `∑_{v ∈ K} d_v = 2 + D_K`. -/
theorem sum_demand : ∑ v ∈ S.K, S.demand v = 2 + S.D := by
  unfold demand D excess
  rw [sum_add_distrib,cut_all]
  ring

theorem inner_nn (v : Finset (Fin n)) : 0 ≤ S.inner v :=
  sum_nonneg fun _ _ => S.high_nn _ _

theorem demand_nn (hx : x ∈ subtourLP n) (v : Finset (Fin n)) : 0 ≤ S.demand v :=
  add_nonneg (pairSum_nonneg hx.1 _ _) (S.inner_nn v)

theorem out_le_demand (v : Finset (Fin n)) : S.out v ≤ S.demand v :=
  le_add_of_nonneg_right (S.inner_nn v)

theorem cities_nonempty {P : Finset (Finset (Fin n))} (hP : P ⊆ S.K) (hne : P.Nonempty) :
    (cities P).Nonempty := by
  obtain ⟨v,hv⟩ := hne
  obtain ⟨c,hc⟩ := S.nonempty v (hP hv)
  exact ⟨c,mem_cities.mpr ⟨v,hv,hc⟩⟩

/-- A subfamily missing some child of `K` is a proper set of cities. -/
theorem cities_ne_univ {P : Finset (Finset (Fin n))} (hP : P ⊆ S.K) {r : Finset (Fin n)}
    (hr : r ∈ S.K) (hrP : r ∉ P) : cities P ≠ univ := by
  intro e
  obtain ⟨c,hc⟩ := S.nonempty r hr
  have : c ∈ cities P := e ▸ mem_univ c
  obtain ⟨p,hp,hcp⟩ := mem_cities.mp this
  have ne : p ≠ r := fun e => hrP (e ▸ hp)
  exact disjoint_left.mp (S.disjoint p (hP hp) r hr ne) hcp hc

theorem two_le_cut (hx : x ∈ subtourLP n) {P : Finset (Finset (Fin n))} (hP : P ⊆ S.K)
    (hne : P.Nonempty) (hu : cities P ≠ univ) : 2 ≤ cutSum x (cities P) :=
  hx.2.2 _ (S.cities_nonempty hP hne) hu

theorem D_nn (hx : x ∈ subtourLP n) (hK : S.K.Nonempty) : 0 ≤ S.D := by
  have h := S.two_le_cut hx subset_rfl hK S.proper
  have hi : 0 ≤ ∑ v ∈ S.K, S.inner v := sum_nonneg fun v _ => S.inner_nn v
  unfold D excess
  linarith

theorem excess_nn (hx : x ∈ subtourLP n) {v : Finset (Fin n)} (hv : v ∈ S.K) :
    0 ≤ excess x v := by
  have hu : v ≠ univ := fun e => S.proper (univ_subset_iff.mp
    (e ▸ (subset_biUnion_of_mem id hv : v ⊆ cities S.K)))
  have := hx.2.2 v (S.nonempty v hv) hu
  unfold excess
  linarith

/-- One articulation: the cuts of the two sides of `K - v` give
`2 d_v - e(v) ≤ D_K` (lines 4252–4258). -/
theorem articulation_bound (hx : x ∈ subtourLP n) {v : Finset (Fin n)} (hv : v ∈ S.K)
    {P Q : Finset (Finset (Fin n))} (hPQ : P ∪ Q = S.K.erase v) (hd : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (sep : ∀ p ∈ P, ∀ q ∈ Q, ¬ S.low p q) :
    2 * S.demand v ≤ S.D + excess x v := by
  have hPe : P ⊆ S.K.erase v := hPQ ▸ subset_union_left
  have hQe : Q ⊆ S.K.erase v := hPQ ▸ subset_union_right
  have hPK : P ⊆ S.K := hPe.trans (erase_subset _ _)
  have hQK : Q ⊆ S.K := hQe.trans (erase_subset _ _)
  have vP : v ∉ P := fun h => (mem_erase.mp (hPe h)).1 rfl
  have vQ : v ∉ Q := fun h => (mem_erase.mp (hQe h)).1 rfl
  have hKP : S.K \ P = insert v Q := by
    ext w
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨hw,hwP⟩
      by_cases e : w = v
      · exact .inl e
      · have : w ∈ P ∪ Q := hPQ ▸ mem_erase.mpr ⟨e,hw⟩
        exact .inr ((mem_union.mp this).resolve_left hwP)
    · rintro (rfl|hw)
      · exact ⟨hv,vP⟩
      · exact ⟨hQK hw,disjoint_right.mp hd hw⟩
  have hKQ : S.K \ Q = insert v P := by
    ext w
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨hw,hwQ⟩
      by_cases e : w = v
      · exact .inl e
      · have : w ∈ P ∪ Q := hPQ ▸ mem_erase.mpr ⟨e,hw⟩
        exact .inr ((mem_union.mp this).resolve_right hwQ)
    · rintro (rfl|hw)
      · exact ⟨hv,vQ⟩
      · exact ⟨hPK hw,disjoint_left.mp hd hw⟩
  -- the two cuts
  have cP := S.cut_family hPK
  have cQ := S.cut_family hQK
  rw [hKP] at cP
  rw [hKQ] at cQ
  simp only [sum_insert vQ,sum_insert vP,sum_add_distrib] at cP cQ
  have tP := S.two_le_cut hx hPK hP (S.cities_ne_univ hPK hv vP)
  have tQ := S.two_le_cut hx hQK hQ (S.cities_ne_univ hQK hv vQ)
  -- the whole piece and the child `v`
  have sK : ∀ f : Finset (Fin n) → ℝ, ∑ w ∈ S.K, f w = f v + ∑ p ∈ P, f p + ∑ q ∈ Q, f q := by
    intro f
    rw [← add_sum_erase _ _ hv,← hPQ,sum_union hd,add_assoc]
  have sE : ∀ f : Finset (Fin n) → ℝ, ∑ w ∈ S.K.erase v, f w = ∑ p ∈ P, f p + ∑ q ∈ Q, f q := by
    intro f
    rw [← hPQ,sum_union hd]
  have cK := S.cut_all
  rw [sK] at cK
  have cv := S.cut_one hv
  rw [sE] at cv
  -- low-free mass between the sides is high
  have hPQh : ∑ p ∈ P, ∑ q ∈ Q, pairSum x p q = ∑ p ∈ P, ∑ q ∈ Q, S.high p q :=
    sum_congr rfl fun p hp => sum_congr rfl fun q hq =>
      S.only_high p (hPK hp) q (hQK hq) (fun e => disjoint_left.mp hd hp (e ▸ hq)) (sep p hp q hq)
  have hQPh : ∑ q ∈ Q, ∑ p ∈ P, pairSum x q p = ∑ p ∈ P, ∑ q ∈ Q, S.high p q := by
    rw [sum_comm]
    exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => by
      rw [pairSum_comm]
      exact S.only_high p (hPK hp) q (hQK hq) (fun e => disjoint_left.mp hd hp (e ▸ hq))
        (sep p hp q hq)
  have hPv : ∑ p ∈ P, pairSum x p v = ∑ p ∈ P, pairSum x v p :=
    sum_congr rfl fun p _ => pairSum_comm x p v
  have hQv : ∑ q ∈ Q, pairSum x q v = ∑ q ∈ Q, pairSum x v q :=
    sum_congr rfl fun q _ => pairSum_comm x q v
  -- the high incidences at the two sides
  have iP : ∀ p ∈ P, S.high p v + ∑ q ∈ Q, S.high p q ≤ S.inner p := by
    intro p hp
    have sub : insert v Q ⊆ S.K.erase p := by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact mem_erase.mpr ⟨fun e => vP (e ▸ hp),hv⟩
      · exact mem_erase.mpr ⟨fun e => disjoint_left.mp hd hp (e ▸ hw),hQK hw⟩
    have := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => S.high_nn p w)
    rw [sum_insert vQ] at this
    exact this
  have iQ : ∀ q ∈ Q, S.high q v + ∑ p ∈ P, S.high q p ≤ S.inner q := by
    intro q hq
    have sub : insert v P ⊆ S.K.erase q := by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact mem_erase.mpr ⟨fun e => vQ (e ▸ hq),hv⟩
      · exact mem_erase.mpr ⟨fun e => disjoint_left.mp hd hw (e ▸ hq),hPK hw⟩
    have := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => S.high_nn q w)
    rw [sum_insert vP] at this
    exact this
  have sumP := sum_le_sum iP
  have sumQ := sum_le_sum iQ
  rw [sum_add_distrib] at sumP sumQ
  have hQP' : ∑ q ∈ Q, ∑ p ∈ P, S.high q p = ∑ p ∈ P, ∑ q ∈ Q, S.high p q := by
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => S.high_symm q p
  have hv' : S.inner v = ∑ p ∈ P, S.high p v + ∑ q ∈ Q, S.high q v := by
    unfold inner
    rw [sE]
    congr 1
    · exact sum_congr rfl fun p _ => S.high_symm v p
    · exact sum_congr rfl fun q _ => S.high_symm v q
  have sI := sK S.inner
  unfold demand D excess
  rw [sI]
  linarith

/-- A leaf branch `C` at `v`, with some child outside `C ∪ {v}`: the cuts of `C`
and `C ∪ {v}` give `∑_{u ∈ C} d_u ≥ 1 - e(v)/2` (lines 4263–4268). -/
theorem leaf_bound (hx : x ∈ subtourLP n) {v : Finset (Fin n)} (hv : v ∈ S.K)
    {C : Finset (Finset (Fin n))} (hC : C ⊆ S.K.erase v) (hne : C.Nonempty)
    (iso : ∀ p ∈ C, ∀ q ∈ S.K, q ∉ C → q ≠ v → ¬ S.low p q)
    {r : Finset (Fin n)} (hr : r ∈ S.K) (hrC : r ∉ C) (hrv : r ≠ v) :
    1 - excess x v / 2 ≤ ∑ p ∈ C, S.demand p := by
  have hCK : C ⊆ S.K := hC.trans (erase_subset _ _)
  have vC : v ∉ C := fun h => (mem_erase.mp (hC h)).1 rfl
  have hvCK : insert v C ⊆ S.K := insert_subset hv hCK
  set R := S.K \ insert v C with hR
  have vR : v ∉ R := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hKC : S.K \ C = insert v R := by
    ext w
    simp only [hR,mem_sdiff,mem_insert]
    constructor
    · rintro ⟨hw,hwC⟩
      by_cases e : w = v
      · exact .inl e
      · exact .inr ⟨hw,fun h => h.elim e hwC⟩
    · rintro (rfl|⟨hw,hn⟩)
      · exact ⟨hv,vC⟩
      · exact ⟨hw,fun h => hn (.inr h)⟩
  have hEr : S.K.erase v = C ∪ R := by
    ext w
    simp only [hR,mem_erase,mem_union,mem_sdiff,mem_insert]
    constructor
    · rintro ⟨e,hw⟩
      by_cases hwC : w ∈ C
      · exact .inl hwC
      · exact .inr ⟨hw,fun h => h.elim e hwC⟩
    · rintro (hw|⟨hw,hn⟩)
      · exact ⟨fun e => vC (e ▸ hw),hCK hw⟩
      · exact ⟨fun e => hn (.inl e),hw⟩
  have dCR : Disjoint C R := disjoint_left.mpr fun w hw hw' =>
    (mem_sdiff.mp hw').2 (mem_insert_of_mem hw)
  -- the cut of `C`
  have cC := S.cut_family hCK
  rw [hKC] at cC
  simp only [sum_insert vR,sum_add_distrib] at cC
  -- the cut of `C ∪ {v}`
  have cCv := S.cut_family hvCK
  rw [← hR] at cCv
  simp only [sum_insert vC] at cCv
  -- the cut of `v`
  have cv := S.cut_one hv
  rw [hEr,sum_union dCR] at cv
  -- the mass from `C` to the rest of `K` is high
  have hCR : ∑ p ∈ C, ∑ w ∈ R, pairSum x p w = ∑ p ∈ C, ∑ w ∈ R, S.high p w :=
    sum_congr rfl fun p hp => sum_congr rfl fun w hw => by
      have hwK := (mem_sdiff.mp hw).1
      have hwn := (mem_sdiff.mp hw).2
      exact S.only_high p (hCK hp) w hwK (fun e => hwn (e ▸ mem_insert_of_mem hp))
        (iso p hp w hwK (fun h => hwn (mem_insert_of_mem h)) (fun e => hwn (e ▸ mem_insert_self _ _)))
  have hin : ∀ p ∈ C, ∑ w ∈ R, S.high p w ≤ S.inner p := by
    intro p hp
    refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) (fun w _ _ => S.high_nn p w)
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ mem_insert_of_mem hp),
      (mem_sdiff.mp hw).1⟩
  have hvp : ∑ p ∈ C, pairSum x p v = ∑ p ∈ C, pairSum x v p :=
    sum_congr rfl fun p _ => pairSum_comm x p v
  have tC := S.two_le_cut hx hCK hne (S.cities_ne_univ hCK hv vC)
  have tCv := S.two_le_cut hx hvCK (insert_nonempty _ _)
    (S.cities_ne_univ hvCK hr (fun h => (mem_insert.mp h).elim hrv hrC))
  have sin := sum_le_sum hin
  have hd : ∑ p ∈ C, S.demand p = ∑ p ∈ C, S.out p + ∑ p ∈ C, S.inner p := by
    unfold demand
    rw [sum_add_distrib]
  unfold excess
  rw [hd]
  linarith

/-- The articulation budget (lines 4249–4273): over any set `A` of contacted
articulations, `∑_{v ∈ A} (d_v - e(v)/2) ≤ D_K`. -/
theorem articulations_bound (hx : x ∈ subtourLP n) (hK : S.K.Nonempty)
    (conn : Connected S.low S.K) {A : Finset (Finset (Fin n))} (hA : A ⊆ S.K)
    (art : ∀ a ∈ A, ¬ Connected S.low (S.K.erase a)) :
    ∑ v ∈ A, (S.demand v - excess x v / 2) ≤ S.D := by
  have Dn := S.D_nn hx hK
  by_cases two : ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂
  · obtain ⟨a₁,h₁,a₂,h₂,ne⟩ := two
    obtain ⟨v₁,hv₁,v₂,hv₂,ne₁₂,C₁,C₂,n₁,n₂,s₁,s₂,d₁,d₂,d₁₂,i₁,i₂⟩ :=
      two_leaves S.low_symm conn hA art h₁ h₂ ne
    have l₁ := S.leaf_bound hx (hA hv₁) s₁ n₁ i₁ (hA hv₂)
      (fun h => disjoint_left.mp d₁ h hv₂) (fun e => ne₁₂ e.symm)
    have l₂ := S.leaf_bound hx (hA hv₂) s₂ n₂ i₂ (hA hv₁)
      (fun h => disjoint_left.mp d₂ h hv₁) ne₁₂
    have hC₁K : C₁ ⊆ S.K := s₁.trans (erase_subset _ _)
    have hC₂K : C₂ ⊆ S.K := s₂.trans (erase_subset _ _)
    have dis : Disjoint (C₁ ∪ C₂) A := disjoint_union_left.mpr ⟨d₁,d₂⟩
    have sub : C₁ ∪ C₂ ∪ A ⊆ S.K := union_subset (union_subset hC₁K hC₂K) hA
    have le := sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => S.demand_nn hx w)
    rw [sum_union dis,sum_union d₁₂,S.sum_demand] at le
    have he : excess x v₁ + excess x v₂ ≤ ∑ v ∈ A, excess x v := by
      have := sum_le_sum_of_subset_of_nonneg (show {v₁,v₂} ⊆ A from insert_subset hv₁
        (singleton_subset_iff.mpr hv₂)) (fun w hw _ => S.excess_nn hx (hA hw))
      rwa [sum_pair ne₁₂] at this
    rw [sum_sub_distrib,← sum_div]
    linarith
  · push Not at two
    rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simpa using Dn
    have hA1 : A = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha,fun b hb => two b hb a ha⟩
    subst hA1
    rw [sum_singleton]
    have haK : a ∈ S.K := hA (mem_singleton_self a)
    -- the two sides of `K - a`
    have art' := art a (mem_singleton_self a)
    unfold Connected at art'
    push Not at art'
    obtain ⟨b,hb,b',hb',hn⟩ := art'
    set P := comp S.low (S.K.erase a) b with hP
    set Q := S.K.erase a \ P with hQ
    have hPQ : P ∪ Q = S.K.erase a := union_sdiff_of_subset (comp_sub _ _)
    have hd : Disjoint P Q := disjoint_sdiff
    have hPn : P.Nonempty := ⟨b,self_mem_comp hb⟩
    have hQn : Q.Nonempty := ⟨b',mem_sdiff.mpr ⟨hb',fun h => hn (mem_comp.mp h).2⟩⟩
    have sep : ∀ p ∈ P, ∀ q ∈ Q, ¬ S.low p q := fun p hp q hq h =>
      (mem_sdiff.mp hq).2 (comp_closed hp (mem_sdiff.mp hq).1 h)
    have := S.articulation_bound hx haK hPQ hd hPn hQn sep
    linarith

/-- Equation (piece) (lines 4236–4274): the spoke weight at any set `X` of
contacts without a good one is at most
`0.734 + 1.10 D_K + 0.55 ∑_{v ∈ X} (e(v) - 0.045)₊`. A contact is good when
`b_v ≤ 0.790` and `K - v` is nonempty and connected by low links. The weight at
a contact is at most `min(d_v, 0.367)`, and `d_v ≥ 0.30` at a contact. -/
theorem piece_budget (hx : x ∈ subtourLP n) (hK : S.K.Nonempty)
    (conn : Connected S.low S.K) {X : Finset (Finset (Fin n))} (hX : X ⊆ S.K)
    (w : Finset (Fin n) → ℝ) (hwd : ∀ v ∈ X, w v ≤ S.demand v)
    (hw3 : ∀ v ∈ X, w v ≤ 0.367) (hd3 : ∀ v ∈ X, 0.30 ≤ S.demand v)
    (bad : ∀ v ∈ X, ¬ (S.out v ≤ 0.790 ∧ (S.K.erase v).Nonempty ∧
      Connected S.low (S.K.erase v))) :
    ∑ v ∈ X, w v ≤ 0.734 + 1.10 * S.D + 0.55 * ∑ v ∈ X, max (excess x v - 0.045) 0 := by
  have Dn := S.D_nn hx hK
  have pen : 0 ≤ ∑ v ∈ X, max (excess x v - 0.045) 0 := sum_nonneg fun _ _ => le_max_right _ _
  set N := X.filter fun v => Connected S.low (S.K.erase v) with hN
  set A := X.filter fun v => ¬ Connected S.low (S.K.erase v) with hA
  have split := sum_filter_add_sum_filter_not X (fun v => Connected S.low (S.K.erase v)) w
  rw [← hN,← hA] at split
  have hAX : A ⊆ X := filter_subset _ _
  have hNX : N ⊆ X := filter_subset _ _
  rcases le_or_gt N.card 2 with small|large
  · -- at most two nonarticulations: their weight fits `k = 0.734`
    have hNw : ∑ v ∈ N, w v ≤ 0.734 := by
      have := sum_le_card_nsmul N w 0.367 (fun v hv => hw3 v (hNX hv))
      rw [nsmul_eq_mul] at this
      have hc : (N.card : ℝ) ≤ 2 := by exact_mod_cast small
      nlinarith
    -- each articulation is paid by `1.10 (d - e/2) + 0.55 (e - 0.045)₊`
    have each : ∀ v ∈ A, w v ≤ 1.10 * (S.demand v - excess x v / 2) +
        0.55 * max (excess x v - 0.045) 0 := by
      intro v hv
      have h1 := hwd v (hAX hv)
      have h2 := hd3 v (hAX hv)
      rcases le_total (excess x v - 0.045) 0 with h|h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith
    have sA := sum_le_sum each
    rw [sum_add_distrib,← mul_sum,← mul_sum] at sA
    have bA := S.articulations_bound hx hK conn (hAX.trans hX)
      (fun a ha => (mem_filter.mp ha).2)
    have pA : ∑ v ∈ A, max (excess x v - 0.045) 0 ≤ ∑ v ∈ X, max (excess x v - 0.045) 0 :=
      sum_le_sum_of_subset_of_nonneg hAX (fun _ _ _ => le_max_right _ _)
    linarith
  · -- three nonarticulations: each is bad by its outside mass
    have hKc : 3 ≤ S.K.card := (Nat.succ_le_of_lt large).trans (card_le_card (hNX.trans hX))
    have big : ∀ v ∈ N, 0.790 < S.demand v := by
      intro v hv
      obtain ⟨hvX,hc⟩ := mem_filter.mp hv
      have ne : (S.K.erase v).Nonempty := by
        rw [← card_pos,card_erase_of_mem (hX hvX)]
        omega
      have : ¬ S.out v ≤ 0.790 := fun h => bad v hvX ⟨h,ne,hc⟩
      exact lt_of_lt_of_le (not_le.mp this) (S.out_le_demand v)
    obtain ⟨T,hTN,hT⟩ := exists_subset_card_eq (show 3 ≤ N.card by omega)
    have gapT : 3 * 0.423 ≤ ∑ v ∈ T, (S.demand v - w v) := by
      have := card_nsmul_le_sum T (fun v => S.demand v - w v) 0.423 (fun v hv => by
        have h1 := big v (hTN hv)
        have h2 := hw3 v (hNX (hTN hv))
        linarith)
      rw [nsmul_eq_mul,hT] at this
      exact_mod_cast this
    have gapN : ∑ v ∈ T, (S.demand v - w v) ≤ ∑ v ∈ N, (S.demand v - w v) :=
      sum_le_sum_of_subset_of_nonneg hTN (fun v hv _ => by
        have := hwd v (hNX hv)
        linarith)
    rw [sum_sub_distrib,sum_sub_distrib] at gapN
    rw [sum_sub_distrib] at gapT
    have hAd : ∑ v ∈ A, w v ≤ ∑ v ∈ A, S.demand v := sum_le_sum fun v hv => hwd v (hAX hv)
    have dX := sum_filter_add_sum_filter_not X (fun v => Connected S.low (S.K.erase v)) S.demand
    rw [← hN,← hA] at dX
    have dK : ∑ v ∈ X, S.demand v ≤ ∑ v ∈ S.K, S.demand v :=
      sum_le_sum_of_subset_of_nonneg hX (fun v _ _ => S.demand_nn hx v)
    rw [S.sum_demand] at dK
    linarith

/-- A good contact: `b_v ≤ 0.790`, and `K - v` is nonempty and connected by low links. -/
def Good (v : Finset (Fin n)) : Prop :=
  S.out v ≤ 0.790 ∧ (S.K.erase v).Nonempty ∧ Connected S.low (S.K.erase v)

/-- The articulation term `L_K = 1.10 D_K + 0.55 ∑ (e(v) - 0.045)₊` over the charged
contacts `Y`. -/
def loss (Y : Finset (Finset (Fin n))) : ℝ :=
  1.10 * S.D + 0.55 * ∑ v ∈ Y, max (excess x v - 0.045) 0

theorem loss_nn (hx : x ∈ subtourLP n) (hK : S.K.Nonempty) (Y : Finset (Finset (Fin n))) :
    0 ≤ S.loss Y := by
  have := S.D_nn hx hK
  have : 0 ≤ ∑ v ∈ Y, max (excess x v - 0.045) 0 := sum_nonneg fun _ _ => le_max_right _ _
  unfold loss
  positivity

theorem D_le_loss (hx : x ∈ subtourLP n) (hK : S.K.Nonempty) (Y : Finset (Finset (Fin n))) :
    S.D ≤ S.loss Y := by
  have := S.D_nn hx hK
  have : 0 ≤ ∑ v ∈ Y, max (excess x v - 0.045) 0 := sum_nonneg fun _ _ => le_max_right _ _
  unfold loss
  linarith

/-- The spoke weight at a piece is at most `2 + L_K` (`Network.Bounded`): it is
at most `∑_{v ∈ K} d_v = 2 + D_K`. -/
theorem total_bound (hx : x ∈ subtourLP n) (hK : S.K.Nonempty) {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ S.K) (w : Finset (Fin n) → ℝ) (hw : ∀ v ∈ Y, w v ≤ S.demand v) :
    ∑ v ∈ Y, w v ≤ 2 + S.loss Y := by
  have h1 : ∑ v ∈ Y, w v ≤ ∑ v ∈ Y, S.demand v := sum_le_sum hw
  have h2 : ∑ v ∈ Y, S.demand v ≤ ∑ v ∈ S.K, S.demand v :=
    sum_le_sum_of_subset_of_nonneg hY (fun v _ _ => S.demand_nn hx v)
  rw [S.sum_demand] at h2
  linarith [S.D_le_loss hx hK Y]

/-- An exchange always exists (lines 4303–4316). At a piece, group the spokes by
their far branch. If the spoke weight exceeds `k·(number of branches) + L_K`, some
branch offers two different contacts, one of them good. The weight at a contact
is at most `min(d_v, 0.367)`, and `d_v ≥ 0.30` at a contact. -/
theorem exchange_exists (hx : x ∈ subtourLP n) (hK : S.K.Nonempty)
    (conn : Connected S.low S.K) {ι β : Type*} (J : Finset ι) (contact : ι → Finset (Fin n))
    (wt : ι → ℝ) (branch : ι → β) (B : Finset β) (Y : Finset (Finset (Fin n)))
    (hJ : ∀ j ∈ J, contact j ∈ Y) (hY : Y ⊆ S.K) (hB : ∀ j ∈ J, branch j ∈ B)
    (hwt : ∀ j ∈ J, 0 ≤ wt j)
    (hW : ∀ v ∈ Y, ∑ j ∈ J.filter (fun j => contact j = v), wt j ≤ S.demand v)
    (hW3 : ∀ v ∈ Y, ∑ j ∈ J.filter (fun j => contact j = v), wt j ≤ 0.367)
    (hd3 : ∀ v ∈ Y, 0.30 ≤ S.demand v)
    (due : 0.734 * B.card + S.loss Y < ∑ j ∈ J, wt j) :
    ∃ b ∈ B, ∃ j₁ ∈ J, ∃ j₂ ∈ J, branch j₁ = b ∧ branch j₂ = b ∧
      contact j₁ ≠ contact j₂ ∧ S.Good (contact j₁) := by
  by_contra hno
  push Not at hno
  let W (v : Finset (Fin n)) := ∑ j ∈ J.filter (fun j => contact j = v), wt j
  let mass (b : β) := ∑ j ∈ J.filter (fun j => branch j = b), wt j
  let G := B.filter fun b => ∃ j ∈ J, branch j = b ∧ S.Good (contact j)
  let Rb := B.filter fun b => ¬ ∃ j ∈ J, branch j = b ∧ S.Good (contact j)
  -- a branch with a good contact uses that contact only
  have hG : ∀ b ∈ G, mass b ≤ 0.367 := by
    intro b hb
    obtain ⟨hbB,j₀,hj₀,hb₀,hg⟩ := mem_filter.mp hb
    have sub : J.filter (fun j => branch j = b) ⊆ J.filter (fun j => contact j = contact j₀) := by
      intro j hj
      obtain ⟨hjJ,hjb⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨hjJ,?_⟩
      by_contra ne
      exact hno b hbB j₀ hj₀ j hjJ hb₀ hjb (fun e => ne e.symm) hg
    exact (sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hwt j (mem_filter.mp hj).1)).trans
      (hW3 _ (hJ j₀ hj₀))
  have total : ∑ j ∈ J, wt j = ∑ b ∈ G, mass b + ∑ b ∈ Rb, mass b := by
    rw [← sum_fiberwise_of_maps_to hB]
    exact (sum_filter_add_sum_filter_not B _ mass).symm
  have sG : ∑ b ∈ G, mass b ≤ G.card * 0.367 := by
    have := sum_le_card_nsmul G mass 0.367 hG
    rwa [nsmul_eq_mul] at this
  have ln := S.loss_nn hx hK Y
  have cB : (G.card : ℝ) + Rb.card = B.card := by
    exact_mod_cast card_filter_add_card_filter_not _
  rcases Rb.eq_empty_or_nonempty with hR|hR
  · rw [hR,sum_empty] at total
    have : (Rb.card : ℝ) = 0 := by rw [hR]; simp
    nlinarith
  -- the branches without a good contact: equation (piece)
  let JR := J.filter fun j => branch j ∈ Rb
  let X := JR.image contact
  have hXY : X ⊆ Y := fun v hv => by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact hJ j (mem_filter.mp hj).1
  have notgood : ∀ v ∈ X, ¬ S.Good v := by
    intro v hv hg
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨hjJ,hjR⟩ := mem_filter.mp hj
    exact (mem_filter.mp hjR).2 ⟨j,hjJ,rfl,hg⟩
  have pb := S.piece_budget hx hK conn (hXY.trans hY) W (fun v hv => hW v (hXY hv))
    (fun v hv => hW3 v (hXY hv)) (fun v hv => hd3 v (hXY hv)) notgood
  have sR : ∑ b ∈ Rb, mass b = ∑ j ∈ JR, wt j := by
    rw [← sum_fiberwise_of_maps_to (s := JR) (t := Rb) (g := branch)
      (fun j hj => (mem_filter.mp hj).2)]
    refine sum_congr rfl fun b hb => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [JR,mem_filter]
    constructor
    · rintro ⟨hj,rfl⟩
      exact ⟨⟨hj,hb⟩,rfl⟩
    · rintro ⟨⟨hj,_⟩,e⟩
      exact ⟨hj,e⟩
  have sX : ∑ j ∈ JR, wt j ≤ ∑ v ∈ X, W v := by
    rw [← sum_fiberwise_of_maps_to (s := JR) (t := X) (g := contact)
      (fun j hj => mem_image_of_mem _ hj)]
    refine sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg ?_
      (fun j hj _ => hwt j (mem_filter.mp hj).1)
    intro j hj
    obtain ⟨hj,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,e⟩
  have pX : ∑ v ∈ X, max (excess x v - 0.045) 0 ≤ ∑ v ∈ Y, max (excess x v - 0.045) 0 :=
    sum_le_sum_of_subset_of_nonneg hXY (fun _ _ _ => le_max_right _ _)
  have one : (1 : ℝ) ≤ Rb.card := by exact_mod_cast card_pos.mpr hR
  unfold loss at due ln
  nlinarith

/-- At a good contact `v` there is a low link from `v` into `K - v`, which is
itself connected by low links: the reserved edge of the switch and the
minimum low tree on `K' = K - v` (lines 4318–4320). -/
theorem good_reserve (conn : Connected S.low S.K) {v : Finset (Fin n)} (hv : v ∈ S.K)
    (hg : S.Good v) : (∃ w ∈ S.K.erase v, S.low v w) ∧ Connected S.low (S.K.erase v) := by
  obtain ⟨_,⟨w',hw'⟩,hc⟩ := hg
  refine ⟨?_,hc⟩
  have hne : w' ≠ v := (mem_erase.mp hw').1
  rcases ((conn v hv w' (mem_erase.mp hw').2).symm S.low_symm).first_hit hne with h|⟨y,_,hy,_,hl⟩
  · rcases h.mem with e|⟨_,hm⟩
    · exact (hne e).elim
    · exact ((mem_erase.mp hm).1 rfl).elim
  · exact ⟨y,hy,S.low_symm _ _ hl⟩

end Setting

/-- The articulation terms summed over the pieces (the `loss` input of
`spoke_comparison`): if the charged children of different pieces are disjoint
and all lie in `Y`, then `∑_K L_K ≤ 1.10 ∑_K D_K + 0.55 ∑_{v ∈ Y} (e(v) - 0.045)₊`;
each charged contact is counted once. -/
theorem lost_bound {κ : Type*} (P : Finset κ) (S : κ → Setting n x)
    (Yk : κ → Finset (Finset (Fin n))) (Y : Finset (Finset (Fin n)))
    (sub : ∀ K ∈ P, Yk K ⊆ Y) (dis : ∀ K ∈ P, ∀ L ∈ P, K ≠ L → Disjoint (Yk K) (Yk L)) :
    ∑ K ∈ P, (S K).loss (Yk K) ≤
      1.10 * ∑ K ∈ P, (S K).D + 0.55 * ∑ v ∈ Y, max (excess x v - 0.045) 0 := by
  unfold Setting.loss
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hU : ∑ K ∈ P, ∑ v ∈ Yk K, max (excess x v - 0.045) 0 =
      ∑ v ∈ P.biUnion Yk, max (excess x v - 0.045) 0 := by
    rw [sum_biUnion]
    intro K hK L hL ne
    exact dis K hK L hL ne
  have hle : ∑ v ∈ P.biUnion Yk, max (excess x v - 0.045) 0 ≤
      ∑ v ∈ Y, max (excess x v - 0.045) 0 :=
    sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr sub) (fun _ _ _ => le_max_right _ _)
  rw [hU]
  linarith

end LP

end Reservations.Spokes.PieceBudget
