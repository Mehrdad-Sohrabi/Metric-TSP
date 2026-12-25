import Reservations.HeadTwo

/-!
# From live portions in a region to a local loss matrix

A direction at a cell gives a nonnegative additive mass on subsets of the
cell. The sum of such masses is bounded by the mass of the exterior labels.
Taking the columns to be exactly the remaining children constructs the
matrix for the second loss. The complement is charged separately as the
first drop, and the two together bound loss relative to the continuing
child. The proof allows any set of live directions.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod
open Finset SimpleGraph
open scoped Classical

variable {Ω V I : Type*} [DecidableEq Ω]

/-- A finite nonnegative measure restricted to subsets of a cell. -/
structure AdditiveOn (U : Finset Ω) (f : Finset Ω → ℝ) : Prop where
  nn : ∀ A, A ⊆ U → 0 ≤ f A
  add : ∀ A B, A ⊆ U → B ⊆ U → Disjoint A B → f (A ∪ B) = f A + f B

namespace AdditiveOn
variable {U : Finset Ω} {f : Finset Ω → ℝ} (h : AdditiveOn U f)
include h

theorem empty : f ∅ = 0 := by
  have H := h.add ∅ ∅ (empty_subset _) (empty_subset _) (by simp)
  rw [empty_union] at H
  linarith

theorem split {A B : Finset Ω} (ha : A ⊆ B) (hb : B ⊆ U) :
    f B = f A + f (B \ A) := by
  have H := h.add A (B \ A) (ha.trans hb) (sdiff_subset.trans hb) disjoint_sdiff
  rwa [union_sdiff_of_subset ha] at H

theorem mono {A B : Finset Ω} (ha : A ⊆ B) (hb : B ⊆ U) : f A ≤ f B := by
  rw [h.split ha hb]
  exact le_add_of_nonneg_right (h.nn _ (sdiff_subset.trans hb))

theorem parts {piece : V → Finset Ω} (hs : ∀ v, piece v ⊆ U)
    (hd : ∀ v w, v ≠ w → Disjoint (piece v) (piece w)) (T : Finset V) :
    f (T.biUnion piece) = ∑ v ∈ T, f (piece v) := by
  induction T using Finset.induction_on with
  | empty => simpa using h.empty
  | @insert a s ha ih =>
    have hsub : s.biUnion piece ⊆ U := by
      intro u hu
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp hu
      exact hs v hv
    have hdis : Disjoint (piece a) (s.biUnion piece) :=
      (disjoint_biUnion_right _ _ _).mpr fun v hv => hd a v (fun e => ha (e ▸ hv))
    rw [biUnion_insert, h.add _ _ (hs a) hsub hdis, sum_insert ha, ih]
end AdditiveOn

/-- The entering portions indexed by their live directions. -/
structure Portions (I V Ω : Type*) [DecidableEq Ω] where
  live : Finset I
  region : Finset Ω
  piece : V → Finset Ω
  inside : ∀ v, piece v ⊆ region
  sep : ∀ v w, v ≠ w → Disjoint (piece v) (piece w)
  rem : Finset V
  flow : I → Finset Ω → ℝ
  out : Finset Ω → ℝ
  incoming : ∀ i ∈ live, AdditiveOn region (flow i)
  exterior : AdditiveOn region out
  cap : ∀ A, A ⊆ region → ∑ i ∈ live, flow i A ≤ out A

namespace Portions
variable (D : Portions I V Ω)

def best (i : I) : ℝ :=
  if h : D.rem.Nonempty then D.rem.sup' h (fun v => D.flow i (D.piece v)) else 0

def first : Finset Ω := D.region \ D.rem.biUnion D.piece

theorem best_ge (i : I) {v : V} (hv : v ∈ D.rem) : D.flow i (D.piece v) ≤ D.best i := by
  rw [best,dite_eq_left (show D.rem.Nonempty from ⟨v,hv⟩)]
  exact Finset.le_sup' (fun v => D.flow i (D.piece v)) hv

theorem best_le (i : I) {q : ℝ} (hq : 0 ≤ q) (h : ∀ v ∈ D.rem, D.flow i (D.piece v) ≤ q) :
    D.best i ≤ q := by
  unfold best
  split
  · exact Finset.sup'_le _ _ h
  · exact hq

theorem best_nn {i : I} (hi : i ∈ D.live) : 0 ≤ D.best i := by
  rcases D.rem.eq_empty_or_nonempty with h|⟨v,hv⟩
  · simp [best,h]
  exact ((D.incoming i hi).nn _ (D.inside v)).trans (D.best_ge i hv)

theorem union_sub (S : Finset V) : S.biUnion D.piece ⊆ D.region := by
  intro u hu
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hu
  exact D.inside v hv

theorem row_eq {i : I} (hi : i ∈ D.live) :
    D.flow i D.region = (∑ v ∈ D.rem, D.flow i (D.piece v)) + D.flow i D.first := by
  have h := D.incoming i hi
  have H := h.split (D.union_sub D.rem) Subset.rfl
  rw [h.parts D.inside D.sep] at H
  exact H

/-- The actual local matrix for the remaining children. -/
def matrix : Cell I V where
  live := D.live
  rem := D.rem
  e := D.out D.region - 2
  b v := D.out (D.piece v)
  share i v := D.flow i (D.piece v)
  mass i := D.flow i D.region
  kept := D.best
  nonneg i hi v _ := (D.incoming i hi).nn _ (D.inside v)
  row i hi := by
    rw [D.row_eq hi]
    exact le_add_of_nonneg_right ((D.incoming i hi).nn _ sdiff_subset)
  col v _ := D.cap _ (D.inside v)
  cut := by
    rw [← D.exterior.parts D.inside D.sep, add_sub_cancel]
    exact D.exterior.mono (D.union_sub D.rem) Subset.rfl
  keep_nn _ hi := D.best_nn hi
  keep i _ _ hv := D.best_ge i hv

/-- Total loss before weighting by the original prices of the directions. -/
def loss : ℝ := ∑ i ∈ D.live, (D.flow i D.region - D.best i)

/-- **The local first drop and the second loss.** -/
theorem loss_le : D.loss ≤ D.out D.first + D.matrix.loss := by
  calc
    D.loss = (∑ i ∈ D.live, D.flow i D.first) + D.matrix.loss := by
      change (∑ i ∈ D.live, (D.flow i D.region - D.best i)) =
        _ + ∑ i ∈ D.live, ((∑ v ∈ D.rem, D.flow i (D.piece v)) - D.best i)
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [D.row_eq hi]; ring
    _ ≤ _ := add_le_add (D.cap _ sdiff_subset) le_rfl

/-- If an actual choice carries at least the largest remaining share, its
loss is at most the local bound. This includes the chain maximizing over
all children before dropping removed ones. -/
theorem loss_of_kept (q : I → ℝ) (hn : ∀ i ∈ D.live, 0 ≤ q i)
    (h : ∀ i ∈ D.live, ∀ v ∈ D.rem, D.flow i (D.piece v) ≤ q i) :
    ∑ i ∈ D.live, (D.flow i D.region - q i) ≤ D.loss :=
  sum_le_sum fun i hi => sub_le_sub_left (D.best_le i (hn i hi) (h i hi)) _

section Split
variable [Fintype V] (G : SimpleGraph V)

def side (a b : V) : Finset Ω :=
  (univ.filter fun v => (G.deleteEdges {s(a,b)}).Reachable a v).biUnion D.piece

def flex (a b : V) (i : I) : Prop :=
  0 < D.flow i (D.side G a b) ∧ 0 < D.flow i (D.side G b a)

def flexible (a b : V) : ℝ :=
  ∑ i ∈ D.live.filter (D.flex G a b), D.flow i D.region

theorem side_pos {i : I} (hi : i ∈ D.live) {a b v : V}
    (ha : (G.deleteEdges {s(a,b)}).Reachable a v) (hp : 0 < D.flow i (D.piece v)) :
    0 < D.flow i (D.side G a b) := by
  refine hp.trans_le ((D.incoming i hi).mono ?_ (D.union_sub _))
  exact fun _ hu => mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,ha⟩,hu⟩

theorem split_le (a b : V) : D.matrix.splitMass G a b ≤ D.flexible G a b := by
  unfold flexible
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  have imp : D.matrix.sees G a b i → D.flex G a b i := by
    rintro ⟨⟨v,_,hv,hp⟩,⟨w,_,hw,hq⟩⟩
    rw [Sym2.eq_swap] at hw
    exact ⟨D.side_pos G hi hv hp,D.side_pos G hi hw hq⟩
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' (imp h)).elim
  · exact D.matrix.mass_nn hi
  · exact le_rfl

theorem noSplit (h : ∀ a b, G.Adj a b → D.flexible G a b ≤ 1 + D.matrix.e) :
    D.matrix.NoSplit G :=
  fun a b hab => (D.split_le G a b).trans (h a b hab)

/-- **Total local loss with three large children.** -/
theorem three (hc : G.Preconnected) (h : ∀ a b, G.Adj a b → D.flexible G a b ≤ 1 + D.matrix.e)
    (hk : 3 ≤ D.matrix.large.card) :
    D.loss ≤ D.out D.first + D.matrix.debit + 3/2 * D.matrix.e :=
  D.loss_le.trans ((add_le_add le_rfl (D.matrix.three hc (D.noSplit G h) hk)).trans
    (add_assoc _ _ _).symm.le)

end Split
end Portions
end Reservations.Laminar.HeadTripod
