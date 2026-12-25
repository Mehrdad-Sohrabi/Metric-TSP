import Reservations.ProposalEvent

/-!
# Simultaneous two-pole tour inequality of Proposition ext:proposal
For prescribed cells, poles and witnesses choose the unique proposing
pole on each tree sample and two root draws. The sample bound applies to
their entire list at once. Averaging is exact under every tree law with
the specified marginals, including the maximum entropy limit.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 6100
variable {n : ℕ} {ι : Type*} {c x : Vec n} {r : Fin n} {D : Finset ι}
  {P I C U V : ι → Shore n} {s : ι → ℝ}

structure Plan (c x : Vec n) (r : Fin n) (D : Finset ι) (P U V I C : ι → Shore n)
    (s : ι → ℝ) : Prop where
  witness : Witnesses x r D P I
  free : ∀ i ∈ D, r ∉ P i
  left : ∀ i ∈ D, U i ⊆ P i
  right : ∀ i ∈ D, V i ⊆ P i
  sep : ∀ i ∈ D, Disjoint (U i) (V i)
  laminar : ∀ i ∈ D, ∀ j ∈ D, P i ⊂ P j → ∀ A, A = U j ∨ A = V j →
    P i ⊆ A ∨ Disjoint (P i) A
  above : ∀ i ∈ D, ∀ j ∈ D, P i ⊂ P j → ¬ Disjoint (I i) (P j) → P j ≠ C i →
    ∀ A, A = U j ∨ A = V j → (P i ∪ (I i ∩ C i)) ⊆ P j ∧
    ((P i ∪ (I i ∩ C i)) ⊆ A ∨ Disjoint (P i ∪ (I i ∩ C i)) A)
  nonneg : ∀ i ∈ D, 0 ≤ s i
  floor : ∀ i ∈ D, ∀ A, A = U i ∨ A = V i → ∀ e ∈ inner (P i) A, s i ≤ c e

def proposed (G : Edges n) (P I U V : Shore n) :=
  Occurs G P I U V ∨ Occurs G P I V U

def pole (G : Edges n) (P I U V : Shore n) :=
  if Occurs G P I U V then U else V

def realizedScore (x : Vec n) (G : Edges n) (P I C U V : Shore n) :=
  if proposed G P I U V then reward x P (pole G P I U V) I C else 0

theorem flipped (G : Edges n) (P I U V : Shore n) :
    pole G P I U V = U ∨ pole G P I U V = V := by
  unfold pole
  split; exacts [.inl rfl,.inr rfl]

namespace Plan
variable (h : Plan c x r D P U V I C s) {G : Edges n}
include h

theorem sample (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hl : ∀ e ∈ G, ¬ e.IsDiag) (ht : ForestAway G r) :
    TourAt c (cost c G + lpCost c x / 2 -
      (∑ i ∈ D, s i * realizedScore x G (P i) (I i) (C i) (U i) (V i))/3) := by
  let A : ι → Shore n := fun i => pole G (P i) (I i) (U i) (V i)
  let B : ι → Shore n := fun i => if Occurs G (P i) (I i) (U i) (V i) then V i else U i
  let E := D.filter fun i => proposed G (P i) (I i) (U i) (V i)
  have sub : E ⊆ D := filter_subset _ _
  have side (i : ι) : A i = U i ∨ A i = V i := flipped .. 
  have hA (i : ι) (hi : i ∈ E) : A i ⊆ P i :=
    (side i).elim (fun h' => h'.symm ▸ h.left i (sub hi)) (fun h' => h'.symm ▸ h.right i (sub hi))
  have hB (i : ι) (hi : i ∈ E) : B i ⊆ P i := by
    unfold B; split; exacts [h.right _ (sub hi),h.left _ (sub hi)]
  have hsep (i : ι) (hi : i ∈ E) : Disjoint (B i) (A i) := by
    unfold B A pole
    split; exacts [(h.sep _ (sub hi)).symm,h.sep _ (sub hi)]
  have ho (i : ι) (hi : i ∈ E) : Occurs G (P i) (I i) (A i) (B i) := by
    unfold B A pole
    split
    · assumption
    exact (mem_filter.mp hi).2.resolve_left (by assumption)
  have hw : Witnesses x r E P I :=
    ⟨fun i hi => h.witness.region i (sub hi),
      fun i hi j hj => h.witness.nested i (sub hi) j (sub hj),
      fun i hi => h.witness.side i (sub hi),
      fun i hi j hj => h.witness.decideCell i (sub hi) j (sub hj)⟩
  have hh : Hierarchy E P A := by
    refine ⟨hA,fun i hi j hj hne => ?_⟩
    rcases hw.nested i hi j hj hne with apart|lt|gt
    · exact .inl apart
    · exact .inr (.inl ⟨lt,h.laminar j (sub hj) i (sub hi) lt _ (side i)⟩)
    exact .inr (.inr ⟨gt,h.laminar i (sub hi) j (sub hj) gt _ (side j)⟩)
  have hp (i : ι) : ∃ e : Label n, i ∈ E → e ∈ G ∧ e ∈ inner (P i) (A i) ∧
      ∀ f ∈ G, f ∈ inner (P i ∪ I i) (A i) → f = e := by
    by_cases hi : i ∈ E
    swap
    · exact ⟨s(r,r), fun h' => (hi h').elim⟩
    have hi' := hw.side i hi
    obtain ⟨e,he⟩ := (ho i hi).propose ht hi'.off (h.free _ (sub hi)) hi'.root (hA i hi)
      (hB i hi) (hsep i hi)
    exact ⟨e,fun _ => he⟩
  choose p hp' using hp
  have batch : Batch x r G E P A I C p := by
    refine ⟨hg,hl,hh,hw,fun i hi => h.free i (sub hi),fun i hi => (ho i hi).inside,
      fun i hi => (ho i hi).join (hB i hi) (hw.side i hi).off,
      fun i hi => (hp' i hi).1,fun i hi => (hp' i hi).2.1,
      fun i hi => (ho i hi).one,fun i hi => (ho i hi).outerOne,
      fun i hi => (hp' i hi).2.2,?_,?_⟩
    · exact fun i hi => ht _ (hp' i hi).1 (free_inside (h.free _ (sub hi))
        (mem_inter.mp (hp' i hi).2.1).2)
    exact fun i hi j hj lt meet hne => h.above i (sub hi) j (sub hj) lt meet hne _ (side j)
  have he : (∑ i ∈ D, s i * realizedScore x G (P i) (I i) (C i) (U i) (V i)) =
      ∑ i ∈ E, s i * reward x (P i) (A i) (I i) (C i) := by
    unfold E
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by simp only [realizedScore,mul_ite,mul_zero,A]
  rw [he]
  exact batch.tour hn hc hx s fun i hi =>
    ⟨h.nonneg i (sub hi),h.floor i (sub hi) _ (side i) _ (hp' i hi).2.1⟩

end Plan

section Mean
variable {n : ℕ} {c x : Vec (n+1)}
  {P I C U V : ι → Shore (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

def expected (P I C U V : Shore (n+1)) :=
  splitMean hx (asLaw μ) (fun T a b => realizedScore x (sampled T a b) P I C U V)

theorem merge_average {Ω : Type*} [Fintype Ω] (q : Law Ω) (s : ι → ℝ)
    (D : Finset ι) (f : ι → Ω → ℝ) :
    q.avg (fun u => (∑ i ∈ D, s i * f i u)/3) = (∑ i ∈ D, s i * q.avg (f i))/3 := by
  simp only [div_eq_inv_mul,Law.avg_smul,Law.avg_sum]

theorem Plan.tour (h : Plan c x (Fin.last n) D P U V I C s) (hn : 2 ≤ n) (hc : IsMetric c) :
    TourAt c (3/2 * lpCost c x -
      (∑ i ∈ D, s i * expected hx μ (P i) (I i) (C i) (U i) (V i))/3) := by
  let g := fun T a b => (∑ i ∈ D, s i *
    realizedScore x (sampled T a b) (P i) (I i) (C i) (U i) (V i))/3
  have hg : ∀ T a b, TourAt c (sampleCost c T a b + lpCost c x / 2 - g T a b) := by
    intro T a b
    rw [← sampled_cost]
    exact h.sample (by omega) hc hx (sampled_connected T a b) (sampled_loopless T a b)
      (fun _ he hr => sample_split he hr)
  have hm : splitMean hx (asLaw μ) g =
      (∑ i ∈ D, s i * expected hx μ (P i) (I i) (C i) (U i) (V i))/3 := by
    simp only [splitMean,g,expected]
    simp_rw [merge_average]
  rw [← hm]
  exact tour_from_sample_score hx μ g hg

end Mean
end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.Plan.sample
#print axioms Reservations.Exterior.Proposals.Plan.tour
