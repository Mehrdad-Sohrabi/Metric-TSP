import Reservations.Cographic

/-!
# Deleting edges for a binary linear quotient

A dependence is represented by the differences of a vertex potential on
the remaining edges. Deleting all edges killed by a linear projection
is valid when those edges generate its kernel.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 550000
variable {V E A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

def Represents (a : E → V × V) (r : E → A) (S : Finset E) : Prop :=
  ∀ K ⊆ S, (∑ i ∈ K, r i) = 0 ↔ ∃ f : V → F, ∀ e ∈ S, chi K e = diff f (a e)

omit [Module F A] in
theorem represents [Fintype E] [Fintype V] {a : E → V × V} {r : E → A}
    (h : Parity.Cographic (graph a) (embed a) r) : Represents a r univ := by
  intro K _
  rw [h]
  constructor
  · rintro ⟨S,rfl⟩
    exact ⟨chi S,fun e _ => cut_value a S e⟩
  · rintro ⟨f,hf⟩
    obtain ⟨S,rfl⟩ := characteristic f
    exact ⟨S,chi_injective (funext fun e => (hf e (mem_univ _)).trans (cut_value a S e).symm)⟩

theorem generated_span [Fintype E] (r : E → A) (π : A →ₗ[F] B)
    (gen : Parity.Generated r π) (x : A) (hx : π x = 0) :
    ∃ K : Finset E, (∀ i ∈ K, π (r i) = 0) ∧ ∑ i ∈ K, r i = x := by
  let D := {i : E // π (r i) = 0}
  let g := fun i : D => r i.val
  have sub : Submodule.span F {a | ∃ i, r i = a ∧ π (r i) = 0} ≤
      LinearMap.range (Parity.combination g) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl,hi⟩
    exact ⟨_,Parity.combination_unit g ⟨i,hi⟩⟩
  obtain ⟨u,hu⟩ := sub (gen (LinearMap.mem_ker.mpr hx))
  let f : D ↪ E := ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩
  refine ⟨(univ.filter fun i => u i = 1).map f,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    exact i.property
  · rw [sum_map]
    exact (Parity.combination_eq _ _).symm.trans hu

def remain [Fintype E] (r : E → A) (π : A →ₗ[F] B) :=
  univ.filter fun i => π (r i) ≠ 0

theorem Represents.project [Fintype E] {a : E → V × V} {r : E → A}
    (h : Represents a r univ) (π : A →ₗ[F] B) (gen : Parity.Generated r π) :
    Represents a (π ∘ r) (remain r π) := by
  intro K hK
  constructor
  · intro dep
    have hx : π (∑ i ∈ K,r i) = 0 := by rw [map_sum]; exact dep
    obtain ⟨D,hd,eq⟩ := generated_span r π gen _ hx
    have ds : Disjoint K D := Finset.disjoint_left.mpr
      (fun i hi hi' => (mem_filter.mp (hK hi)).2 (hd i hi'))
    have hh : ∑ i ∈ K ∪ D, r i = 0 := by
      rw [sum_union ds,eq,Parity.double_zero]
    obtain ⟨f,hf⟩ := (h _ (subset_univ _)).mp hh
    refine ⟨f, fun e he => ?_⟩
    have nd : e ∉ D := fun hd' => (mem_filter.mp he).2 (hd _ hd')
    simpa [chi,nd] using hf e (mem_univ _)
  · rintro ⟨f,hf⟩
    let L := univ.filter fun e => diff f (a e) = 1
    have hh : ∑ i ∈ L, r i = 0 := by
      refine (h L (subset_univ _)).mpr ⟨f,fun e _ => ?_⟩
      rcases Parity.binary (diff f (a e)) with e'|e' <;> simp [L,chi,e']
    have sub : K ⊆ L := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(hf i (hK hi)).symm.trans (ite_eq_left hi)⟩
    have zz : ∀ i ∈ L, i ∉ K → (π ∘ r) i = 0 := by
      intro i hi no
      by_contra ne
      have h1 := hf i (mem_filter.mpr ⟨mem_univ _,ne⟩)
      have h2 := (mem_filter.mp hi).2
      exact zero_ne_one ((ite_eq_right no).symm.trans (h1.trans h2))
    rw [sum_subset sub zz]
    exact (map_sum π r L).symm.trans (by rw [hh,map_zero])

end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.Represents.project
