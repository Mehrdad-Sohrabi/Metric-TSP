import Reservations.CoverPotential

/-!
# Cographicity under restriction and chord projection

Omitting occurrences contracts their ends, using a quotient of the
vertex set. Projecting original coordinates simply keeps fewer chords.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 600000

variable {V E A : Type} [AddCommGroup A] {a : E → V × V} {r : E → A}
    {S T : Finset E}

def ties (a : E → V × V) (S T : Finset E) : Setoid V where
  r x y := ∀ f : V → F, (∀ i ∈ S, i ∉ T → f (a i).1 = f (a i).2) → f x = f y
  iseqv := ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,
    fun h k f hf => (h f hf).trans (k f hf)⟩

def shrink (a : E → V × V) (S T : Finset E) :
    E → Quotient (ties a S T) × Quotient (ties a S T) :=
  fun i => (Quotient.mk _ (a i).1,Quotient.mk _ (a i).2)

theorem Represents.restrict (h : Represents a r S) (sub : T ⊆ S) :
    Represents (shrink a S T) r T := by
  intro K hK
  rw [h _ (hK.trans sub)]
  constructor
  · rintro ⟨f,hf⟩
    have eq : ∀ i ∈ S, i ∉ T → f (a i).1 = f (a i).2 := by
      intro i hi no
      apply sub_eq_zero.mp
      exact (hf i hi).symm.trans (ite_eq_right (fun hh => no (hK hh)))
    refine ⟨Quotient.lift f (fun _ _ he => he f eq),?_⟩
    exact fun i hi => hf i (sub hi)
  · rintro ⟨f,hf⟩
    refine ⟨fun x => f (Quotient.mk _ x),?_⟩
    intro i hi
    by_cases good : i ∈ T
    · exact hf _ good
    have eq : Quotient.mk (ties a S T) (a i).1 = Quotient.mk _ (a i).2 :=
      Quotient.sound (fun g hg => hg i hi good)
    have hk : i ∉ K := fun hh => good (hK hh)
    simp [chi,diff,hk,eq]

theorem Represents.cographic [Fintype V] [Fintype E] (h : Represents a r univ) :
    Parity.Cographic (graph a) (embed a) r := by
  intro K
  rw [h K (subset_univ _)]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨S,rfl⟩ := characteristic f
    exact ⟨S,chi_injective (funext fun e => (hf e (mem_univ _)).trans (cut_value a S e).symm)⟩
  · rintro ⟨S,rfl⟩
    exact ⟨chi S,fun e _ => cut_value a S e⟩

theorem Represents.subtype (h : Represents a r S) :
    Represents (fun i : ↥S => a i.val) (fun i => r i.val) univ := by
  intro K _
  let m : ↥S ↪ E := ⟨Subtype.val,fun _ _ h => Subtype.ext h⟩
  have sub : K.map m ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  have h' := h _ sub
  rw [sum_map] at h'
  change (∑ i ∈ K,r (m i)) = 0 ↔ _
  rw [h']
  have eq (i : ↥S) : chi (K.map m) (m i) = chi K i := by
    simp [chi,mem_map']
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,fun i _ => (eq i).symm.trans (hf _ i.property)⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,fun i hi => (eq ⟨i,hi⟩).trans (hf _ (mem_univ _))⟩

theorem restricted [Fintype V] (h : Represents a r S) (sub : T ⊆ S) :
    Parity.Cographic (graph (fun i : ↥T => shrink a S T i.val))
      (embed (fun i : ↥T => shrink a S T i.val)) (fun i => r i.val) :=
  by convert (h.restrict sub).subtype.cographic using 1

theorem project_chords {I J J' : Type} [Fintype I] [Fintype J'] [Fintype V]
    {t : I → V × V} {s : I → V → F} (q : J → V × V) (keep : J' ↪ J)
    (hc : Connected t) (hs : ∀ i k, diff (s i) (t k) = if k = i then 1 else 0) :
    Parity.Cographic (graph (labels t (q ∘ keep))) (embed (labels t (q ∘ keep)))
      (fun e : I ⊕ J' => (raw s q (Sum.map id keep e)) ∘ keep) := by
  have eq : (fun e : I ⊕ J' => (raw s q (Sum.map id keep e)) ∘ keep) =
      raw s (q ∘ keep) := by
    funext e j
    cases e <;> simp [raw]
  rw [eq]
  exact cographic _ _ hc s hs

end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.restricted
#print axioms Reservations.Cover.CycleTree.project_chords
