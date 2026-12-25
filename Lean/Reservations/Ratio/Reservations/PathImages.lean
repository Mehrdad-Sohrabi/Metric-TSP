import Reservations.PathImageRanks

/-!
# Splitting the terminal and component counts by contracted images
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical
set_option maxHeartbeats 1700000

variable {V : Type*} [DecidableEq V] {G H A S T : SimpleGraph V}
  {J U K C : Finset V} {u : V}

def inside (H : SimpleGraph V) (J U K : Finset V) :=
  (selected H J U).filter fun C => C ⊆ K

theorem contains_component (h : H ≤ T) (hc : C ∈ clusters H J) (hu : u ∈ C)
    (hk : K ∈ clusters T J) (hu' : u ∈ K) : C ⊆ K := by
  rw [component_eq hc hu,component_eq hk hu']
  exact monotone_cluster h _

theorem inside_nonempty (h : H ≤ T) (hk : K ∈ selected T J U) :
    1 ≤ (inside H J U K).card := by
  obtain ⟨hk,u,hu⟩ := mem_selected.mp hk
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have hh := component_sub hk hu
  have h₁ := cluster_self H hh
  have h₂ : cluster H J u ∈ clusters H J := mem_image_of_mem _ hh
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_selected.mpr ⟨h₂,u,mem_sdiff.mpr ⟨h₁,hn⟩⟩,
    contains_component h h₂ h₁ hk hu⟩⟩

theorem sum_inside (h : H ≤ T) (J U : Finset V) (f : Finset V → ℤ) :
    (∑ K ∈ selected T J U, ∑ C ∈ inside H J U K, f C) =
    ∑ C ∈ selected H J U, f C := by
  simp only [inside,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨hc,u,hu⟩ := mem_selected.mp hc
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have hj := component_sub hc hu
  have hk : cluster T J u ∈ selected T J U :=
    mem_selected.mpr ⟨mem_image_of_mem _ hj,u,mem_sdiff.mpr ⟨cluster_self _ hj,hn⟩⟩
  rw [sum_eq_single_of_mem _ hk,ite_eq_left
    (contains_component h hc hu (mem_selected.mp hk).1 (cluster_self T hj))]
  intro K hK hne
  exact ite_eq_right fun he => hne (component_eq (mem_selected.mp hK).1 (he hu))

theorem sum_inside_count (h : H ≤ T) (J U : Finset V) :
    (∑ K ∈ selected T J U, ((inside H J U K).card:ℤ)) = (selected H J U).card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_inside h J U (fun _ => 1)

theorem sum_inside_terms (h : H ≤ T) (hs : U ⊆ J) :
    (∑ K ∈ selected T J U, ∑ C ∈ inside H J U K, ((C ∩ U).card:ℤ)) =
    U.card-((unabsorbed H J U).card:ℤ) := by
  rw [sum_inside h J U (fun C => ((C ∩ U).card:ℤ))]
  apply eq_sub_of_add_eq
  exact_mod_cast selected_terms H hs

def taken (H : SimpleGraph V) (J U : Finset V) := U \ unabsorbed H J U

theorem selected_covers (hs : U ⊆ J) :
    (taken T J U) ⊆ (selected T J U).biUnion id := by
  intro u hu
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have he : ¬cluster T J u ⊆ U := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp he
  exact mem_biUnion.mpr ⟨_,mem_selected.mpr ⟨mem_image_of_mem _ (hs hu),v,
    mem_sdiff.mpr ⟨hv,hv'⟩⟩,cluster_self T (hs hu)⟩

theorem sum_captured (hs : U ⊆ J) (hc : C ⊆ taken T J U) :
    (∑ K ∈ selected T J U, ((K ∩ C).card:ℤ)) = C.card := by
  have hd : (↑(selected T J U) : Set (Finset V)).PairwiseDisjoint (fun K => K ∩ C) :=
    fun K hK L hL hne => disjoint_left.mpr fun _ h h' => hne
      ((component_eq (mem_selected.mp hK).1 (mem_inter.mp h).1).trans
        (component_eq (mem_selected.mp hL).1 (mem_inter.mp h').1).symm)
  have he : (selected T J U).biUnion (fun K => K ∩ C) = C := by
    ext u
    rw [mem_biUnion]
    refine ⟨fun ⟨_,_,h⟩ => (mem_inter.mp h).2,fun h => ?_⟩
    obtain ⟨K,hK,hu⟩ := mem_biUnion.mp (selected_covers hs (hc h))
    exact ⟨K,hK,mem_inter.mpr ⟨hu,h⟩⟩
  exact_mod_cast (card_biUnion hd).symm.trans (congrArg card he)

end Reservations.Bands.Residual
