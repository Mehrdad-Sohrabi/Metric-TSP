import Reservations.PathTriadContacts

/-!
# A spanning forest avoiding double-charged terminal edges
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card} {B : q.BlockTrees}

namespace HeavyDirections
variable (D : q.HeavyDirections J H T)
theorem triad_poles (g : q.Triad J)
    (hm : 2 ≤ (q.strings J).card) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hu : U ∈ q.poles J) (hv : V ∈ q.poles J) :
    (remaining (q.indexed D.safe) J).Reachable U V := by
  obtain ⟨A,ha,hi⟩ := g.exists_intact h
  have use := D.safe_triad g hm ha hi h t keeps
  obtain ⟨X,hx,he⟩ := g.hits ha hu
  obtain ⟨Y,hy,hf⟩ := g.hits ha hv
  let M := remaining (q.indexed D.safe) J
  have h₁ : M.Adj X U :=
    ⟨q.intact_adj g.rel.1 ha use hx (mem_sdiff.mp (pole_is_terminal hu)).1 he,
      (mem_inter.mp (component_sub ha hx)).1,(mem_sdiff.mp (pole_is_terminal hu)).1⟩
  have h₂ : M.Adj Y V :=
    ⟨q.intact_adj g.rel.1 ha use hy (mem_sdiff.mp (pole_is_terminal hv)).1 hf,
      (mem_inter.mp (component_sub ha hy)).1,(mem_sdiff.mp (pole_is_terminal hv)).1⟩
  exact h₁.symm.reachable.trans ((D.inside_connect g.rel.1 ha hx hy).trans h₂.reachable)

theorem triad_connected (g : q.Triad J)
    (hm : 2 ≤ (q.strings J).card) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) : ∀ U ∈ J, U ∉ q.isolates J →
      ∀ V ∈ J, V ∉ q.isolates J → (remaining (q.indexed D.safe) J).Reachable U V := by
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (q.poles J).card by rw [g.two];decide)
  let M := remaining (q.indexed D.safe) J
  have join (U) (hu : U ∈ J) (hu₀ : U ∉ q.isolates J) : M.Reachable U V := by
    by_cases ho : U ∈ q.ordinary
    · let A := cluster (core R.graph J) (J ∩ q.ordinary) U
      have ha : A ∈ q.strings J := mem_image_of_mem _ (mem_inter.mpr ⟨hu,ho⟩)
      have hu' : U ∈ A := cluster_self _ (mem_inter.mpr ⟨hu,ho⟩)
      by_cases hi : q.StringIntact H J A
      · have use := D.safe_triad g hm ha hi h.1 t keeps
        obtain ⟨X,hx,he⟩ := g.hits ha hv
        have hadj : M.Adj X V := ⟨q.intact_adj g.rel.1 ha use hx (mem_sdiff.mp (pole_is_terminal hv)).1 he,
          (mem_inter.mp (component_sub ha hx)).1,(mem_sdiff.mp (pole_is_terminal hv)).1⟩
        exact (D.inside_connect g.rel.1 ha hu' hx).trans hadj.reachable
      obtain ⟨p,hp,hp'⟩ := not_subset.mp hi
      obtain ⟨hp,i,hi',hiA⟩ := mem_filter.mp hp
      obtain ⟨j,hj',hjT⟩ := q.omitted_terminal g.rel h (mem_sdiff.mpr ⟨hp,hp'⟩)
      have ne : i ≠ j := fun eq => (mem_sdiff.mp hjT).2
        (eq ▸ (mem_inter.mp (component_sub ha hiA)).2)
      have eq : s(i,j) = p := by
        induction p using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hi' with rfl|rfl <;>
            rcases Sym2.mem_iff.mp hj' with rfl|rfl <;> first | rfl | exact Sym2.eq_swap | contradiction
      have hsafe : p ∈ D.safe := mem_filter.mpr ⟨hp,.inr (.inl hp')⟩
      have adj : M.Adj (q.U i) (q.U j) :=
        ⟨q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨eq.symm ▸ hsafe,ne⟩),
          (mem_inter.mp (component_sub ha hiA)).1,(mem_sdiff.mp hjT).1⟩
      have hvv := q.self_support (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right) hp
      rw [← eq] at hvv
      have h₃ : q.U j ∈ q.poles J := mem_sdiff.mpr ⟨hjT,q.isolated_out g.rel.1
        (show q.heavyPool J ⊆ q.heavyPool J from Subset.rfl) (q.block_mem.mp hvv).2.2⟩
      exact (D.inside_connect g.rel.1 ha hu' hiA).trans
        (adj.reachable.trans (D.triad_poles g hm h.1 t keeps h₃ hv))
    exact D.triad_poles g hm h.1 t keeps (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,ho⟩,hu₀⟩) hv
  exact fun _ hu hU _ hw hW => (join _ hu hU).trans (join _ hw hW).symm

theorem triad_basis (g : q.Triad J)
    (hm : 2 ≤ (q.strings J).card) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    ∃ F, Forest F (q.heavyPool J) ∧ H ∩ D.safe ⊆ F ∧ F ⊆ D.safe := by
  have hs : D.safe ⊆ q.heavyPool J := filter_subset _ _
  have hf := hs.trans (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
  obtain ⟨F,hF,hk⟩ := extend hf (show H ∩ D.safe ⊆ D.safe from inter_subset_right)
    (isAcyclic_of_subset inter_subset_left h.1.acyclic)
  refine ⟨F,⟨hF.sub.trans hs,hF.acyclic,?_⟩,hk,hF.sub⟩
  rw [hF.reach]
  funext i j
  apply propext
  refine ⟨fun h => h.mono (edgeGraph_mono hs),fun hr => ?_⟩
  refine propagate_reachable hr ((edgeGraph D.safe).Reachable i) (.refl _) ?_
  intro a b ha hab
  obtain ⟨_,hu,hv⟩ := q.pool_ends (edgeGraph_adj.mp hab).1
  have vs := q.vertices_of_adj (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)
    (q.indexed_adj.mpr hab)
  have h₁ := q.isolated_out g.rel.1 (show q.heavyPool J ⊆ q.heavyPool J from Subset.rfl) vs.1
  have h₂ := q.isolated_out g.rel.1 (show q.heavyPool J ⊆ q.heavyPool J from Subset.rfl) vs.2
  exact ha.trans (q.indexed_reach.mpr ((D.triad_connected g hm h t keeps _ hu h₁ _ hv h₂).mono
    (remaining_mono _ (q.blocks.sub _ (mem_filter.mp g.rel.1).1))))


end HeavyDirections

end Reservations.Bands.Region.Schedule
