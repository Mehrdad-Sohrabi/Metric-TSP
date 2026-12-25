import Reservations.PathParallelPool

/-!
# Spanning after excluding the double-charged terminal edges

An intact string still joins the two terminals. Every skipped string
can use its omitted edge. All its ordinary adjacencies remain available.
The resulting forest retains the tested edges and the locked interior.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {H T : Labels q.final.card}
  {U V W : Piece n} (D : q.HeavyDirections J H T)

theorem inside_connect (hj : J ∈ q.cyclic) (ha : A ∈ q.strings J)
    (hu : U ∈ A) (hv : V ∈ A) :
    (remaining (q.indexed D.safe) J).Reachable U V := by
  let F := q.indexed (q.insideLinks J)
  have hs := component_sub ha
  have hr := (component_connected ha _ hu _ hv).mono (remaining_mono (core R.graph J) hs)
  rw [← q.inside_graph hj] at hr
  exact hr.mono ((remaining_le (q.indexed_mono D.safe_inside) _).trans
    (remaining_mono _ inter_subset_left))

theorem safe_terminals (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hu : U ∈ q.terminals J) (hv : V ∈ q.terminals J) :
    (remaining (q.indexed D.safe) J).Reachable U V := by
  obtain ⟨A,ha,hi⟩ := parallel_exists_intact hj ht h t keeps
  have use := D.safe_intact hj ht hm ha hi h t keeps
  obtain ⟨X,hx,he⟩ := q.touches_terminal hj.1 ht ha hu
  obtain ⟨Y,hy,hf⟩ := q.touches_terminal hj.1 ht ha hv
  let M := remaining (q.indexed D.safe) J
  have h₁ : M.Adj X U :=
    ⟨q.intact_adj hj.1 ha use hx (mem_sdiff.mp hu).1 he,
      (mem_inter.mp (component_sub ha hx)).1,(mem_sdiff.mp hu).1⟩
  have h₂ : M.Adj Y V :=
    ⟨q.intact_adj hj.1 ha use hy (mem_sdiff.mp hv).1 hf,
      (mem_inter.mp (component_sub ha hy)).1,(mem_sdiff.mp hv).1⟩
  exact h₁.symm.reachable.trans ((D.inside_connect hj.1 ha hx hy).trans h₂.reachable)

theorem safe_connected (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) : connectedOn (q.indexed D.safe) J := by
  obtain ⟨V,hv⟩ := q.terminal_present hj
  let M := remaining (q.indexed D.safe) J
  have join (U) (hu : U ∈ J) : M.Reachable U V := by
    by_cases ho : U ∈ q.ordinary
    · let A := cluster (core R.graph J) (J ∩ q.ordinary) U
      have ha : A ∈ q.strings J := mem_image_of_mem _ (mem_inter.mpr ⟨hu,ho⟩)
      have hu' : U ∈ A := cluster_self _ (mem_inter.mpr ⟨hu,ho⟩)
      by_cases hi : q.StringIntact H J A
      · have use := D.safe_intact hj ht hm ha hi h.1 t keeps
        obtain ⟨X,hx,he⟩ := q.touches_terminal hj.1 ht ha hv
        have hadj : M.Adj X V := ⟨q.intact_adj hj.1 ha use hx (mem_sdiff.mp hv).1 he,
          (mem_inter.mp (component_sub ha hx)).1,(mem_sdiff.mp hv).1⟩
        exact (D.inside_connect hj.1 ha hu' hx).trans hadj.reachable
      obtain ⟨p,hp,hp'⟩ := not_subset.mp hi
      obtain ⟨hp,i,hi',hiA⟩ := mem_filter.mp hp
      obtain ⟨j,hj',hjT⟩ := q.omitted_terminal hj h (mem_sdiff.mpr ⟨hp,hp'⟩)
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
      exact (D.inside_connect hj.1 ha hu' hiA).trans
        (adj.reachable.trans (D.safe_terminals hj ht hm h.1 t keeps hjT hv))
    exact D.safe_terminals hj ht hm h.1 t keeps (mem_sdiff.mpr ⟨hu,ho⟩) hv
  exact fun _ hu _ hw => (join _ hu).trans (join _ hw).symm

theorem safe_basis (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (h : q.First H J)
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
  exact ha.trans (q.indexed_reach.mpr ((D.safe_connected hj ht hm h t keeps _ hu _ hv).mono
    (remaining_mono _ (q.blocks.sub _ (mem_filter.mp hj.1).1))))

end Reservations.Bands.Region.Schedule.HeavyDirections
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.safe_basis
