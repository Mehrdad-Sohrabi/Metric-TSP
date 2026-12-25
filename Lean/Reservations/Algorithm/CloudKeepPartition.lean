import CloudFlexBStays
import Reservations.PathLocalTree

/-! # Membership in the block containing a fixed edge

Vertices a and b are robust if, after deleting any third vertex, they
remain connected. A vertex belongs to the block of an edge exactly when
it is robust with both ends. This also detects bridge blocks.
-/
noncomputable section
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
open Exposure Bands Residual
set_option maxHeartbeats 2100000
set_option maxRecDepth 8400

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {J : Finset (Piece n)} {U V X Z : Piece n}

def Robust (q : Region.Schedule R R.children) (U X : Piece n) :=
  ∀ Z ∈ q.final, U ≠ Z → X ≠ Z → (remaining R.graph (q.final.erase Z)).Reachable U X

theorem robust_of_member (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (hx : X ∈ J) :
    Robust q U X := by
  intro Z _ uz xz
  have hsub := q.blocks.sub _ hj
  by_cases hz : Z ∈ J
  · rcases q.blocks.cases J hj with h|h
    · have eq : U = X := by
        have a := card_erase_add_one hz
        have sm : (J.erase Z).card ≤ 1 := by omega
        exact card_le_one.mp sm _ (mem_erase.mpr ⟨uz,hu⟩) _ (mem_erase.mpr ⟨xz,hx⟩)
      exact eq ▸ Reachable.refl _
    exact (h.erase Z hz _ (mem_erase.mpr ⟨uz,hu⟩) _ (mem_erase.mpr ⟨xz,hx⟩)).mono
      (remaining_mono _ (erase_subset_erase _ hsub))
  have hc := (q.blocks.cases J hj).elim And.right Biconnected.connected
  exact (hc _ hu _ hx).mono (remaining_mono _ (fun Y hy =>
    mem_erase.mpr ⟨fun e => hz (e ▸ hy),hsub hy⟩))

def Exterior (q : Region.Schedule R R.children) (J : Finset (Piece n)) :=
  remaining (q.indexed (q.F \ q.blockEdges J)) q.final

theorem entrance (hu : U ∈ J) (uz : U ≠ Z)
    (h : (remaining R.graph (q.final.erase Z)).Reachable U X) :
    ∃ V ∈ J, V ≠ Z ∧ (Exterior q J).Reachable V X := by
  refine propagate_reachable h
    (fun X => ∃ V ∈ J, V ≠ Z ∧ (Exterior q J).Reachable V X)
    ⟨U,hu,uz,.refl _⟩ ?_
  intro A B ha h
  obtain ⟨_,ha'⟩ := mem_erase.mp h.2.1
  obtain ⟨bz,hb⟩ := mem_erase.mp h.2.2
  by_cases hk : B ∈ J
  · exact ⟨B,hk,bz,.refl _⟩
  obtain ⟨Y,hy,yz,path⟩ := ha
  refine ⟨Y,hy,yz,path.trans (Adj.reachable ?_)⟩
  refine ⟨?_,ha',hb⟩
  obtain ⟨i,rfl⟩ := q.U_onto ha'
  obtain ⟨j,rfl⟩ := q.U_onto hb
  refine q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨mem_sdiff.mpr ⟨q.mem_F.mpr h.1,?_⟩,?_⟩)
  · exact fun e => hk (q.block_mem.mp e).2.2
  exact fun e => h.1.ne (congrArg q.U e)

theorem unique_exit (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (hv : V ∈ J)
    (h : (Exterior q J).Reachable U V) : U = V := by
  have sub := q.blocks.sub _ hj
  obtain ⟨i,rfl⟩ := q.U_onto (sub hu)
  obtain ⟨j,rfl⟩ := q.U_onto (sub hv)
  have hc := (q.blocks.cases _ hj).elim And.right Biconnected.connected
  have r₁ := (walk_in q sub (i:=i) (j:=j)).mpr (hc _ hu _ hv)
  have r₂ := q.indexed_reach.mpr h
  let M := q.F \ q.blockEdges J
  have hs : M ⊆ q.F := sdiff_subset
  obtain ⟨T,hT,span⟩ := Paths.Graphic.chain (C:={q.F,M}) q.F_sub
    (mem_insert_self ..) (by simp [hs]) (by simp [hs])
  rw [← (q.portion_forest hT hj).reach] at r₁
  have ht := hT.restrict (span _ (mem_insert_of_mem (mem_singleton_self _)))
  rw [← ht.reach] at r₂
  have meet := meet_reach hT.acyclic (show q.portion T J ⊆ T from inter_subset_left)
    inter_subset_left r₁ r₂
  have dis : q.portion T J ∩ (T ∩ M) = ∅ := eq_empty_of_forall_notMem fun _ he =>
    (mem_sdiff.mp (mem_inter.mp (mem_inter.mp he).2).2).2 (mem_inter.mp (mem_inter.mp he).1).2
  rw [dis,edgeGraph_empty,reachable_bot] at meet
  exact congrArg q.U meet

theorem block_iff (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (hv : V ∈ J) (ne : V ≠ U) :
    X ∈ J ↔ Robust q U X ∧ Robust q V X := by
  refine ⟨fun hx => ⟨robust_of_member hj hu hx,robust_of_member hj hv hx⟩,?_⟩
  rintro ⟨a,b⟩
  by_contra bad
  have sub := q.blocks.sub _ hj
  obtain ⟨Y,hy,yu,h⟩ := entrance hv ne (b U (sub hu) ne (fun e => bad (e.symm ▸ hu)))
  obtain ⟨W,hw,wy,h'⟩ := entrance hu yu.symm (a Y (sub hy) yu.symm (fun e => bad (e.symm ▸ hy)))
  exact wy (unique_exit hj hw hy (h'.trans h.symm))

end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.block_iff
