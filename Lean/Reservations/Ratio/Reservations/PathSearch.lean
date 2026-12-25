import Reservations.PathCandidates

/-!
# Kruskal price search on the remaining children
The low components are lifted to their full induced label sets. The
prescribed bridges stay bridges on this lift. Their deficits can be
subtracted at every positive threshold.
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
set_option maxHeartbeats 1400000

variable {m n : ℕ} {F B Q : Labels m} {z c x : Vec n}

def joined (Q : Labels m) : Label m → Prop :=
  Sym2.lift ⟨fun u v => (edgeGraph Q).Reachable u v,fun _ _ => propext ⟨
    Reachable.symm,Reachable.symm⟩⟩

def induced (F Q : Labels m) := F.filter (joined Q)

theorem subset_induced (hf : F ⊆ TSPGap.edgeFinset m) (hq : Q ⊆ F) : Q ⊆ induced F Q := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have hne : i ≠ j := by simpa [TSPGap.edgeFinset] using hf (hq he)
    exact mem_filter.mpr ⟨hq he,(edgeGraph_adj.mpr ⟨he,hne⟩).reachable⟩

theorem rank_induced (hf : F ⊆ TSPGap.edgeFinset m) (hq : Q ⊆ F) :
    numComp (induced F Q) = numComp Q := by
  apply numComp_eq_of_reachable_eq
  funext i j
  apply propext
  refine ⟨fun h => ?_,fun h => h.mono (edgeGraph_mono (subset_induced hf hq))⟩
  refine Bands.propagate_reachable h ((edgeGraph Q).Reachable i) (.refl _) ?_
  intro u v hu he
  exact hu.trans (show (edgeGraph Q).Reachable u v from
    (mem_filter.mp (edgeGraph_adj.mp he).1).2)

theorem bridge_smaller (h : Q ⊆ F) {e : Label m} (he : (edgeGraph F).IsBridge e) :
    (edgeGraph Q).IsBridge e := by
  induction e using Sym2.ind with
  | _ a b =>
    apply isBridge_iff.mpr
    intro hr
    apply isBridge_iff.mp he
    refine hr.mono fun i j h => deleteEdges_adj.mpr ?_
    exact ⟨edgeGraph_mono ‹Q ⊆ F› (deleteEdges_adj.mp h).1,(deleteEdges_adj.mp h).2⟩

theorem search_rank (hx : x ∈ subtourLP n) (hm : 0 < m)
    (U : Fin m → Piece n) (hne : ∀ i, (U i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hf : F ⊆ TSPGap.edgeFinset m) (hq : Q ⊆ F) (hb : B ⊆ Q)
    (hbr : ∀ e ∈ B, (edgeGraph F).IsBridge e) :
    (numComp Q : ℝ)-1 ≤
      (max ((∑ i, Incidence.missing x U F i)-2) 0 / 2 - (∑ e ∈ B, (1-Incidence.mass x U e))) +
      ∑ e ∈ F \ induced F Q, Incidence.mass x U e := by
  have hi : induced F Q ⊆ F := filter_subset _ _
  have hz (e : Label m) : 0 ≤ Incidence.mass x U e := by
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  have hh := RecursiveTSP.Price.bridge_deficit hm (hi.trans hf)
    (hb.trans (subset_induced hf hq)) (fun e he => bridge_smaller hi (hbr e he))
    (Incidence.mass x U) (fun i => cutSum x (U i)-2) hz (Incidence.cut_rank hx U hne hd)
  rw [rank_induced hf hq] at hh
  have hp := sum_le_sum_of_subset_of_nonneg hi (fun e _ _ => hz e)
  rw [Incidence.missing_sum x U F hf,sum_sdiff_eq_sub hi]
  rcases le_total 0 (2*(m:ℝ) + (∑ i, (cutSum x (U i)-2)) -
      2*(∑ e ∈ induced F Q, Incidence.mass x U e) - 2) with h|h
  · rw [max_eq_left h] at hh
    linarith only [hh,le_max_left (2*(m:ℝ)+(∑ i,(cutSum x (U i)-2)) -
      2*(∑ e ∈ F, Incidence.mass x U e)-2) 0]
  · rw [max_eq_right h] at hh
    linarith only [hh,hp,le_max_right (2*(m:ℝ)+(∑ i,(cutSum x (U i)-2)) -
      2*(∑ e ∈ F, Incidence.mass x U e)-2) 0]

def below (F : Labels m) (p : Vec m) (t : ℝ) := F.filter (fun e => p e < t)

structure SearchTree (F : Labels m) (p : Vec m) (T : Labels m) : Prop where
  sub : T ⊆ F
  forest : (edgeGraph T).IsAcyclic
  complete : (edgeGraph T).Reachable = (edgeGraph F).Reachable
  rank : ∀ t, (edgeGraph (T ∩ below F p t)).Reachable = (edgeGraph (below F p t)).Reachable

theorem kruskal (hf : F ⊆ TSPGap.edgeFinset m) (p : Vec m) :
    ∃ T, SearchTree F p T := by
  let S := F.powerset.filter (fun X => X = F ∨ ∃ t, X = below F p t)
  have hs : F ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,.inl rfl⟩
  have hh (t : ℝ) : below F p t ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),.inr ⟨t,rfl⟩⟩
  have sub X (h : X ∈ S) : X ⊆ F := mem_powerset.mp (mem_filter.mp h).1
  have chain : ∀ A ∈ S, ∀ B ∈ S, A ⊆ B ∨ B ⊆ A := by
    intro A ha B hb
    rcases (mem_filter.mp ha).2 with rfl|⟨t,rfl⟩
    · exact .inr (sub _ hb)
    rcases (mem_filter.mp hb).2 with rfl|⟨u,rfl⟩
    · exact .inl (sub _ ha)
    rcases le_total t u with h|h
    · exact .inl (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans_le h⟩)
    · exact .inr (fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.trans_le h⟩)
  obtain ⟨T,hT,ht,hr⟩ := exists_acyclic_of_chain S (fun X h => (sub X h).trans hf) chain
  have htf : T ⊆ F := by
    intro e he
    obtain ⟨X,hX,h⟩ := mem_biUnion.mp (hT he)
    exact sub X hX h
  have h := hr F hs
  rw [inter_eq_left.mpr htf] at h
  exact ⟨T,htf,ht,h,fun t => hr _ (hh t)⟩

end Reservations.Paths.Search
