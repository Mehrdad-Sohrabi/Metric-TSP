import Reservations.PathAdvanceRouteBalance

/-!
# A separator with incident fans on both sides

If a low cut touches three ordinary vertices, one of these neighbors
separates two others after deleting the low cut.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem no_both_before {G : SimpleGraph (Piece n)} (conn : connectedOn G J)
    (hx : X ∈ J) (hy : Y ∈ J)
    (l : ¬(remaining G (J.erase U)).Reachable X Y)
    (r : ¬(remaining G (J.erase V)).Reachable X Y)
    (hu : U ∈ cluster G (J.erase V) X)
    (hv : V ∈ cluster G (J.erase U) X) : False := by
  let way (W Z : Piece n) := Z ∈ cluster G (J.erase W) X
  have through : way U Y ∨ way V Y := by
    refine propagate_reachable (conn X hx Y hy) (fun Z => way U Z ∨ way V Z)
      (.inl (cluster_self _ (cluster_start hv))) ?_
    intro P L h adj
    by_cases lu : L = U
    · exact .inr (lu.symm ▸ hu)
    by_cases lv : L = V
    · exact .inl (lv.symm ▸ hv)
    have grow {W} (lw : L ≠ W) (hw : way W P) : way W L := by
      have h' := mem_erase.mpr ⟨lw,adj.2.2⟩
      exact mem_cluster.mpr ⟨h',(mem_cluster.mp hw).2.trans (Adj.reachable
        (show (remaining G (J.erase W)).Adj P L from
          ⟨adj.1,(mem_cluster.mp hw).1,h'⟩))⟩
    exact h.imp (grow lu) (grow lv)
  exact through.elim (fun h => l (mem_cluster.mp h).2) (fun h => r (mem_cluster.mp h).2)

theorem middle_fan (hj : J ∈ q.cyclic) (hu : U ∈ q.lowCuts J) (sub : I ⊆ J ∩ q.ordinary)
    (many : 3 ≤ (I.filter (R.graph.Adj U)).card) :
    ∃ W ∈ I, R.graph.Adj U W ∧ ∃ S : Finset (Piece n),
      U ∉ S ∧ W ∉ S ∧ (I ∩ S).Nonempty ∧ 2 ≤ (I \ S).card ∧
      ∀ A ∈ J, ∀ B ∈ J, R.graph.Adj A B → A ≠ U → A ≠ W → B ≠ U → B ≠ W →
        (A ∈ S ↔ B ∈ S) := by
  have ui := (mem_filter.mp (mem_filter.mp hu).1).1
  obtain ⟨ut,uo⟩ := mem_filter.mp ui
  have uj := (mem_sdiff.mp ut).1
  have usable_sub : usable R.graph J U ⊆ (q.terminals J).filter (R.graph.Adj U) := by
    intro V hv
    obtain ⟨vj,adj⟩ := mem_usable.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨vj,disjoint_left.mp uo hv⟩,adj.1⟩
  have degree : (usable R.graph J U).card = 2 :=
    le_antisymm ((card_le_card usable_sub).trans (mem_filter.mp hu).2) ((mem_filter.mp hj).2.two uj)
  obtain ⟨X,Y,_,pair⟩ := card_eq_two.mp degree
  have core (V) (hv : V ∈ usable R.graph J U) : V ∈ J.erase U :=
    mem_erase.mpr ⟨(mem_usable.mp hv).2.1.ne.symm,(mem_usable.mp hv).1⟩
  have xj := core X (by rw [pair];simp)
  have yj := core Y (by rw [pair];simp)
  let F := I.filter (R.graph.Adj U)
  change 3 ≤ F.card at many
  let C (W) := cluster R.graph ((J.erase U).erase W) X
  have inJ (W) (hw : W ∈ F) : W ∈ J.erase U :=
    mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,
      (mem_inter.mp (sub (mem_filter.mp hw).1)).1⟩
  have sep (W) (hw : W ∈ F) :
      ¬ (remaining R.graph ((J.erase U).erase W)).Reachable X Y :=
    chord_separates (mem_filter.mp hj).2 uj pair (mem_erase.mp (inJ W hw)).2 (mem_filter.mp hw).2
      (fun h => disjoint_left.mp uo h (mem_inter.mp (sub (mem_filter.mp hw).1)).2)
  have conn := (mem_filter.mp hj).2.erase U uj
  obtain ⟨D,hd,minD⟩ := exists_min_image F (fun K => (C K).card) (card_pos.mp (by omega))
  have many' := card_erase_add_one hd
  obtain ⟨W,hw,minW⟩ := exists_min_image (F.erase D) (fun K => (C K).card) (card_pos.mp (by omega))
  have many'' := card_erase_add_one hw
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < ((F.erase D).erase W).card by omega)
  have ww := (mem_erase.mp hw).2
  have vv := (mem_erase.mp (mem_erase.mp hv).2).2
  have dw : D ∈ C W := by
    by_contra h
    exact (minD W ww).not_gt (card_lt_card (larger_segment conn xj (inJ W ww)
      (mem_erase.mp hw).1.symm h))
  have wv : W ∈ C V := by
    by_contra h
    exact (minW V (mem_erase.mp hv).2).not_gt (card_lt_card (larger_segment conn xj (inJ V vv)
      (mem_erase.mp hv).1.symm h))
  have vw : V ∉ C W := fun h => no_both_before conn xj yj (sep W ww) (sep V vv) wv h
  have uw : U ∉ C W := fun h => (mem_erase.mp (mem_erase.mp (mem_cluster.mp h).1).2).1 rfl
  have wx : W ∉ C W := fun h => (mem_erase.mp (mem_cluster.mp h).1).1 rfl
  refine ⟨W,(mem_filter.mp ww).1,(mem_filter.mp ww).2,C W,uw,wx,
    ⟨D,mem_inter.mpr ⟨(mem_filter.mp hd).1,dw⟩⟩,?_,?_⟩
  · have both : ({V,W}:Finset _) ⊆ I \ C W := insert_subset
      (mem_sdiff.mpr ⟨(mem_filter.mp vv).1,vw⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_filter.mp ww).1,wx⟩))
    simpa only [card_pair (mem_erase.mp hv).1] using card_le_card both
  intro A aj B bj adj au aw bu bw
  have link : (remaining R.graph ((J.erase U).erase W)).Adj A B :=
    ⟨adj,mem_erase.mpr ⟨aw,mem_erase.mpr ⟨au,aj⟩⟩,mem_erase.mpr ⟨bw,mem_erase.mpr ⟨bu,bj⟩⟩⟩
  exact ⟨fun h => mem_cluster.mpr ⟨link.2.2,(mem_cluster.mp h).2.trans link.reachable⟩,
    fun h => mem_cluster.mpr ⟨link.2.1,(mem_cluster.mp h).2.trans link.symm.reachable⟩⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.middle_fan
