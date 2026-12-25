import Reservations.CloudCycleSupport
import Reservations.PathAdvanceTraceConnected
import Reservations.PathAdvanceCycleReferrals

/-! # Stops visible from a claimant avoid circuit strings

The part of an open trace preceding a stop lies in a single ordinary
string. The starting point has a chord to an isolate, so this string
is intact and avoids the circuit. A terminal stop uses a rim link of
one of these strings. The remaining stops use links at ordinary main
contacts. Both counts refer to the actual retained tree. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.BranchBatch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W Z : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}
  {M : q.BranchBatch H T J}

/-- An open trace ending at an ordinary vertex stays on its initial string. -/
theorem OpenTrace.on_string {Z : Piece n} (s : M.OpenTrace U Z) (zo : Z ∈ q.ordinary)
    (hi : I ∈ q.strings J) (ui : U ∈ I) : Z ∈ I := by
  by_cases uz : U = Z
  · exact uz ▸ ui
  have uj := (mem_sdiff.mp (M.claimant_away s.1)).1
  have zj := (mem_sdiff.mp s.2.1).1
  obtain ⟨W,hw,zw,r⟩ := neighbor_of_reachable (q.indexed T) J (mem_erase.mpr ⟨uz,uj⟩)
    (M.path.tree_connected U uj Z zj)
  have wj := (mem_erase.mp hw).2
  have next (wo : W ∈ q.ordinary) (wm : ¬q.MainContact H T J W) (wi : W ∈ I) : Z ∈ I := by
    have wn : W ∈ J \ q.isolates J := mem_sdiff.mpr ⟨wj,fun hi =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 wo⟩
    have hv := M.path.nonisolate_link wn wm zw.symm (mem_sdiff.mp s.2.1).2 (.refl _)
    exact component_adj hi wi (mem_inter.mpr ⟨zj,zo⟩)
      (mem_usable.mp (q.basis_core M.path.rel.1 M.path.base hv)).2
  by_cases uw : U = W
  · subst W
    exact next (M.clean_claim s.1).1 (M.clean_claim s.1).2 ui
  have w := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) zw wj
    (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
  have dec := w.closer M.path.tree_connected uj
  exact next (s.2.2 W w).1 (s.2.2 W w).2.1
    (OpenTrace.on_string (s.shorten w) (s.2.2 W w).1 hi ui)
termination_by (cluster (q.indexed T) (J.erase Z) U).card
decreasing_by exact dec

variable (M : q.BranchBatch H T J) (C : q.CycleSet J)

theorem dormant_claimant (claim : U ∈ M.claimants) (hi : I ∈ q.strings J) (ui : U ∈ I) :
    I ∈ q.unbroken H J \ C.liveStrings H := by
  have hn : ¬ (I ∩ C.interior).Nonempty := by
    rintro ⟨V,hV⟩
    have hu := C.whole_string hi (mem_inter.mp hV).1 (mem_inter.mp hV).2 ui
    exact C.off_claimant claim (mem_inter.mp hu).1
  refine mem_sdiff.mpr ⟨q.unbroken_mem.mpr ⟨hi,fun e he => ?_⟩,
    fun h => hn (mem_filter.mp h).2⟩
  by_contra he'
  have hem : e ∈ C.pool \ H := by
    rw [(C.restriction M.path.rel M.path.base).2]
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,he'⟩
  obtain ⟨_,i,hi',hiI⟩ := mem_filter.mp he
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi'
  have hin := (q.vertices_of_adj C.in_block (q.adj_of_mem C.in_region (mem_sdiff.mp hem).1)).1
  exact hn ⟨q.U i,mem_inter.mpr ⟨hiI,mem_inter.mpr ⟨hin,(mem_inter.mp (component_sub hi hiI)).2⟩⟩⟩

theorem exit_link (he : e ∈ q.referrals H T J) (s : M.Exit U e) :
    e ∈ (((q.mainEndsJ H T J).image Prod.fst) ∩ q.ordinary).biUnion (q.linksAt H) ∪
      (q.unbroken H J \ C.liveStrings H).biUnion (q.rimLinks J) := by
  obtain ⟨V,W,trace,_,ob,wo,_,r,label⟩ := s
  obtain ⟨Y,_,hy⟩ := mem_biUnion.mp he
  have held : e ∈ H := by
    unfold referralsAt at hy
    split at hy
    · exact (mem_filter.mp hy).1
    exact (notMem_empty _ hy).elim
  have ev : e ∈ q.linksAt H V := mem_filter.mpr ⟨held,by rw [label];simp⟩
  by_cases vo : V ∈ q.ordinary
  · obtain ⟨vj,X,vx,main⟩ := ob.resolve_left (not_not.mpr vo)
    have xj := (q.indexed_local (sdiff_subset.trans M.path.tree.sub) vx).2
    have vm : V ∈ (q.mainEndsJ H T J).image Prod.fst :=
      mem_image.mpr ⟨(V,X),mem_filter.mpr ⟨directed_mem.mpr ⟨vj,xj,vx⟩,main⟩,rfl⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨V,mem_inter.mpr ⟨vm,vo⟩,ev⟩)
  obtain ⟨Z,zj,vz,hz⟩ := q.linksAt_other (M.path.base.sub.trans inter_subset_right) ev
  have zw : Z = W := by
    rcases Sym2.eq_iff.mp (hz.symm.trans label) with h|h
    · exact h.2
    exact h.2.trans h.1
  subst Z
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ (M.claimant_sub trace.1)
  have ua : U ∈ A := cluster_self _ (M.claimant_sub trace.1)
  have wa : W ∈ A := by
    by_cases uw : U = W
    · exact uw ▸ ua
    have vw := q.indexed_mono M.path.keeps vz
    have uj := (mem_sdiff.mp (M.claimant_away trace.1)).1
    have w := (StrictlyBetween.first (q.indexed_forest M.path.tree.acyclic) vw zj
      (mem_erase.mpr ⟨uw,uj⟩) r.symm).flip
    exact (trace.shorten w).on_string wo ha ua
  have hW : W ∈ Sym2.map q.U e := by rw [label];simp
  have hV : V ∈ Sym2.map q.U e := by rw [label];simp
  obtain ⟨i,hi,iw⟩ := Sym2.mem_map.mp hW
  obtain ⟨j,hj,jv⟩ := Sym2.mem_map.mp hV
  exact mem_union_right _ (mem_biUnion.mpr ⟨A,M.dormant_claimant C trace.1 ha ua,
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨M.path.base.sub held,i,hi,iw.symm ▸ wa⟩,
      fun h => vo (jv ▸ (mem_filter.mp h).2 j hj)⟩⟩)

/-- The contribution of circuit strings can be removed from the count
of all terminal referrals, even for an arbitrary positive cycle rank. -/
theorem visible_dormant :
    M.visibleStops.card + 2*(C.liveStrings H).card ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) +
        4*((q.heavyClasses H J).card-1) + 2*(q.heavyClasses H J).card := by
  obtain ⟨P,hp⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hp).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! key good loc using fun U (hu : U ∈ M.visibleStops) => (mem_filter.mp hu).2
  let E := (q.mainEndsJ H T J).image Prod.fst ∩ q.ordinary
  let D := q.unbroken H J \ C.liveStrings H
  have cnt : M.visibleStops.card ≤
      (E.biUnion (q.linksAt H) ∪ D.biUnion (q.rimLinks J)).card := by
    refine card_le_card_of_injOn key (fun U hu => M.exit_link C (good U hu) (loc U hu)) ?_
    intro U hu V hv eq
    exact M.exit_unique (loc U hu) (eq ▸ loc V hv)
  have hm : E.card ≤ 2*((q.heavyClasses H J).card-1) :=
    (card_le_card inter_subset_left).trans (card_image_le.trans
      (BranchForest.mainEnds_le M.path.keeps M.path.rel.1 M.path.base M.path.tree
        (q.classes_positive M.path.rel.2.1 H)))
  have top (V) (hv : V ∈ E) : (q.linksAt H V).card ≤ 2 := by
    obtain ⟨hv,vo⟩ := mem_inter.mp hv
    obtain ⟨⟨U,W⟩,hw,rfl⟩ := mem_image.mp hv
    exact q.ordinary_small M.path.rel.1 M.path.base
      (mem_sdiff.mp (q.mainContact_of_mainEnds hw).1).1 vo
  have bottom (I) (hi : I ∈ D) : (q.rimLinks J I).card ≤ 2 :=
    q.rim_count M.path.rel (q.unbroken_mem.mp (mem_sdiff.mp hi).1).1
  have top' := (card_biUnion_le (s:=E) (t:=q.linksAt H)).trans (sum_le_sum top)
  have bot' := (card_biUnion_le (s:=D) (t:=q.rimLinks J)).trans (sum_le_sum bottom)
  rw [sum_const,smul_eq_mul] at top' bot'
  have cap := cnt.trans (card_union_le _ _)
  have split : D.card + (C.liveStrings H).card = (q.unbroken H J).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [q.unbroken_count M.path.rel M.path.base M.path.tree M.path.keeps] at split
  omega

theorem visible_dormant_rates :
    (M.visibleStops.card:ℝ) + 2*((C.liveStrings H).card:ℝ) ≤
      2*(q.spare H J:ℝ) + 4*(((q.heavyClasses H J).card:ℝ)-1) +
      2*((q.heavyClasses H J).card:ℝ) := by
  have ht := q.classes_bound M.path.rel.1 M.path.base (q.relevant_two M.path.rel)
  have hk := q.classes_positive M.path.rel.2.1 H
  have count := (Nat.cast_le (α:=ℝ)).mpr (M.visible_dormant C)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,
    Nat.cast_sub (by omega : 2*(q.heavyClasses H J).card ≤
      (q.terminals J).card-(q.isolates J).card),
    Nat.cast_sub (by omega : (q.isolates J).card ≤ (q.terminals J).card)] at count
  unfold spare
  push_cast at count ⊢
  exact count

end Reservations.Bands.Region.Schedule.BranchBatch
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.visible_dormant_rates
