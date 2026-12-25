import Reservations.CloudAcyclicChord
import Reservations.CloudAcyclicRim
import Reservations.CloudAcyclicPoles
import Reservations.CloudCycleSupport

/-! # Only unmarked terminals can require the single-pole correction

A failed test from an intact live string produces a chord into the
tree branch leading to the terminal. At a non-main terminal with just
one intact rim, the branch must begin along a skipped string.
The chord endpoint lies on that second string. At a marked terminal the
third core neighbor then contradicts chord separation. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.BranchForest
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)}
  {U V W X Y P S : Piece n} {H T : Labels q.final.card} {C : q.CycleSet J}
  (b : q.BranchForest H T J)
include b

theorem skip_confined (hb : B ∈ q.strings J) (skip : B ∉ q.unbroken H J)
    (pb : P ∈ B) (vt : V ∈ q.terminals J) (pv : (q.indexed H).Adj P V)
    (r : (remaining (q.indexed T) (J.erase V)).Reachable P X) : X ∈ B := by
  let D := q.circuit J
  have meets : (B ∩ D.interior).Nonempty :=
    by_contra fun no => skip (D.off_string b.rel b.base hb no)
  obtain ⟨Z,hz⟩ := meets
  have all := D.whole_string hb (mem_inter.mp hz).1 (mem_inter.mp hz).2
  refine propagate_reachable r (fun Y => Y ∈ B) pb ?_
  intro Y W yb yw
  have heavy : (q.indexed H).Adj Y W := by
    have live := mem_inter.mp (all yb)
    have lim := no_new_contact b.rel.1 b.base b.tree b.keeps D.sub D.solid live.1 live.2
    rw [q.neighbor_valence b.tree.sub,q.neighbor_valence
      (b.base.sub.trans inter_subset_right)] at lim
    have sub : J.filter ((q.indexed H).Adj Y) ⊆ J.filter ((q.indexed T).Adj Y) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,q.indexed_mono b.keeps (mem_filter.mp h).2⟩
    have eq := eq_of_subset_of_card_le sub lim
    have hit : W ∈ J.filter ((q.indexed T).Adj Y) :=
      mem_filter.mpr ⟨(mem_erase.mp yw.2.2).2,yw.1⟩
    rw [← eq] at hit
    exact (mem_filter.mp hit).2
  obtain ⟨wv,wj⟩ := mem_erase.mp yw.2.2
  by_cases wo : W ∈ q.ordinary
  · exact component_adj hb yb (mem_inter.mpr ⟨wj,wo⟩)
      (mem_usable.mp (q.basis_core b.rel.1 b.base heavy)).2
  exact (skip (q.unbroken_of_distinct b.rel b.first hb pb yb vt
    (mem_sdiff.mpr ⟨wj,wo⟩) pv heavy wv.symm)).elim

theorem marked_rim_testable (live : A ∈ C.liveStrings H) (atV : (U,V) ∈ q.ends J A)
    (vm : V ∈ q.marked J) (main : ¬q.MainContact H T J V)
    (low : q.valence (q.retainedRims H J) V ≤ 1)
    (ui : U ∈ C.interior) (a : Interior R.graph (q.indexed T) J U V S) :
    Testable R.graph (q.indexed T) J U V S := by
  by_contra bad
  obtain ⟨X,xj,adj,miss,r⟩ := a.chord b.tree_connected bad
  have xne : X ≠ V := fun e => miss (by rw [a.full,e];simp)
  have xu : X ∈ J.erase U := mem_erase.mpr ⟨adj.ne.symm,xj⟩
  obtain ⟨P,hp,vp,route⟩ := neighbor_of_reachable (q.indexed T) (J.erase U)
    (mem_erase.mpr ⟨xne,xu⟩) r.symm
  have pj := (mem_erase.mp (mem_erase.mp hp).2).2
  have px := route.symm.mono (remaining_mono (q.indexed T)
    (erase_subset_erase V (erase_subset U J)))
  obtain ⟨ua,vt,uv⟩ := directed_mem.mp atV
  have xc := C.neighbor_in_support b.rel.1 ui (mem_filter.mpr
    ⟨q.blocks.sub _ (mem_filter.mp b.rel.1).1 xj,adj⟩)
  have vn : V ∈ J \ q.isolates J := mem_sdiff.mpr ⟨q.terminal_sub J vt,fun h =>
    disjoint_left.mp (mem_filter.mp h).2 (mem_usable.mpr ⟨a.inside,uv.symm⟩)
      (mem_inter.mp (C.in_subset ui)).2⟩
  have heavy := b.nonisolate_link vn main vp (q.isolated_out b.rel.1 C.sub xc) px.symm
  have po := (q.basis_touches b.base heavy).resolve_left (mem_sdiff.mp vt).2
  have pi := mem_inter.mpr ⟨pj,po⟩
  let D := cluster (core R.graph J) (J ∩ q.ordinary) P
  have hd : D ∈ q.strings J := mem_image_of_mem _ pi
  have pd : P ∈ D := cluster_self _ pi
  have pv : (P,V) ∈ q.ends J D := directed_mem.mpr
    ⟨pd,vt,(mem_usable.mp (q.basis_core b.rel.1 b.base heavy.symm)).2⟩
  have intact := (mem_filter.mp live).1
  have ha := (q.unbroken_mem.mp intact).1
  have ne : A ≠ D := by
    intro h
    have pa : (P,V) ∈ q.ends J A := h.symm ▸ pv
    exact (mem_erase.mp (mem_erase.mp hp).2).1 (q.string_pole_unique b.rel ha pa atV)
  have skip : D ∉ q.unbroken H J := fun good => ne (q.whole_rim_unique b.rel.1 b.base
    intact (mem_image.mpr ⟨(U,V),atV,rfl⟩) good (mem_image.mpr ⟨(P,V),pv,rfl⟩) low)
  have xd := b.skip_confined hd skip pd vt heavy.symm px
  exact q.marked_no_cross b.rel ha hd ne atV pv a vm xd adj miss

theorem marked_rim_trial_retained (live : A ∈ C.liveStrings H)
    (atV : V ∈ (q.ends J A).image Prod.snd)
    (vm : V ∈ q.marked J) (main : ¬q.MainContact H T J V)
    (low : q.valence (q.retainedRims H J) V ≤ 1) :
    (q.linksAt (q.retainedRims H J) V ∩ q.trialEdges T J).Nonempty := by
  obtain ⟨⟨U,W⟩,atW,eq⟩ := mem_image.mp atV
  change W = V at eq
  subst W
  obtain ⟨ui,S,a⟩ := b.live_rim_interior live atW
  obtain ⟨ha,hi⟩ := q.unbroken_mem.mp (mem_filter.mp live).1
  obtain ⟨ua,vt,uv⟩ := directed_mem.mp atW
  have option : V ∈ q.options T J U := q.options_mem.mpr
    ⟨q.terminal_sub J vt,(mem_inter.mp (C.in_subset ui)).2,S,a,
      b.marked_rim_testable live atW vm main low ui a⟩
  have adj := q.pole_intact_adj b.rel.1 ha hi ua (q.terminal_sub J vt) uv
  obtain ⟨e,he,rim,label⟩ := q.rim_for_terminal b.base ua vt adj
  exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨A,(mem_filter.mp live).1,rim⟩,by rw [label];simp⟩,
    mem_filter.mpr ⟨b.keeps he,U,V,option,label⟩⟩⟩


theorem marked_rim_trial (live : A ∈ C.liveStrings H)
    (atV : V ∈ (q.ends J A).image Prod.snd)
    (vm : V ∈ q.marked J) (main : ¬q.MainContact H T J V)
    (low : q.valence (q.retainedRims H J) V ≤ 1) :
    (q.linksAt H V ∩ q.trialEdges T J).Nonempty := by
  obtain ⟨e,he⟩ := b.marked_rim_trial_retained live atV vm main low
  obtain ⟨r,t⟩ := mem_inter.mp he
  exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr
    ⟨q.whole_rim_held (mem_filter.mp r).1,(mem_filter.mp r).2⟩,t⟩⟩

theorem sole_failed_unmarked (C : q.CycleSet J)
    (vt : V ∈ q.terminals J) (low : q.valence (q.retainedRims H J) V ≤ 1)
    (high : 2 ≤ q.valence H V) (main : ¬ q.MainContact H T J V)
    (witness : ∃ e ∈ q.linksAt (q.retainedRims H J) V, e ∉ q.trialEdges T J) :
    V ∉ q.marked J := by
  intro vm
  have active := C.live_of_low_rims b.rel b.base vt low high
  obtain ⟨A,ha,endV⟩ := C.live_at_terminal b.rel b.first active vt
  obtain ⟨e,he⟩ := b.marked_rim_trial_retained ha endV vm main low
  obtain ⟨p,hp,fail⟩ := witness
  have eq := card_le_one.mp low e (mem_inter.mp he).1 p hp
  exact fail (eq ▸ (mem_inter.mp he).2)

end Reservations.Bands.Region.Schedule.BranchForest
#print axioms Reservations.Bands.Region.Schedule.BranchForest.marked_rim_trial
