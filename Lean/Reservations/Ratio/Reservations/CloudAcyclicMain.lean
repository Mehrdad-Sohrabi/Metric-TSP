import Reservations.PathAdvanceTraceConnected
import Reservations.PathAdvanceBranchEnds
import Reservations.PathTodayLiveBound

/-! # Every heavy class has a main contact when there are at least two

If a class has no main contact, all tree edges leaving it end in isolate
trees attached only to that class. This is a closed set for the whole
tree. Thus a class with no dormant string must contain a main terminal
contact whenever there is a second class. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.BranchForest
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K : Finset (Piece n)} {U V W : Piece n}
  {H T : Labels q.final.card} (b : q.BranchForest H T J)
include b

theorem class_main (hk : 2 ≤ (q.heavyClasses H J).card) (hK : K ∈ q.heavyClasses H J) :
    ∃ U ∈ K, q.MainContact H T J U := by
  obtain ⟨hc,V,hv⟩ := mem_selected.mp hK
  obtain ⟨vk,vt⟩ := mem_sdiff.mp hv
  have vj := component_sub hc vk
  have away (X) (xk : X ∈ K) : X ∉ q.isolates J := by
    intro h
    have ua : X ∈ unabsorbed (q.indexed H) J (q.terminals J) := by
      rw [q.unabsorbed_eq b.rel.1 b.base Subset.rfl]
      exact mem_inter.mpr ⟨h,(mem_filter.mp h).1⟩
    apply vt
    apply (mem_filter.mp ua).2
    rwa [←component_eq hc xk]
  by_contra! no
  let F := fun X => X ∈ K ∨ ∃ Y ∈ K, ∃ I, q.AttachedAt H T J I Y ∧ X ∈ I
  have eq : q.indexed T = q.indexed (H ∪ (T \ H)) := by rw [union_sdiff_of_subset b.keeps]
  have closed (X) (xj : X ∈ J) : F X := by
    refine propagate_reachable (b.tree_connected V vj X xj) F (.inl vk) ?_
    rintro Y Z fy ⟨yz,yj,zj⟩
    rw [eq] at yz
    rcases fy with yk|⟨A,ak,I,atA,yi⟩
    · rcases q.indexed_union yz with heavy|extra
      · exact .inl (component_adj hc yk zj heavy)
      have side : Z ∈ q.isolates J ∧ ∃ I, q.AttachedAt H T J I Y ∧ Z ∈ I := by
        by_contra hn
        exact no Y yk ⟨mem_sdiff.mpr ⟨yj,away Y yk⟩,Z,extra,hn⟩
      exact .inr ⟨Y,yk,side.2⟩
    have edge := (q.indexed_union yz).resolve_left
      (q.isolate_no_heavy b.rel.1 b.base (component_sub atA.1 yi))
    by_cases zi : Z ∈ q.isolates J
    · exact .inr ⟨A,ak,I,atA,component_adj atA.1 yi zi edge⟩
    have atZ : q.AttachedAt H T J I Z :=
      ⟨atA.1,atA.2.1,Y,yi,directed_mem.mpr ⟨yi,mem_sdiff.mpr ⟨zj,zi⟩,edge⟩⟩
    exact .inl ((q.attached_unique atA atZ) ▸ ak)
  have unique : q.heavyClasses H J ⊆ {K} := by
    intro D hd
    obtain ⟨dc,X,hx⟩ := mem_selected.mp hd
    obtain ⟨xd,xt⟩ := mem_sdiff.mp hx
    rcases closed X (component_sub dc xd) with xk|⟨_,_,I,hi,xi⟩
    · exact mem_singleton.mpr ((component_eq dc xd).trans (component_eq hc xk).symm)
    exact (xt (mem_filter.mp (component_sub hi.1 xi)).1).elim
  have := card_le_card unique
  rw [card_singleton] at this
  omega

theorem main_extra (hm : q.MainContact H T J U) :
    q.valence H U < q.valence T U := by
  obtain ⟨_,V,v,_⟩ := hm
  obtain ⟨i,j,rfl,rfl,adj⟩ := v
  obtain ⟨held,absent⟩ := mem_sdiff.mp (edgeGraph_adj.mp adj).1
  exact card_lt_card ⟨q.linksAt_mono b.keeps _,fun h => absent
    (mem_filter.mp (h (q.linksAt_pair held))).1⟩

variable (C : q.CycleSet J)
theorem main_certificate (hk : 2 ≤ (q.heavyClasses H J).card) (hK : K ∈ q.heavyClasses H J) :
    (K ∩ ((q.mainEndsJ H T J).image Prod.fst ∩ q.terminals J)).Nonempty ∨
      ∃ A ∈ q.unbroken H J \ C.liveStrings H, A ⊆ K := by
  obtain ⟨U,hu,hm⟩ := b.class_main hk hK
  have uj := component_sub (mem_selected.mp hK).1 hu
  by_cases ho : U ∈ q.ordinary
  · have ht : U ∈ J ∩ q.ordinary := mem_inter.mpr ⟨uj,ho⟩
    let A := cluster (core R.graph J) (J ∩ q.ordinary) U
    have ha : A ∈ q.strings J := mem_image_of_mem _ ht
    have hua : U ∈ A := cluster_self _ ht
    exact .inr ⟨_,C.dormant b.rel b.base b.tree b.keeps ha hua (b.main_extra hm),
      q.string_in_class b.rel.1 b.base ha hK hua hu⟩
  obtain ⟨un,V,v,ok⟩ := hm
  have vj := (q.indexed_local (sdiff_subset.trans b.tree.sub) v).2
  have hit : U ∈ (q.mainEndsJ H T J).image Prod.fst :=
    mem_image.mpr ⟨(U,V),mem_filter.mpr ⟨directed_mem.mpr ⟨un,vj,v⟩,ok⟩,rfl⟩
  exact .inl ⟨U,mem_inter.mpr ⟨hu,mem_inter.mpr ⟨hit,mem_sdiff.mpr ⟨uj,ho⟩⟩⟩⟩

theorem live_main_bound :
    (C.liveStrings H).card ≤
      (q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card +
        ((q.mainEndsJ H T J).image Prod.fst ∩ q.terminals J).card +
          (if (q.heavyClasses H J).card = 1 then 1 else 0) := by
  have hL := card_le_card (show C.liveStrings H ⊆ q.unbroken H J from filter_subset _ _)
  rw [q.unbroken_count b.rel b.base b.tree b.keeps] at hL
  by_cases hk : 2 ≤ (q.heavyClasses H J).card
  swap
  · split <;> omega
  let X := (q.mainEndsJ H T J).image Prod.fst ∩ q.terminals J
  let S := (q.heavyClasses H J).filter fun L => (L ∩ X).Nonempty
  have hS : S ⊆ q.heavyClasses H J := filter_subset _ _
  have hb : S.card ≤ X.card := by
    choose! u hu using fun L (hL : L ∈ S) => (mem_filter.mp hL).2
    refine card_le_card_of_injOn u (fun L hL => (mem_inter.mp (hu L hL)).2) ?_
    intro L hL M hM e
    exact (component_eq (mem_selected.mp (hS hL)).1 (mem_inter.mp (hu _ hL)).1).trans
      (by rw [e,← component_eq (mem_selected.mp (hS hM)).1 (mem_inter.mp (hu _ hM)).1])
  have hA (L) (hL : L ∈ q.heavyClasses H J \ S) :
      ∃ A ∈ q.unbroken H J \ C.liveStrings H, A ⊆ L := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hL
    exact (b.main_certificate C hk hl).resolve_left
      (fun he => hn (mem_filter.mpr ⟨hl,he⟩))
  choose! f hf hs using hA
  have he : (q.heavyClasses H J \ S).card ≤ (q.unbroken H J \ C.liveStrings H).card := by
    refine card_le_card_of_injOn f (fun _ hL => hf _ hL) ?_
    intro L hL M hM e
    obtain ⟨U,hu⟩ := component_nonempty (q.unbroken_mem.mp (mem_sdiff.mp (hf _ hL)).1).1
    rw [component_eq (mem_selected.mp (mem_sdiff.mp hL).1).1 (hs _ hL hu),
      component_eq (mem_selected.mp (mem_sdiff.mp hM).1).1 (hs _ hM (e ▸ hu))]
  rw [card_sdiff_of_subset hS,card_sdiff_of_subset (show C.liveStrings H ⊆ q.unbroken H J
    from filter_subset _ _),q.unbroken_count b.rel b.base b.tree b.keeps] at he
  unfold X at hb
  omega

end Reservations.Bands.Region.Schedule.BranchForest
#print axioms Reservations.Bands.Region.Schedule.BranchForest.live_main_bound
