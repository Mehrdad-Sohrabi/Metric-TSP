import Reservations.PathTodayTerminalContact

/-!
# §6.7. A contact in each heavy component

A nontrivial component in a disconnected heavy forest has a tree link
to its complement. If this link leaves from an ordinary vertex, it
certifies an intact string outside the circuit. Otherwise it certifies
a terminal contact. Distinct components give distinct certificates.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A K : Finset (Piece n)}
  {U V W X Y Z : Piece n} {H T : Labels q.final.card}

theorem class_exit (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hd : 2 ≤ (q.heavyClasses H J).card + (q.isolates J).card)
    (hK : K ∈ q.heavyClasses H J) :
    ∃ U ∈ K, 1 ≤ q.valence H U ∧ q.valence H U < q.valence T U := by
  have hc := (mem_selected.mp hK).1
  have hs : K ⊂ J := by
    refine ⟨component_sub hc,fun h => ?_⟩
    have he := Subset.antisymm (component_sub hc) h
    subst K
    have he' := q.component_count hj.1 hh
    rw [component_single hc,card_singleton] at he'
    omega
  obtain ⟨U,hu,V,hv,hUV,hVK⟩ := cross_of_connected (q.block_spanning
    (mem_filter.mp hj.1).1 t) hs (component_nonempty hc)
  refine ⟨U,hu,?_,?_⟩
  · have h₂ := (q.heavy_class_two hj hh hK).trans
      (card_le_card (inter_subset_left : K ∩ q.terminals J ⊆ K))
    have hsub : ({U} : Finset _) ⊂ K :=
      ⟨singleton_subset_iff.mpr hu,fun he => by
        have := card_le_card he
        rw [card_singleton] at this
        omega⟩
    obtain ⟨W,hw,X,hx,ha,_⟩ := cross_of_connected (component_connected hc)
      hsub (singleton_nonempty _)
    rw [mem_singleton] at hw
    rw [← hw,q.neighbor_valence (hh.sub.trans inter_subset_right)]
    exact card_pos.mpr ⟨X,mem_filter.mpr ⟨component_sub hc hx,ha⟩⟩
  rw [q.neighbor_valence (hh.sub.trans inter_subset_right),q.neighbor_valence t.sub]
  refine card_lt_card ⟨?_,fun h' => ?_⟩
  · intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,q.indexed_mono hk he⟩
  exact hVK (component_adj hc hu hv (mem_filter.mp (h' (mem_filter.mpr ⟨hv,hUV⟩))).2)

theorem class_certificate (C : q.CycleSet J)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hd : 2 ≤ (q.heavyClasses H J).card + (q.isolates J).card)
    (hK : K ∈ q.heavyClasses H J) :
    (K ∩ q.terminalContacts H T J).Nonempty ∨
      ∃ A ∈ q.unbroken H J \ C.liveStrings H, A ⊆ K := by
  obtain ⟨U,hu,h₁,h₂⟩ := q.class_exit hj hh t hk hd hK
  have hu' := component_sub (mem_selected.mp hK).1 hu
  by_cases ho : U ∈ q.ordinary
  · have ht : U ∈ J ∩ q.ordinary := mem_inter.mpr ⟨hu',ho⟩
    let A := cluster (core R.graph J) (J ∩ q.ordinary) U
    have ha : A ∈ q.strings J := mem_image_of_mem _ ht
    have hua : U ∈ A := cluster_self _ ht
    exact .inr ⟨_,C.dormant hj hh t hk ha hua h₂,q.string_in_class hj.1 hh ha hK hua hu⟩
  exact .inl ⟨_,mem_inter.mpr ⟨hu,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu',ho⟩,h₁,h₂⟩⟩⟩

theorem live_bound (C : q.CycleSet J)
    (hj : q.relevant J) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hd : 2 ≤ (q.heavyClasses H J).card + (q.isolates J).card) :
    (C.liveStrings H).card ≤
      (q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card +
        (q.terminalContacts H T J).card := by
  let S := (q.heavyClasses H J).filter fun L => (L ∩ q.terminalContacts H T J).Nonempty
  have hS : S ⊆ q.heavyClasses H J := filter_subset _ _
  have hb : S.card ≤ (q.terminalContacts H T J).card := by
    choose! u hu using fun L (hL : L ∈ S) => (mem_filter.mp hL).2
    refine card_le_card_of_injOn u (fun L hL => (mem_inter.mp (hu L hL)).2) ?_
    intro L hL M hM eq
    exact (component_eq (mem_selected.mp (hS hL)).1 (mem_inter.mp (hu _ hL)).1).trans
      (by rw [eq,← component_eq (mem_selected.mp (hS hM)).1 (mem_inter.mp (hu _ hM)).1])
  have hA (L) (hL : L ∈ q.heavyClasses H J \ S) :
      ∃ A ∈ q.unbroken H J \ C.liveStrings H, A ⊆ L := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hL
    exact (q.class_certificate C hj h t hk hd hl).resolve_left
      (fun he => hn (mem_filter.mpr ⟨hl,he⟩))
  choose! f hf hs using hA
  have he : (q.heavyClasses H J \ S).card ≤ (q.unbroken H J \ C.liveStrings H).card := by
    refine card_le_card_of_injOn f (fun _ hL => hf _ hL) ?_
    intro L hL M hM eq
    obtain ⟨U,hu⟩ := component_nonempty (q.unbroken_mem.mp (mem_sdiff.mp (hf _ hL)).1).1
    rw [component_eq (mem_selected.mp (mem_sdiff.mp hL).1).1 (hs _ hL hu),
      component_eq (mem_selected.mp (mem_sdiff.mp hM).1).1 (hs _ hM (eq ▸ hu))]
  have hL := card_le_card (show C.liveStrings H ⊆ q.unbroken H J from filter_subset _ _)
  rw [card_sdiff_of_subset hS,card_sdiff_of_subset (show C.liveStrings H ⊆ q.unbroken H J
    from filter_subset _ _),q.unbroken_count hj h t hk] at he
  rw [q.unbroken_count hj h t hk] at hL
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.live_bound
