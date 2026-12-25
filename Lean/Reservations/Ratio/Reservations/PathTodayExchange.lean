import Reservations.PathTodayBoundary

/-!
# §6.7. Exchanging skipped strings in an arbitrary active block

Minimize overlap with the original basis, keeping all ordinary links,
all tested links and both ends of every originally intact string. The
set of intact strings cannot grow, by the rank count. Thus every old
link still present belongs to one of the protected classes.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2900000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J A : Finset (Piece n)}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

def pinnedLinks (H T : Labels q.final.card) (J : Finset (Piece n)) :=
  H.filter fun e => e ∈ q.insideLinks J ∨ e ∈ q.trialEdges T J ∨ e ∈ q.retainedRims H J

theorem pinned_inside (hj : q.relevant J) (h : q.First H J)
    (hf : q.pinnedLinks H T J ⊆ F) :
    q.insideLinks J ⊆ F := by
  intro e he
  exact hf (mem_filter.mpr ⟨q.no_internal_cycle hj h he,.inl he⟩)

theorem pinned_preserves (hj : q.relevant J) (h : q.First H J)
    (f : Forest F (q.heavyPool J)) (hf : q.pinnedLinks H T J ⊆ F) :
    q.unbroken H J = q.unbroken F J := by
  apply q.unbroken_eq hj h.1 f
  intro A ha
  obtain ⟨has,hi⟩ := q.unbroken_mem.mp ha
  refine q.unbroken_mem.mpr ⟨has,fun e he => hf (mem_filter.mpr ⟨hi he,?_⟩)⟩
  by_cases hin : e ∈ q.insideLinks J
  · exact .inl hin
  exact .inr (.inr (mem_biUnion.mpr ⟨_,ha,mem_sdiff.mpr ⟨he,hin⟩⟩))

theorem other_skipped (hj : q.relevant J) (h : q.First H J)
    (f : Forest F (q.heavyPool J)) (hf : q.pinnedLinks H T J ⊆ F)
    (he : e ∈ F ∩ H) (hn : e ∉ q.pinnedLinks H T J) :
    ∃ p ∈ q.heavyPool J \ F, p ∉ H ∧ ¬Paths.Search.joined (F.erase e) p := by
  obtain ⟨hef,heh⟩ := mem_inter.mp he
  have hout : e ∉ q.insideLinks J := fun h' => hn (mem_filter.mpr ⟨heh,.inl h'⟩)
  obtain ⟨U,V,hu,_,huv,_⟩ := q.good_end hj.1 (h.1.sub heh) T
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ hu
  have hes : e ∈ q.stringEdges J A := by
    refine mem_filter.mpr ⟨h.1.sub heh,?_⟩
    have hm : U ∈ Sym2.map q.U e := by rw [huv]; simp
    induction e using Sym2.ind with
    | _ i j =>
      change U ∈ s(q.U i,q.U j) at hm
      rcases Sym2.mem_iff.mp hm with eq|eq
      · exact ⟨i,Sym2.mem_mk_left _ _,eq ▸ (cluster_self _ hu : U ∈ A)⟩
      exact ⟨j,Sym2.mem_mk_right _ _,eq ▸ (cluster_self _ hu : U ∈ A)⟩
  have her : e ∈ q.rimLinks J A := mem_sdiff.mpr ⟨hes,hout⟩
  have hb : A ∉ q.unbroken H J := fun hw =>
    hn (mem_filter.mpr ⟨heh,.inr (.inr (mem_biUnion.mpr ⟨A,hw,her⟩))⟩)
  have hc : A ∉ q.unbroken F J := by rwa [← q.pinned_preserves hj h f hf]
  obtain ⟨p,hp,hp'⟩ := not_subset.mp (show ¬ q.StringIntact F J A from
    fun hi => hc (q.unbroken_mem.mpr ⟨ha,hi⟩))
  have hpr : p ∈ q.rimLinks J A :=
    mem_sdiff.mpr ⟨hp,fun hi => hp' (q.pinned_inside hj h hf hi)⟩
  have ne : e ≠ p := fun g => hp' (g ▸ hef)
  refine ⟨p,mem_sdiff.mpr ⟨(mem_filter.mp hp).1,hp'⟩,?_,
    q.rim_separates hj ha her hpr f.sub hef hp'⟩
  intro hpH
  apply hb
  refine q.unbroken_mem.mpr ⟨ha,fun u hu => ?_⟩
  by_cases hi : u ∈ q.insideLinks J
  · exact q.no_internal_cycle hj h hi
  have hr : u ∈ q.rimLinks J A := mem_sdiff.mpr ⟨hu,hi⟩
  rw [q.rim_exhaust hj ha her hpr ne,mem_insert,mem_singleton] at hr
  exact hr.elim (fun g => g.symm ▸ heh) (fun g => g.symm ▸ hpH)

-- Use the fundamental cut exchange before introducing the price book.
private theorem exchange_one_link {m : ℕ} {H F : Labels m} {e p : Label m}
    (h : Forest H F) (hf : F ⊆ TSPGap.edgeFinset m) (he : e ∈ H) (hp : p ∈ F \ H)
    (hn : ¬Paths.Search.joined (H.erase e) p) :
    Forest (insert p (H.erase e)) F := by
  have hs : insert p (H.erase e) ⊆ F :=
    insert_subset (mem_sdiff.mp hp).1 ((erase_subset _ _).trans h.sub)
  have ac : (edgeGraph (insert p (H.erase e))).IsAcyclic := by
    induction p using Sym2.ind with
    | _ i j =>
      have ha := isAcyclic_of_subset (erase_subset e H) h.acyclic
      have hm : ¬(edgeGraph (H.erase e)).Reachable i j := hn
      refine IsAcyclic.anti ?_ (ha.sup_edge_of_not_reachable hm)
      intro u v huv
      obtain ⟨h₁,h₂⟩ := edgeGraph_adj.mp huv
      rw [sup_adj,edge_adj]
      rcases mem_insert.mp h₁ with eq|ht
      · exact Or.inr ⟨Sym2.eq_iff.mp eq,h₂⟩
      exact Or.inl (edgeGraph_adj.mpr ⟨ht,h₂⟩)
  obtain ⟨B,hB,hk⟩ := Paths.Graphic.extend hf hs ac
  have hc : B.card ≤ (insert p (H.erase e)).card := by
    have heq : B.card = H.card := by exact_mod_cast add_right_cancel ((hB.count hf).trans (h.count hf).symm)
    rw [heq,card_insert_of_notMem (fun hh =>
      (mem_sdiff.mp hp).2 (mem_erase.mp hh).2),card_erase_of_mem he]
    have := card_pos.mpr (show H.Nonempty from ⟨_,he⟩)
    omega
  rw [eq_of_subset_of_card_le hk hc]
  exact hB

theorem exchange_skipped (hj : q.relevant J) (h : q.First H J) (T : Labels q.final.card) :
    ∃ F, Forest F (q.heavyPool J) ∧ q.pinnedLinks H T J ⊆ F ∧
      F ∩ H ⊆ q.pinnedLinks H T J := by
  let L := (q.heavyPool J).powerset.filter fun K =>
    Forest K (q.heavyPool J) ∧ q.pinnedLinks H T J ⊆ K
  have hh : H ∈ L := mem_filter.mpr ⟨mem_powerset.mpr h.1.sub,h.1,filter_subset _ _⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image L (fun K => (K ∩ H).card) ⟨H,hh⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp hF).2
  refine ⟨F,f,hf,fun e he => ?_⟩
  by_contra hn
  obtain ⟨p,hp,hp',sep⟩ := q.other_skipped hj h f hf he hn
  have hu := exchange_one_link f (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
    (mem_inter.mp he).1 hp sep
  have hL : insert p (F.erase e) ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr hu.sub,hu,fun z hz => mem_insert_of_mem (mem_erase.mpr
      ⟨fun g => hn (g ▸ hz),hf hz⟩)⟩
  have hsub : insert p (F.erase e) ∩ H ⊆ (F ∩ H).erase e := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_erase.mp ((mem_insert.mp hz).resolve_left (fun g => hp' (g ▸ hz')))
    exact mem_erase.mpr ⟨h₁,mem_inter.mpr ⟨h₂,hz'⟩⟩
  exact (card_erase_lt_of_mem he).not_ge ((hmin _ hL).trans (card_le_card hsub))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.exchange_skipped
