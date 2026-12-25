import Reservations.SoftNextInactive

/-! # A clear terminal with heavy valence at most one also contributes a test -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {D : Finset (Piece n)}
theorem terminal_trial_or_leaf (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card)
    (hp : p ∈ q.terminals J) (deg : 3 ≤ (usable R.graph J p).card ∨ q.valence H p ≤ 1)
    (clean : q.clearAt H T J p) :
    ∃ e ∈ H, q.endTrial T J p e := by
  rcases deg with deg|deg
  · exact terminal_trial hj hh ht hn hp deg clean
  have hb := (mem_filter.mp hj).1
  have hc := q.block_spanning hb ht
  have sub := q.indexed_le (ht.sub.trans (q.block_sub J))
  have ac := q.indexed_forest ht.acyclic
  have pj := (mem_sdiff.mp hp).1
  have ord (i) (pi : (q.indexed T).Adj p i) : i ∈ q.ordinary :=
    (q.basis_touches hh (clean _ pi).1).resolve_left (mem_sdiff.mp hp).2
  have full (i r) (pi : (q.indexed T).Adj p i) (hr : r ∈ J.erase p)
      (ir : i ≠ r) (ri : (remaining (q.indexed T) (J.erase p)).Reachable r i) :
      ∃ t, Interior R.graph (q.indexed T) J i p t := by
    obtain ⟨z,hz,iz,_⟩ := neighbor_of_reachable (q.indexed T) (J.erase p)
      (mem_erase.mpr ⟨ir.symm,hr⟩) ri
    have zp := (mem_erase.mp (mem_erase.mp hz).2).1
    have ij := (q.indexed_local ht.sub pi).2
    have de := q.ordinary_degree hb ij (ord _ pi)
    have eq : usable R.graph J i = {p,z} := by
      symm
      refine eq_of_subset_of_card_le ?_ (by rw [de,card_pair zp.symm])
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact (clean _ pi).2 _ pi.symm
      rw [mem_singleton.mp h]
      exact (clean _ pi).2 _ iz
    refine ⟨z,ij,eq,zp.symm,?_,forest_split ac pi.symm iz zp.symm⟩
    intro v _ adj
    have hv := (clean _ pi).2 _ adj
    rwa [eq,mem_insert,mem_singleton] at hv
  have pay (i s) (pi : (q.indexed T).Adj p i) (a : Interior R.graph (q.indexed T) J i p s)
      (h : Testable R.graph (q.indexed T) J i p s) : ∃ e ∈ H, q.endTrial T J p e := by
    obtain ⟨e,he,eq⟩ := OnTree.realizes (clean _ pi).1.symm
    obtain ⟨f,hf,ef⟩ := OnTree.realizes pi.symm
    have fe : f = e := Sym2.map.injective q.U_inj (ef.trans eq.symm)
    exact ⟨e,he,fe ▸ hf,i,q.options_mem.mpr ⟨pj,ord _ pi,s,a,h⟩,eq⟩
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((q.terminals J).erase p).card by
    have := card_erase_add_one hp; omega)
  have rj := (mem_sdiff.mp (mem_erase.mp hr).2).1
  have rr := mem_erase.mpr ⟨(mem_erase.mp hr).1,rj⟩
  obtain ⟨u,hu,pu,ru⟩ := neighbor_of_reachable (q.indexed T) J rr (hc _ rj _ pj)
  have ur : u ≠ r := fun eq => (mem_sdiff.mp (mem_erase.mp hr).2).2 (eq ▸ ord _ pu)
  obtain ⟨s,a⟩ := full u r pu rr ur ru
  by_cases ok : Testable R.graph (q.indexed T) J u p s
  · exact pay _ _ pu a ok
  unfold Testable at ok
  push Not at ok
  obtain ⟨w,hw,uw,wp,sw⟩ := ok
  have hw' : w ∈ J.erase u := mem_erase.mpr ⟨uw.ne.symm,hw⟩
  have pw := (a.either hc hw').resolve_right sw
  obtain ⟨v,hv,pv,wv⟩ := neighbor_of_reachable (q.indexed T) (J.erase u)
    (mem_erase.mpr ⟨wp,hw'⟩) pw.symm
  have vu := (mem_erase.mp (mem_erase.mp hv).2).1
  rw [q.neighbor_valence (hh.sub.trans inter_subset_right)] at deg
  exact (vu (card_le_one.mp deg _
    (mem_filter.mpr ⟨(q.indexed_local ht.sub pv).2,(clean _ pv).1⟩) _
    (mem_filter.mpr ⟨(q.indexed_local ht.sub pu).2,(clean _ pu).1⟩))).elim

theorem terminals_and_leaves_count (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card)
    (sub : D ⊆ q.terminals J)
    (prop : ∀ p ∈ D, 3 ≤ (usable R.graph J p).card ∨ q.valence H p ≤ 1) (clean : ∀ p ∈ D, q.clearAt H T J p) :
    (H \ q.trialEdges T J).card + D.card ≤ (q.denseEdges H T J).card := by
  have doc (p) (hp : p ∈ D) :=
    terminal_trial_or_leaf hj hh ht hn (sub hp) (prop _ hp) (clean _ hp)
  obtain ⟨i,hi⟩ := q.blocks.nonempty (mem_filter.mp hj).1
  obtain ⟨j,_⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 hi)
  have : Nonempty (Label q.final.card) := ⟨s(j,j)⟩
  choose! pick paid using doc
  have inj : Set.InjOn pick D := by
    intro p hp v hv eq
    have he := (paid v hv).2
    rw [← eq] at he
    exact (paid _ hp).2.unique he (sub hp)
  have note (e) (he : e ∈ D.image pick) : e ∈ q.denseEdges H T J ∧ e ∈ q.trialEdges T J := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have ha := (paid _ hp).2.mem (sub hp)
    exact ⟨mem_filter.mpr ⟨(paid _ hp).1,.inl (mem_sdiff.mp (mem_inter.mp ha).1).2⟩,
      (mem_inter.mp ha).2⟩
  have hd : Disjoint (H \ q.trialEdges T J) (D.image pick) :=
    disjoint_left.mpr fun e he hm => (mem_sdiff.mp he).2 (note _ hm).2
  have hs : (H \ q.trialEdges T J) ∪ D.image pick ⊆ q.denseEdges H T J :=
    union_subset (fun _ he => mem_filter.mpr ⟨(mem_sdiff.mp he).1,.inr (mem_sdiff.mp he).2⟩)
      (fun _ he => (note _ he).1)
  have h := card_le_card hs
  rwa [card_union_of_disjoint hd,card_image_of_injOn inj] at h

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.terminals_and_leaves_count
