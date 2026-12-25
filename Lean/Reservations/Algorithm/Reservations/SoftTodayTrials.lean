import Reservations.SoftTodayArms
import Reservations.SoftTodayEnds

/-!
# Coverage of all nonbranching and branching marked terminals

Every terminal of core degree at least three has a successful incident
test if the tree edges at its immediate neighbors stay in the core and
its own incident edges stay heavy. In particular this applies whenever
the heavy forest spans the block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {p t u v : Piece n}

def clearAt (q : Schedule R R.children) (H T : Labels q.final.card) (J : Finset (Piece n))
    (p : Piece n) :=
  ∀ i, (q.indexed T).Adj p i →
    (q.indexed H).Adj p i ∧ ∀ j, (q.indexed T).Adj i j → j ∈ usable R.graph J i

theorem terminal_trial (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card)
    (hp : p ∈ q.terminals J) (deg : 3 ≤ (usable R.graph J p).card)
    (clean : q.clearAt H T J p) :
    ∃ e ∈ H, q.endTrial T J p e := by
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
  have vj := (q.indexed_local ht.sub pv).2
  have vp := q.indexed_pool_core hj (q.indexed_mono hh.sub (clean _ pv).1)
  have no := a.no_sibling (mem_filter.mp hj).2 deg vp (q.ordinary_degree hb vj (ord _ pv))
  have vw : v ≠ w := fun eq => no (eq.symm ▸ uw)
  have wr := wv.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))
  obtain ⟨t,c⟩ := full v w pv (mem_erase.mpr ⟨wp,hw⟩) vw wr
  exact pay _ _ pv c (c.arm_test (mem_filter.mp hj).2 sub hc ac pv a.inside pu vu.symm
    no uw (mem_erase.mpr ⟨vw.symm,hw⟩) wr.symm)

theorem spanning_terminal_trial (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card)
    (hp : p ∈ q.terminals J) (deg : 3 ≤ (usable R.graph J p).card) :
    ∃ e, q.endTrial H J p e := by
  obtain ⟨e,_,he⟩ := terminal_trial hj hh ht hn hp deg
    (fun _ pi => ⟨pi,fun _ ij => q.indexed_pool_core hj (q.indexed_mono hh.sub ij)⟩)
  exact ⟨e,he⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.terminal_trial
#print axioms Reservations.Bands.Region.Schedule.spanning_terminal_trial
