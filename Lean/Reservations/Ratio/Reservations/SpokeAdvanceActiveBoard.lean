import Reservations.SpokeAdvanceActiveRows
import Reservations.SpokeAdvanceFloorLayer

/-! Active contacts have a physical link to a removed child within
the whole sampled price interval. Hence their pieces cannot meet a
component counted in the unmodified raw-cut comparison of §9. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
open Spokes.PieceBudget
namespace Board
variable (A : Board L j) {h : ℝ} {K : Piece n}

def livePieces (h : ℝ) := (A.pieces (ceiling d j h)).filter fun K =>
  ∃ e ∈ A.P.contacts, part L (ceiling d j h) e.2 = K ∧ A.premium e < h

def liveBurden (hh : h ∈ Set.Ioc 0 0.07204) :=
  ∑ K ∈ A.livePieces h, deficit L (window d j hh) K

theorem live_sub : A.livePieces h ⊆ A.pieces (ceiling d j h) := filter_subset _ _

theorem live_nonneg (hh : h ∈ Set.Ioc 0 0.07204) : 0 ≤ A.liveBurden hh := by
  refine sum_nonneg fun K hK => ?_
  have z := A.locate (A.live_sub hK)
  rw [deficit,dite_eq_left z]
  exact Setting.D_nn hx (z.ne _)

theorem active_loss (hh : h ∈ Set.Ioc 0 0.07204) :
    (A.data hh).network.restricted.lost ≤ 1.10*A.liveBurden hh + 0.55*A.reserve := by
  rw [Network.restricted_lost]
  let t := ceiling d j h
  let w := window d j hh
  have live : ((A.data hh).network.pieces.filter (A.data hh).network.live) = A.livePieces h := by
    ext K
    rw [livePieces,mem_filter,mem_filter]
    exact Iff.rfl
  rw [live]
  change (∑ K ∈ A.livePieces h, A.loss w K) ≤ _
  let f := fun V => max (PieceBudget.excess x V - 0.045) 0
  have neq : ∀ K ∈ A.livePieces h, A.loss w K =
      1.10*deficit L w K + 0.55*∑ V ∈ A.children t K, f V := by
    intro K hK
    have z := A.locate (A.live_sub hK)
    rw [A.loss_eq w z,deficit,dite_eq_left z]
    rfl
  have sub : (A.livePieces h).biUnion (A.children t) ⊆ A.P.contacts.image Prod.snd := by
    intro V hv
    obtain ⟨K,_,g⟩ := mem_biUnion.mp hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp g
    exact mem_image_of_mem _ (mem_filter.mp he).1
  rw [sum_congr rfl neq,sum_add_distrib,←mul_sum,←mul_sum,
      ←sum_biUnion (fun _ _ _ _ g => A.unique_child g)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _)) (by norm_num))

theorem arranged_active (hh : h ∈ Set.Ioc 0 0.07204)
    (S : Finset (Piece n)) (hs : S = A.due hh) :
    (A.arrange hh S hs).net.restricted.lost ≤ 1.10*A.liveBurden hh + 0.55*A.reserve := by
  subst S
  exact A.active_loss hh

theorem off_clear [NeZero n] (P : Spokes.Partition (Thresholds.events L J))
    (hj : j ∈ J) (ha : a ∈ P.cells) (hit : Thresholds.within d j a t)
    (hk : K ∈ A.livePieces (cutoff a)) {C : (edgeGraph (RecursiveTSP.Price.low c t)).ConnectedComponent}
    (hc : C ∈ L.clear t) : Disjoint (compVerts C) K := by
  obtain ⟨_,e,he,partK,prem⟩ := mem_filter.mp hk
  have hi := (A.P.mem_contacts.mp he).1
  have w := Thresholds.bands P ha hit
  have act := w.1.active (A.level _ hi)
  obtain ⟨ha',hb',_⟩ := A.point_spec he
  have ne : (A.point e).1 ≠ (A.point e).2 :=
    fun eq => disjoint_left.mp (A.separate he hi) ha' (eq.symm ▸ hb')
  have lt : c (A.label e) < t := by
    rw [Thresholds.lower P hj ha hit]
    refine lt_of_le_of_lt (d.adjusted_ge _) ?_
    change Windows.clipped d (A.label e) < _
    rw [A.exact_price he]
    exact mul_lt_mul_of_pos_left (add_lt_add_right prem _) (Windows.floor_pos _ _)
  have mem : A.label e ∈ RecursiveTSP.Price.low c t := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp ne⟩,lt⟩
  have link : (edgeGraph (RecursiveTSP.Price.low c t)).Adj (A.point e).1 (A.point e).2 :=
    edgeGraph_adj.mpr ⟨mem,ne⟩
  rw [← partK,part_eq w.2 (A.level _ hi) (A.cell he) ha',← Thresholds.same_prefix P hj ha hit]
  refine disjoint_left.mpr fun v hv hv' => ?_
  have path := (spanAt_mem.mp hv').symm.mono (edgeGraph_mono (show L.lowPrefix t ⊆ RecursiveTSP.Price.low c t
    from filter_subset _ _))
  have touch := (path.trans link.reachable).symm
  exact disjoint_left.mp (L.clear_side hc act (A.P.ends _ hi).mem.2)
    (mem_compVerts.mpr ((SimpleGraph.ConnectedComponent.sound touch).trans (mem_compVerts.mp hv))) hb'

end Board
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Board.off_clear
#print axioms Reservations.Assembly.Discount.Cutoff.Board.arranged_active
