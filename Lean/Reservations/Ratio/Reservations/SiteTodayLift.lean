import Reservations.SiteTodayPrefix
/-!
# Recovering deleted internal links and rejected contacts (§11)

At a fixed band the lower levels, retained low links, reserves and
Kruskal forest suffice to reconnect every removed internal label
and every cheap contact. The proof also works in the graph just
before an ordinary step, omitting all later ordinary attachments.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3000000
set_option maxRecDepth 9900
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {K : Piece n}
  {a b : Fin n} {N : Edges n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (Y : ℤ → Piece n → Labels n)
local notation "ℱ" => family J A hh hc hT

structure Level (j : ℤ) (N : Edges n) : Prop where
  valid : Valid (ℱ) Y
  low : Through d j N
  internal : j ∈ J → ∀ a ∈ (ℱ).edited Y, d.band a = d.s j →
    c a < ceiling d j h → L.stage a = 0 → a ∈ N
  repair : ∀ r : (ℱ).Index, r.1.val = j → Cutoff.repair J A hh hc hT r ∈ N
  spokes : j ∈ J → ∀ e ∈ ((A j).data hh).forest, (A j).label e ∈ N

namespace Level
variable {J A hh hc hT Y} (Q : Level J A hh hc hT Y j N)
include Q

theorem piece (hj : j ∈ J) (z : Located L j (ceiling d j h) K) : Joined N K := by
  let w := window d j hh
  by_cases scheduled : K ∈ (A j).due hh
  · have mem : K ∈ (ℱ).pieces j := by rw [selects];exact scheduled
    let r : (ℱ).Index := ⟨⟨j,hj⟩,⟨K,mem⟩⟩
    have p := good J A hh hc hT r
    have hY := Q.valid j hj K mem
    have right : Joined N ((ℱ).rest j K) := by
      refine Q.low.lift (R:=Y j K) (fun _ he =>
        (mem_filter.mp (hY.1 he)).2.trans_le w.2) ?_ hY.2.2.1
      intro e he band
      obtain ⟨inside,up⟩ := mem_filter.mp (hY.1 he)
      have sub : (ℱ).rest j K ⊆ K := sdiff_subset
      exact Q.internal hj e (Q.valid.inserted hT hj mem he band) band up
        (z.stable w (inside_mono inside sub) band)
    have l := Q.low.joined p.cell
    have joined := union_join l right p.repair.choose_spec.1 (Q.repair r rfl)
    change Joined N ((ℱ).child j K ∪ (K \ (ℱ).child j K)) at joined
    rw [union_sdiff_of_subset (show (ℱ).child j K ⊆ K from p.subset)] at joined
    exact joined
  have cheap (e) (he : e ∈ (ℱ).old j K) : c e < ceiling d j h :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_inter.mp he).1).2).1).2
  refine Q.low.lift (R:=(ℱ).old j K) (fun e he => (cheap e he).trans_le w.2) ?_ ?_
  · intro e he band
    exact Q.internal hj e (untouched_piece Q.valid z scheduled he band) band (cheap _ he)
      (z.stable w (mem_inter.mp he).2 band)
  intro a ha b hb
  have cl : PrefixClosed (T ∩ L.lowPrefix (ceiling d j h)) K :=
    fun u hu v hv => z.closed u hu v (hv.mono (edgeGraph_mono inter_subset_right))
  exact closed_tree cl ha (spanAt_mem.mp (by rw [z.span hT w ha];exact hb))

theorem contact (hj : j ∈ J) {e : Edge L}
    (he : e ∈ (A j).P.contacts) (cheap : (A j).premium e < h) :
    (support N).Reachable ((A j).point e).1 ((A j).point e).2 := by
  let C := (A j).data hh
  have cover := C.kruskal.covers e (mem_filter.mpr ⟨he,cheap⟩)
  let D := C.forest.filter (fun f => C.premium f ≤ C.premium e)
  have sub : D ⊆ (A j).P.contacts :=
    fun _ hf => (mem_filter.mp (C.kruskal.sub (mem_filter.mp hf).1)).1
  have walk := linked (A:=A) (j:=j) (h:=h) (S:=D) (M:=N) (N:=N) hh sub
    (fun _ hk => Q.piece hj ((A j).locate hk)) (fun _ hi => Q.low.joined ((A j).end_cell hi))
    (fun f hf => Q.spokes hj f (mem_filter.mp hf).1) he cover
  exact walk.mono (supp_le fun _ h => (Multiset.mem_add.mp h).elim id id)

theorem potential_path (band : d.band s(a,b) = d.s j) (possible : potential J A h s(a,b)) :
    (support N).Reachable a b := by
  obtain ⟨k,hk,e,he,hp,eq⟩ := possible
  have id : k = j := by
    apply d.strict_price.injective
    rw [← d.band_eq.mpr ((A k).point_spec he).2.2.2,eq,band]
  subst k
  have reach := Q.contact hk he hp
  rcases Sym2.eq_iff.mp eq with ⟨p,q⟩|⟨p,q⟩
  · rwa [←p,←q]
  rw [←q,←p]
  exact reach.symm

theorem replace (mem : s(a,b) ∈ T) (band : d.band s(a,b) = d.s j)
    (other : s(a,b) ∈ (ℱ).edited Y → ¬potential J A h s(a,b) → (support N).Reachable a b) :
    (support N).Reachable a b := by
  by_cases gone : s(a,b) ∈ (ℱ).deletedAll Y
  · obtain ⟨k,hk,removed⟩ := mem_biUnion.mp gone
    obtain ⟨K,hK,he⟩ := mem_biUnion.mp removed
    have eq := d.strict_price.injective ((Q.valid.removed_band hk hK he).symm.trans band)
    subst k
    have selected : K ∈ (A j).due hh := (selects J A hh hc hT j) ▸ hK
    have both := (mem_insideEdges.mp (mem_inter.mp (mem_sdiff.mp he).1).2).2
    exact Q.piece hk (Board.at_location selected) a (both _ (Sym2.mem_mk_left _ _))
      b (both _ (Sym2.mem_mk_right _ _))
  by_cases sp : potential J A h s(a,b)
  · exact Q.potential_path band sp
  exact other (Multiset.mem_add.mpr (.inl (mem_val.mpr (mem_sdiff.mpr ⟨mem,gone⟩)))) sp

end Level
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Level.replace
