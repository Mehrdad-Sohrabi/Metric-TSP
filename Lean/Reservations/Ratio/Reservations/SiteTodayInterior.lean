import Reservations.SiteTodayKept
/-!
# Joining edited or unedited pieces in the auxiliary graph (§11)

A lower edge of a spanning tree may already have been replaced by a
descendant edit. Its two endpoints remain joined by the lower graph.
Every other spanning edge in the piece is an actual stage-zero label
at the current level, and is retained in the initial core.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2300000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {j : ℤ} {h : ℝ} {t : ℝ}
  {K V : Piece n} {e : Label n} {Y : ℤ → Piece n → Labels n}
  {G M N : Edges n}

theorem joined_from_low (live : Preserved d G) (low : ∀ e ∈ below d j G, e ∈ N)
    (w : Band d j t) {R : Labels n} (cheap : ∀ e ∈ R, c e < t)
    (kept : ∀ e ∈ R, d.band e = d.s j → e ∈ N)
    (all : ∀ a ∈ V, ∀ b ∈ V, (edgeGraph R).Reachable a b) : Joined N V := by
  intro a ha b hb
  refine transport (all a ha b hb) (fun u v he => ?_)
  rcases lt_or_ge (c s(u,v)) (d.s j) with lo|hi
  · exact (live _ u v lo).mono (supp_le low)
  exact reach_of_mem (kept _ he (d.band_eq.mpr ⟨hi,(cheap _ he).trans_le w.2⟩))

theorem union_join {U : Piece n} (l : Joined N U) (r : Joined N V)
    (bridge : e ∈ betweenEdges U V) (keep : e ∈ N) : Joined N (U ∪ V) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := (mem_filter.mp bridge).2
  have path := reach_of_mem keep
  have base : ∀ a ∈ U ∪ V, (support N).Reachable x a := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact l x hx a h
    exact path.trans (r y hy a h)
  exact fun a ha b hb => (base a ha).symm.trans (base b hb)

theorem inside_mono (inside : e ∈ insideEdges V) (sub : V ⊆ K) : e ∈ insideEdges K :=
  mem_insideEdges.mpr ⟨(mem_insideEdges.mp inside).1,
    fun _ ha => sub ((mem_insideEdges.mp inside).2 _ ha)⟩

theorem between_inside {U : Piece n} (sub : U ⊆ K) (he : e ∈ betweenEdges U (K \ U)) :
    e ∈ insideEdges K := by
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  obtain ⟨hk,out⟩ := mem_sdiff.mp hb
  refine mem_insideEdges.mpr ⟨fun h => out ((Sym2.mk_isDiag_iff.mp h) ▸ ha),?_⟩
  intro v hv
  rcases Sym2.mem_iff.mp hv with rfl|rfl
  · exact sub ha
  exact hk

variable [NeZero n] {J : Finset ℤ} {A : ∀ j, Board L j}
  {hh : h ∈ Set.Ioc 0 0.07204} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
local notation "ℱ" => family J A hh hc hT

theorem join_remainder (live : Preserved d G) (lo : ∀ e ∈ below d j G, e ∈ N)
    (z : Located L j (ceiling d j h) K) (v : Valid (ℱ) Y) (keep : Keep (ℱ) Y M)
    (hj : j ∈ J) (hK : K ∈ (ℱ).pieces j)
    (use : ∀ e ∈ M, e ∈ insideEdges K → c e < ceiling d j h → d.band e = d.s j → e ∈ N) :
    Joined N ((ℱ).rest j K) := by
  have info := v j hj K hK
  refine joined_from_low live lo (window d j hh) (R:=Y j K)
    (fun e he => (mem_filter.mp (info.1 he)).2) ?_ info.2.2.1
  intro e he band
  obtain ⟨inside,up⟩ := mem_filter.mp (info.1 he)
  have mem := v.inserted hT hj hK he band
  have within := inside_mono inside (show (ℱ).rest j K ⊆ K from sdiff_subset)
  exact use e (keep j hj e mem band up (z.stable (window d j hh) within band)) within up band

theorem join_unchanged (live : Preserved d G) (sub : ∀ e ∈ M, e ∈ G)
    (z : Located L j (ceiling d j h) K) (v : Valid (ℱ) Y) (keep : Keep (ℱ) Y M)
    (hj : j ∈ J) (off : K ∉ (A j).due hh) :
    Joined (slab A h j G) K := by
  let w := window d j hh
  have cheap (e) (he : e ∈ (ℱ).old j K) : c e < ceiling d j h :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_inter.mp he).1).2).1).2
  refine joined_from_low live (lower_slab A hh) w cheap ?_ ?_
  · intro e he band
    have inside := (mem_inter.mp he).2
    have haveIt := untouched_piece v z off he band
    exact internal_slab A hh z inside (cheap _ he) band
      (sub _ (keep _ hj _ haveIt band (cheap _ he) (z.stable w inside band)))
  intro a ha b hb
  have cl : PrefixClosed (T ∩ L.lowPrefix (ceiling d j h)) K :=
    fun u hu v hv => z.closed u hu v (hv.mono (edgeGraph_mono inter_subset_right))
  exact closed_tree cl ha (spanAt_mem.mp (by rw [z.span hT w ha];exact hb))

theorem join_scheduled (live : Preserved d G) (sub : ∀ e ∈ M, e ∈ G)
    (v : Valid (ℱ) Y) (keep : Keep (ℱ) Y M)
    (r : (ℱ).Index) (edge : repair J A hh hc hT r ∈ G) :
    Joined (slab A h r.1 G) r.2.val := by
  have z := Board.at_location (called J A hh hc hT r)
  have reserve := good J A hh hc hT r
  have l := live.joined (lower_slab A hh) reserve.cell
  have b := join_remainder live (lower_slab A hh) z v keep r.1.property r.2.property
    (fun _ mem inside lower band => internal_slab A hh z inside lower band (sub _ mem))
  have inside := between_inside reserve.subset reserve.repair.choose_spec.1
  have mem := internal_slab A hh z inside reserve.repair.choose_spec.2.1
    (repair_band J A hh hc hT r) edge
  have combined := union_join l b reserve.repair.choose_spec.1 mem
  rwa [ContactFamily.rest,union_sdiff_of_subset reserve.subset] at combined

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.join_scheduled
#print axioms Reservations.Assembly.Discount.Cutoff.join_unchanged
