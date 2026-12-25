import Reservations.PathAdvanceWeakRates
import Reservations.PathAdvanceCutStructure
import Reservations.PathAdvanceTerminalCuts

/-!
# The subset of weak cut isolates left after the actual cut deficiency

At a degree-two terminal cut, a remaining weak isolate must have
either sixteen ordinary neighbors or a terminal bond greater than
.108. The complementary isolates have load at most .951. The cut
on all of them at once pays their .049 charges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def busySplits (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.poorSplits J).filter fun W =>
    16 ≤ ((J ∩ q.ordinary).filter (R.graph.Adj W)).card ∨
    3 ≤ ((q.terminals J).filter (R.graph.Adj W)).card ∨
    ∃ V ∈ q.terminals J, 0.108 < q.bond q.F W V

theorem busy_unmarked (hw : W ∈ q.busySplits J) (hm : (q.marked J).card = 0) :
    16 ≤ ((J ∩ q.ordinary).filter (R.graph.Adj W)).card ∨
    3 ≤ ((q.terminals J).filter (R.graph.Adj W)).card := by
  obtain ⟨poor,a|b|⟨V,hv,high⟩⟩ := mem_filter.mp hw
  · exact .inl a
  · exact .inr b
  have no (U) : U ∉ q.marked J := by rw [card_eq_zero.mp hm]; simp
  obtain ⟨weak,notRich⟩ := mem_sdiff.mp poor
  exact (notRich (mem_filter.mpr ⟨weak,no W,V,hv,no V,high⟩)).elim

theorem loadByDegree (I : Finset (Piece n)) (W) (m : ℝ)
    (h : ∀ V ∈ I, q.bond q.F W V ≤ m) :
    (∑ V ∈ I, q.bond q.F W V) ≤ ((I.filter (R.graph.Adj W)).card:ℝ)*m := by
  have eq : (∑ V ∈ I.filter (R.graph.Adj W), q.bond q.F W V) =
      ∑ V ∈ I, q.bond q.F W V := by
    refine sum_subset (filter_subset _ _) fun V hv no => ?_
    exact ite_eq_right (fun ha => no (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩))
  rw [← eq,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun V hv => h V (mem_filter.mp hv).1

theorem quiet_load (hw : W ∈ q.poorSplits J \ q.busySplits J) : q.loadIn J W ≤ 0.951 := by
  obtain ⟨poor,no⟩ := mem_sdiff.mp hw
  have a : ((J ∩ q.ordinary).filter (R.graph.Adj W)).card ≤ 15 := by
    by_contra! many
    exact no (mem_filter.mpr ⟨poor,.inl many⟩)
  have b : ((q.terminals J).filter (R.graph.Adj W)).card ≤ 2 := by
    by_contra! many
    exact no (mem_filter.mpr ⟨poor,.inr (.inl many)⟩)
  have c : ((J ∩ q.ordinary).filter (R.graph.Adj W)).card ≤ (15:ℝ) := by exact_mod_cast a
  have d : ((q.terminals J).filter (R.graph.Adj W)).card ≤ (2:ℝ) := by exact_mod_cast b
  have ha := loadByDegree (q:=q) (J ∩ q.ordinary) W 0.049 (fun U hu => by
    rw [q.bond_rev q.F W U]
    exact ((mem_filter.mp (mem_sdiff.mp poor).1).2 U hu).le)
  have hb := loadByDegree (q:=q) (q.terminals J) W 0.108 (fun V hv => by
    by_contra! high
    exact no (mem_filter.mpr ⟨poor,.inr (.inr ⟨V,hv,high⟩)⟩))
  rw [loadIn,← sum_inter_add_sum_sdiff J q.ordinary,← terminals]
  linarith only [c,d,ha,hb]

theorem quiet_debit (hx : x ∈ subtourLP n) (hj : q.relevant J) :
    0.049*((q.poorSplits J).card:ℝ) ≤ q.cutDeficit J + 0.049*((q.busySplits J).card:ℝ) := by
  let I := q.poorSplits J \ q.busySplits J
  have sub : I ⊆ q.terminals J := by
    intro W hw
    have w := (mem_sdiff.mp (mem_sdiff.mp hw).1).1
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp w).1).1).1
  have ne : (J \ I).Nonempty := by
    obtain ⟨U,hu⟩ := hj.2.1
    exact ⟨U,mem_sdiff.mpr ⟨(mem_inter.mp hu).1,fun hi =>
      (mem_sdiff.mp (sub hi)).2 (mem_inter.mp hu).2⟩⟩
  have cut := q.cut_loading hx (q.blocks.sub J (mem_filter.mp hj.1).1)
    (sub.trans (q.terminal_sub J)) ne
  have lim := sum_le_sum (s:=I) (g:=fun _ => (0.951:ℝ)) fun W hw => quiet_load hw
  rw [sum_const,nsmul_eq_mul] at lim
  have h : (I.card:ℝ) + (q.busySplits J).card = (q.poorSplits J).card := by
    exact_mod_cast card_sdiff_add_card_eq_card
      (show q.busySplits J ⊆ q.poorSplits J from filter_subset _ _)
  linarith only [cut,lim,h]

def fanCuts (q : Schedule R R.children) (J : Finset (Piece n)) :=
  q.busySplits J ∩ q.lowCuts J

theorem fan_degree (hm : (q.marked J).card = 0) (hw : W ∈ q.fanCuts J) :
    16 ≤ ((J ∩ q.ordinary).filter (R.graph.Adj W)).card ∧
      ((q.terminals J).filter (R.graph.Adj W)).card = 2 := by
  obtain ⟨busy,low⟩ := mem_inter.mp hw
  have eq := lowCuts_exact low
  exact ⟨(busy_unmarked busy hm).resolve_right (by omega),eq⟩

theorem fan_count (hj : q.relevant J) :
    (q.busySplits J).card + 3*(q.splitIsolates J).card + 6 ≤
      (q.fanCuts J).card + 3*(q.terminals J).card := by
  have sub : q.busySplits J ⊆ q.splitIsolates J := by
    intro W hw
    exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1).1
  have a := card_le_card (sdiff_subset_sdiff sub
    (show q.lowCuts J ⊆ q.lowCuts J from Subset.rfl))
  rw [card_sdiff_of_subset (show q.lowCuts J ⊆ q.splitIsolates J from filter_subset _ _)] at a
  have b := card_sdiff_add_card_inter (q.busySplits J) (q.lowCuts J)
  unfold fanCuts
  by_cases ne : (q.splitIsolates J).Nonempty
  · have := split_limit ne
    have := card_le_card (show q.lowCuts J ⊆ q.splitIsolates J from filter_subset _ _)
    omega
  have := q.relevant_two hj
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
  omega

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem fan_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.localGap A G J + 0.595*(q.spare (B.heavy J) J:ℝ) +
      0.074*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
        0.049*((q.fanCuts J).card:ℝ) + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
        0.418*(q.cycles J:ℝ) + q.cutDeficit J := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have card : (N.claimants.card:ℝ) ≤ ((q.splitIsolates J).card:ℝ) :=
    by exact_mod_cast N.claim_split
  have sub : ((q.splitIsolates J).card:ℝ) ≤ ((q.isolates J).card:ℝ) :=
    by exact_mod_cast (card_le_card (show q.splitIsolates J ⊆ q.isolates J from filter_subset _ _))
  have cnt : ((q.busySplits J).card:ℝ) + 3*((q.splitIsolates J).card:ℝ) + 6 ≤
      ((q.fanCuts J).card:ℝ) + 3*((q.terminals J).card:ℝ) := by exact_mod_cast fan_count hj
  have first := P.branch_net A G N hx hq hs hsat
  have count := N.initial_exception_rates
  unfold spare at first count ⊢
  push_cast at first count ⊢
  linarith only [first,N.weak_rates hx hq,count,card,sub,cnt,quiet_debit hx hj,
    mul_nonneg qe_nonneg (q.hard_nn hx J),q.bridgeCreditAt_nn hx hj.1,
    mul_nonneg tariff_values.2.1 (N.free_nn hx)]

end PriceRun

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.fan_limit
