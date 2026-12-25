import Reservations.SpokeAdvanceCapIntegral
import Reservations.SpokeAdvanceActiveBoard
import Reservations.SiteTodayDeficit

/-! The logarithmic integral only needs losses at pieces incident
to a usable spoke. Combining those losses with the raw-cut saving
leaves the complete §9 credit available. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
namespace Board
variable (A : Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T)

include hh hT in
theorem live_prefix :
    L.PrefixPieces T (ceiling d j h) (A.livePieces h) (L.reachedTree T (ceiling d j h)) := by
  have p := A.prefix_data (window d j hh) hT
  exact ⟨fun _ hu _ hv => p.disj _ (A.live_sub hu) _ (A.live_sub hv),
    fun _ hu => p.closed _ (A.live_sub hu),fun i hi _ hu => p.away i hi _ (A.live_sub hu),
    fun _ hu => p.inside _ (A.live_sub hu), fun _ hu => p.before _ (A.live_sub hu)⟩

include hT in
theorem live_rent :
    A.liveBurden hh / 2 ≤ prefixRent c x (ceiling d j h)
      (A.livePieces h) (L.reachedTree T (ceiling d j h)) := by
  let t := ceiling d j h
  let w := window d j hh
  rw [liveBurden,sum_div]
  refine sum_le_sum fun K hK => ?_
  have z := A.locate (A.live_sub hK)
  have reached : K ∈ L.reached T t ((A.pieces t).biUnion id) := by
    rw [A.all_pieces w hT]
    exact A.live_sub hK
  have eq : (L.reachedTree T t K).filter (fun e => c e < t) = L.reachedTree T t K :=
    filter_true_of_mem fun _ he => (mem_filter.mp (mem_filter.mp
      (mem_inter.mp (mem_inter.mp he).1).2).1).2
  have cnt : ((L.reachedTree T t K).card : ℝ) + 1 = K.card := by
    exact_mod_cast reached_card hT reached
  rw [deficit,dite_eq_left z,eq]
  have use := setting_discount hx d j t K (z.below w) (z.proper w)
  rw [←cnt,add_sub_cancel_right] at use
  exact use

end Board

variable (A : ∀ j, Board L j)

def liveLosses (j : ℤ) (a : Cell) : ℝ :=
  if hh : cutoff a ∈ Set.Ioc 0 0.07204 then (A j).liveBurden hh else 0

theorem live_losses_nn (j : ℤ) (a : Cell) : 0 ≤ liveLosses A j a := by
  rw [liveLosses]
  split
  · exact Board.live_nonneg _ _
  exact le_rfl

variable [NeZero n] (P : Spokes.Partition (Thresholds.events L J)) (hT : Bands.Greedy L.priorityKey T)
open Thresholds

include hT in
theorem both_credits (ht : 0 < t) :
    ∃ B Q, L.PrefixPieces T t B Q ∧
      L.clearPrice t / 2 + credit P (liveLosses A) t ≤ prefixRent c x t B Q := by
  by_cases hit : ∃ z ∈ J ×ˢ P.cells, within d z.1 z.2 t
  · obtain ⟨⟨j,a⟩,mem,p⟩ := hit
    obtain ⟨hj,ha⟩ := mem_product.mp mem
    have z := cell_bound P ha
    have hh : cutoff a ∈ Set.Ioc 0 0.07204 :=
      ⟨(by norm_num : (0:ℝ) < 0.046).trans_le z.1,z.2⟩
    obtain ⟨w,eq⟩ := transfer P hj ha p ((A j).live_prefix hh hT)
    refine Persistence.clear_plus hT ht w ?_ (fun _ hC _ hK => (A j).off_clear P hj ha p hK hC)
    rw [credit,eq,sum_eq_single_of_mem (j,a) mem,ite_eq_left p]
    · change liveLosses A j a / 2 ≤ _
      rw [liveLosses,dite_eq_left hh]
      exact (A j).live_rent hh hT
    rintro ⟨k,b⟩ hne ne
    exact ite_eq_right fun q => ne (Prod.ext (Thresholds.disjoint P (mem_product.mp hne).2 ha q p).1
      (Thresholds.disjoint P (mem_product.mp hne).2 ha q p).2)
  have zero : credit P (liveLosses A) t = 0 := sum_eq_zero fun z hz =>
    ite_eq_right fun q => hit ⟨z,hz,q⟩
  refine Persistence.clear_plus hT ht (A:=∅) (O:=fun _ => ∅)
    (by constructor <;> simp) ?_ (by simp)
  simp only [zero,prefixRent,sum_empty,le_refl]

include hT in
theorem live_integral (W : Realized L T) (hc : IsMetric c) :
    worth P (liveLosses A) ≤ priceSlack W - L.joint hc :=
  Persistence.integrated_cap W hc hT P _ (fun _ ht => both_credits A P hT ht)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.live_integral
