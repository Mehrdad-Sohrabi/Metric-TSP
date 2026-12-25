import Reservations.WallLowSettlement
import Reservations.CloudWallCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! With a threshold realizing the largest set of visible directions,
every missing second loss belongs to a direction never seen at a drop.
Retain the full exterior credit for the eventual proposal ancestor. -/
noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕄" => shares C 𝔼 hc ht (T:=K₀) 𝕣
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "J" => site_rowShare 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "F" => Child.distribution E

local notation "β" => incomingOuter (𝔇) P.P
local notation "Fees" => HeadTripod.poleFee P
local notation "orig" => site_lossCell 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "due" => regionBalance hc hx C ht en m a P
local notation "paid" => fundedAt hc hx C ht en m a P
local notation "bill" => gross_openBill hc hx C ht en m a P
local notation "listing" => gross_selectedList hc hx C ht en (enlarged C 𝕃 en m) (mixedRate C 𝕃 en m a)

theorem pay_with_outer (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < due)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) :
    due + paid - P.price * selectedChange 𝕃 P ≤ P.price * (headCoeff * ((D).loss - (D).extraDebit Fees -
        HeadTripod.Cell.allowance E - β)) := by
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => lo.not_ge h.1)).1
  have uncapped := middle_uncapped hc hx C ht en m a P hp pos lo hi
  have owing := sub_pos.mp (pos.trans_le (regionBalance_le hc hx C ht en m a P))
  have positive : 0 < jointOpenBill hc hx C ht en m a P := pos_of_mul_pos_right
    ((fundedAt_nonneg hc hx C ht en m a P).trans_lt owing) ((𝔇).positive P.level).le
  obtain ⟨off,res⟩ := open_data hc hx C ht en m a P positive
  have b := gross_residual_le hc hx C ht en (enlarged C 𝕃 en m) (mixedRate C 𝕃 en m a) (listing) P
  rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hm h.1),add_zero,
    gross_freeDebt,ite_eq_right (not_or_intro hr hm)] at b
  have full : F = 1 := by
    rw [Child.distribution,min_eq_left]
    norm_num [Column.y] at lo
    linarith only [lo]
  have raw : bill - selectedChange 𝕃 P ≤ headCoeff * ((D).loss - (D).extraDebit Fees -
      HeadTripod.Cell.allowance E) := by
    have active := (lt_max_iff.mp (res.trans_le b)).resolve_left (lt_irrefl _)
    rw [gross_parentGap,max_eq_right active.le,siteDelta,site_loss_eq,
        full,one_mul,parent_middle lo hi] at b
    rw [gross_openBill,ite_eq_right off,actual,ite_eq_right hm,HeadTripod.Cell.allowance]
    have size := site_extra 𝕟 C 𝕃 hc ht (T:=K₀) P
    rw [full,one_mul,one_mul] at size
    unfold selectedChange
    linarith only [b,size]
  have transfer := merge_return hc (𝔇) (childReturn_nn 𝕃) (childReturn_root 𝕃) P
  rw [childReturn_high (𝕃) hm lo (hi.le.trans (by norm_num)),ite_eq_left uncapped] at transfer
  unfold regionBalance
  linarith only [transfer,mul_le_mul_of_nonneg_left raw (show 0 ≤ P.price from ((𝔇).positive P.level).le)]

local notation "𝕀" => enlarged C 𝕃 en m
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy
local notation "Seen" => fun z => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (Keep z) P
local notation "Src" => fun i : HeadTripod.Rows C => sideNode 𝕟 (paidAdj C (Prod.fst i)) (Prod.snd i)

def openVisible := univ.filter fun i : HeadTripod.Rows C =>
  ∃ z ∈ Set.Ioo (0:ℝ) 1, ¬ Keep z P.P ∧ i ∈ (Seen) z

local notation "Ever" => openVisible hc hx C ht en m a P

theorem open_visible_max {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (hd : ¬ Keep z P.P) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ¬ Keep t P.P ∧ (Seen) t = Ever := by
  have sub (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) (drop : ¬ Keep t P.P) : (Seen) t ⊆ Ever :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,t,ht,drop,hi⟩
  by_cases ne : (Ever).Nonempty
  · obtain ⟨j,hj,maxj⟩ := (Ever).exists_max_image (fun r => ((Src) r).val.card) ne
    obtain ⟨t,interval,dt,top⟩ := (mem_filter.mp hj).2
    refine ⟨t,interval,dt,Subset.antisymm (sub t interval dt) ?_⟩
    intro i hi
    obtain ⟨w,_,_,vis⟩ := (mem_filter.mp hi).2
    exact lower_visible hc hx C ht en m a P Base vis top (maxj i hi)
  exact ⟨z,hz,hd,Subset.antisymm (sub z hz hd) (fun i hi => (ne ⟨i,hi⟩).elim)⟩

def missingMiddle := ∑ i ∈ (D).live.filter (· ∉ Ever),
  ((∑ v ∈ (D).rem, (D).share i v) - (D).kept i)

local notation "missing" => missingMiddle hc hx C ht en m a P
variable (t : ℝ)
local notation "M" => liveCell hc hx C ht en P (Keep t)
local notation "q₀" => fun v w => (1+E)/2 - HeadTripod.Cell.lesser (M) v w +
  HeadTripod.Cell.target (M) Fees v w
local notation "charge" => P.price * selectedChange 𝕃 P

theorem middle_restore (seen : (Seen) t = Ever)
    (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < due)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4)
    {v w : Fin P.children.card} (vw : v ≠ w) (large : (D).large = {v,w})
    (small : (M).target Fees v w < 1/2) :
    due + paid - charge ≤ P.price * (headCoeff *
      (HeadTripod.Middle.D E - (q₀) v w + missing - β)) := by
  have split : (M).loss + missing = (D).loss := by
    have e := split_second hc hx C ht en P (Keep t)
    unfold absentSecond at e
    dsimp only at seen
    rw [seen] at e
    exact e
  have poles : (M).large = {v,w} := large
  have est : (M).loss - (M).extraDebit Fees ≤ (M).lesser v w - (M).target Fees v w := by
    have hv := (M).large_sub (show v ∈ (M).large by simp [poles])
    have hw := (M).large_sub (show w ∈ (M).large by simp [poles])
    have hj : ∀ i ∈ (M).rem, 0 ≤ Fees i := fun i _ => HeadTripod.poleFee_nn P hx i
    have av : 0 ≤ (M).topDef v + Fees v := add_nonneg (le_max_left _ _) (hj _ hv)
    have aw : 0 ≤ (M).topDef w + Fees w := add_nonneg (le_max_left _ _) (hj _ hw)
    unfold HeadTripod.Cell.target at small ⊢
    rw [(M).two_extra vw (by rw [poles];ext;simp) Fees hj,min_eq_right (by linarith only [small,aw]),
      min_eq_right (by linarith only [small,av])]
    linarith only [(M).away_poles vw hv hw]

  have pay := pay_with_outer hc hx C ht en m a P hp pos lo hi
  refine pay.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ head_nn)
    ((𝔇).positive P.level).le)
  change (D).loss - (M).extraDebit Fees - HeadTripod.Cell.allowance E - β ≤ _
  unfold HeadTripod.Cell.allowance HeadTripod.Middle.D
  linarith only [split,est]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.open_visible_max
#print axioms Reservations.Review.Initial.Access.LowWalls.middle_restore
