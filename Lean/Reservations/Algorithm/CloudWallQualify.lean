import CloudWallBroad
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Largest uncovered share pays both kinds of proposal. -/
noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5000000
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
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Old" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓)
local notation "Gross" => gross_openBill hc hx C ht en m a

local notation "Base" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy
local notation "Bonus" => fun P => thresholdBonus hc hx C ht en m a P Base
local notation "debt" => regionBalance hc hx C ht en m a
local notation "credit" => fundedAt hc hx C ht en m a
local notation "claimAt" => fun P => δ P - (Gross P - (Bonus) P)
local notation "E" => Grid.excess x
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "𝕦" => Laminar.HeadSite.Access.width 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣
local notation "covered" => thresholdBonus_earns hc hx C ht en m a

local notation "wanted" => middleDue hc hx C ht en m a
local notation "request" => Bid hc hx C ht en m a
local notation "middle" => MiddleBid hc hx C ht en m a
local notation "dataAt" => ProposalData hc hx C ht
local notation "oldLow" => fun P => P ∈ Listing.regions (Old) ∨ 0 < (Bonus) P
local notation "rowData" => Bands.Region (𝔇) → Finset (HeadTripod.Rows C)

open HeadTripod.Middle (regional)

variable (P : (ProjectionBound.band c x s hs).Region)
local notation "Kid" => Fin P.children.card
local notation "Sets" => Finset (HeadTripod.Rows C)
local notation "priority" => fun v w S => Small.uncovered x P.P (P.kid v) (P.kid w) (𝕦 P S v w)
local notation "GrossClaim" => δ P - (Gross P - (Bonus) P)

/-- These are tests on the input data. In particular the final bill,
its sign and the use of a particular threshold as a maximizer are absent. -/
def Scannable (v w : Kid) (I : Piece (n+1)) (S : Sets) : Prop :=
  dataAt P v w I S ∧
   ((E P.P ≤ 0.24 ∧ 0 < (priority) v w S ∧
     (P.P ∈ (𝕃).removals → 2 * 𝕦 P S v w + E P.P ≤ 𝕀 P.P) ∧
     (S = (D P).live ∨ ∃ K, S = (liveCell hc hx C ht en P K).live)) ∨
    ((Column.y:ℝ) < E P.P ∧ (D P).large = {v,w} ∧
     (S = (D P).live ∨ ∃ K, S = (liveCell hc hx C ht en P K).live)))

local notation "fits" => Scannable hc hx C ht en m P

def Strongest (v w : Kid) (I : Piece (n+1)) (S : Sets) : Prop :=
  fits v w I S ∧ ∀ i j A T, fits i j A T → (priority) i j T ≤ (priority) v w S

local notation "wins" => Strongest hc hx C ht en m P

theorem scored_middle {v w : Kid} {I : Piece (n+1)} {S : Sets}
    (on : wanted P) (b : middle P v w I S) : fits v w I S :=
  by
    obtain ⟨t,_,_,e⟩ := b.active
    exact ⟨b.input,.inr ⟨on.2.1,b.columns,.inr ⟨Keep t,e⟩⟩⟩

private theorem same_fee {i j v w : Kid} (eq : ({i,j} : Finset Kid) = {v,w}) :
    Small.reserve x P.P (P.kid i) (P.kid j) + Small.fees x P.P (P.kid i) (P.kid j) =
    Small.reserve x P.P (P.kid v) (P.kid w) + Small.fees x P.P (P.kid v) (P.kid w) := by
  have h := congrArg (fun s : Finset Kid => (s : Set Kid)) eq
  simp only [coe_insert,coe_singleton] at h
  rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  unfold Small.reserve Small.fees
  ring

theorem replace_middle {i j v w : Kid} {A I : Piece (n+1)} {T S : Sets}
    (on : wanted P) (old : middle P i j A T) (win : wins v w I S) :
    BroadMiddleBid hc hx C ht en m a P v w I S := by
  have high := win.1.2.resolve_left fun h =>
    on.2.1.not_ge (h.1.trans (by norm_num [Column.y]))
  obtain ⟨q,z,hz,zq,lt,tight,share,mass,fee,_,paid⟩ := old.earned
  have same := same_fee P (old.columns.symm.trans high.2.1)
  have gain := win.2 i j A T (scored_middle hc hx C ht en m a P on old)
  simp only [Small.uncovered] at gain
  rw [same] at gain
  have up : 𝕦 P T i j ≤ 𝕦 P S v w := by linarith only [gain]
  let q' := 1/2 - 𝕦 P S v w + z
  have dec : q' ≤ q := by unfold q'; linarith only [up,mass]
  refine ⟨win.1.1,old.remains,high.2.1,q',z,hz,?_,dec.trans_lt lt,
    fun he => dec.trans_lt (tight he),share.trans up,?_,fee.trans same,
    HeadTripod.Middle.capped _ _ _,paid.trans ?_⟩
  · unfold q'; linarith only [win.1.1.upper]
  · unfold q'; ring
  apply mul_le_mul_of_nonneg_left _ ((𝔇).positive P.level).le
  apply mul_le_mul_of_nonneg_left _ head_nn
  linarith only [dec]

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
    m en) (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals,
    a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem replace_low {i j v w : Kid} {A I : Piece (n+1)} {T S : Sets}
    (old : request P GrossClaim i j A T) (fit : fits i j A T) (win : wins v w I S) :
    request P GrossClaim v w I S := by
  have low := win.1.2.resolve_right fun h =>
    h.1.not_ge (old.small.trans (by norm_num [Column.y]))
  have d := win.1.1
  refine ⟨d.free,old.small,old.tiny,d.distinct,d.side,d.original,d.short,d.upper,
    low.2.1,low.2.2.1,old.price.trans (mul_le_mul_of_nonneg_left ?_ head_nn)⟩
  have up := win.2 i j A T fit
  have nn := F_nn (parent_excess_nn P hx)
  unfold Laminar.HeadSite.Access.charge
  split
  · rename_i hm
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up nn)
      (mixed_ok C 𝕃 en m a ok ha P.P hm).1
  exact sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add up le_rfl) nn) le_rfl


theorem scanned_low (on : (oldLow) P) :
    ∃ v w I S, request P GrossClaim v w I S ∧ fits v w I S := by
  have earn := thresholdBonus_earns hc hx C ht en m a P Base
  by_cases prev : P ∈ (Old).regions
  · have hb : (Bonus) P ≤ 0 := le_of_not_gt fun h =>
      (open_data hc hx C ht en m a P (earn h).1).1 prev
    have B := old_bid hc hx C ht en m a P ok ha prev
    refine ⟨(Old).left P,(Old).right P,(Old).inner P,(D P).live,
      { B with price := le_trans ?_ B.price },Bid.proposalData hc hx C ht en m a P B,
      .inl ⟨B.small,B.uncovered,B.income,.inl rfl⟩⟩
    rw [gross_openBill,ite_eq_left prev]
    exact sub_le_self _ (sub_nonneg.mpr hb)
  have pos := on.resolve_left prev
  have h := earn pos
  obtain ⟨due,he,liveDebt,z,hd,big⟩ := h
  have nr := (discarded hc hx C ht en m a P (Base) z ok ha due liveDebt he hd).1
  obtain ⟨v,w,I,L⟩ := live_proposal hc hx C ht en m a P (Base) z ok ha due liveDebt he hd
    (sub_pos.mp (pos.trans_le big))
  let S := (liveCell hc hx C ht en P (Keep z)).live
  have B : request P ((Bonus) P) v w I S := by
    refine ⟨L.free,L.small.le.trans (by norm_num),
      fun _ => L.small,L.distinct,L.admissible.1,?_,L.short,L.upper,L.uncovered,
      fun h => (nr h).elim,?_⟩
    · intro A hA apart
      refine L.admissible.2.2 A ?_ apart
      by_cases top : A = univ
      · exact (mem_ofBands 𝔇 𝕟).mpr (.inr (.inl top))
      exact (mem_ofBands 𝔇 𝕟).mpr (.inl (Bands.node_level hA top))
    rw [Laminar.HeadSite.Access.charge,ite_eq_right nr]
    exact big.trans L.charge
  
  refine ⟨v,w,I,S,?_,Bid.proposalData hc hx C ht en m a P B,
    .inl ⟨B.small,B.uncovered,B.income,.inr ⟨Keep z,rfl⟩⟩⟩
  rw [gross_openBill,ite_eq_right prev,gross_residual,ite_eq_right prev,sub_sub_cancel]
  exact B

theorem needed_present (on : (oldLow) P ∨ wanted P) : ∃ v w I S, fits v w I S := by
  rcases on with low | mid
  · obtain ⟨v,w,I,S,_,f⟩ := scanned_low hc hx C ht en m a P ok ha low
    exact ⟨v,w,I,S,f⟩
  obtain ⟨v,w,I,S,b⟩ := middle_bid_exists hc hx C ht en m a P ok ha mid
  exact ⟨v,w,I,S,scored_middle hc hx C ht en m a P mid b⟩

theorem broad_of_strongest {B : Listing 𝔇} {rows : rowData}
    (cover : ∀ P, (∃ v w I S, Scannable hc hx C ht en m P v w I S) → P ∈ B.regions)
    (best : ∀ P ∈ B.regions, Strongest hc hx C ht en m P (B.left P) (B.right P) (B.inner P) (rows P)) :
    BroadListing hc hx C ht en m a B rows := by
  have active (P) (h : (oldLow) P ∨ wanted P) :=
    cover P (needed_present hc hx C ht en m a P ok ha h)
  refine ⟨active,fun P hp => (best P hp).1.1,?_,?_⟩
  · intro P h
    obtain ⟨i,j,A,T,b,f⟩ := scanned_low hc hx C ht en m a P ok ha h
    exact replace_low hc hx C ht en m a P ok ha b f (best P (active P (.inl h)))
  intro P h
  obtain ⟨i,j,A,T,b⟩ := middle_bid_exists hc hx C ht en m a P ok ha h
  exact replace_middle hc hx C ht en m a P h b (best P (active P (.inr h)))

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.broad_of_strongest
