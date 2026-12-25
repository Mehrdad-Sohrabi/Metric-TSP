import Reservations.SiteStopUnit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Integrating the stopped head bound over the shared threshold -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C
variable (en stop : Piece n → Prop)
local notation "𝚇" => eraseAt (T:=T) C L root en stop
local notation "𝔞" => activeAfter L en
local notation "𝔰" => stopAfter L stop
local notation "𝚂" => muteUnit C L hc hK (T:=T) root 𝔞 𝔰
local notation "𝔪" => stoppedLifts L root
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))
local notation "q" => Finset.card (zeroEdges c T)
local notation "𝔾" => reachedLoss hn C 𝔼 hc hK (T:=T) W root
local notation "𝚈" => prefixBound hn C 𝔼 hc hK (T:=T) W root
local notation "𝚁" => muteBound hn C L hc hK (T:=T) root en stop
local notation "𝙿" => mutePrefix hn C L hc hK (T:=T) root en stop
local notation "𝙹" => recover hn C L hc hK (T:=T) root en stop
local notation "𝕃" => attachmentTotal C L hc hK (T:=T)

theorem geometric_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) :
    StoppedBound hn C L hc hK 𝔪 hn2 hT root 𝚇
      (retainedNeed hn C L hc hK (T:=T) root en stop -
        restorationTotal C L hc root en stop) := by
  let f z := stoppedNeedOf hn C L hc hK 𝔪 hn2 hT root (initKeep x root (Retention.eta z))
    (initKeep_top x root _) (initKeep_single x root _) z 𝚇
  let a (z : ℝ) := ∑ r, 𝙿 r z
  have ha : IntervalIntegrable a MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (univ : Finset (HeadTripod.Rows C)) fun r _ =>
      mute_integrable hn C L hc hK (T:=T) root en stop r
    convert this using 1
    funext z
    simp [a,Finset.sum_apply]
  have he := intervalIntegrable_const (a := (0:ℝ)) (b := (1:ℝ))
    (μ := MeasureTheory.volume) (c := 𝕃)
  have h := needBound_core_tight x root f (fun z => a z - 𝕃) (ha.sub he)
    (univ.image (paperTail C (T := T))) 𝚂 (mute_nn C L hc hK root 𝔞 𝔰)
  have hh : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      f z ≤ (a z - 𝕃) + ∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U * max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
    intro z _
    refine (stopped_need hn C L hc hK root en stop hn2 hT _ _ _ z).trans ?_
    rw [mute_loss]
    exact add_le_add (sub_le_sub (mute_prefix_loss hn C L hc hK root en stop hT z) le_rfl) le_rfl
  obtain ⟨g,hg,hdom,hint⟩ := h hh
  refine ⟨g,hg,hdom,hint.trans ?_⟩
  rw [intervalIntegral.integral_sub ha he,intervalIntegral.integral_const,smul_eq_mul,
    sub_zero,one_mul]
  have hcost : (∫ z in (0:ℝ)..1, a z) ≤ ∑ r, 𝚁 r := by
    unfold a
    rw [intervalIntegral.integral_finsetSum fun r _ => mute_integrable hn C L hc hK root en stop r]
    exact sum_le_sum fun r _ => mute_integral hn C L hc hK root en stop r
  have ht := hcost.trans (recover_total hn C L hc hK root en stop)
  have hb := mute_clear C L hc hK (T:=T) root 𝔞 𝔰
  rw [attachment_members,retainedNeed]
  simp only [retainedOpening,restorationTotal,restorationSaving,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at ht ⊢
  linarith only [ht,hb]


end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.geometric_bound

namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection) (C : ChildTrees d)
  (rx : RationalData x) (a : Fin L.m → ℝ)
local notation "𝕗" => farPortion L a
local notation "𝕣" => Fin.last n

theorem at_stop (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    (gamma:ℝ)*restorationSaving C L 𝕣 (activated L rx) (H.stopAt 𝕗) U =
    H.stoppedAt rx a i U := by
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  rw [saving_eq _ _ _ _ _ _ hm,H.stop_eq i hu,activated_iff L rx i hu,stoppedAt]
  split
  · exact rfl
  exact mul_zero _

theorem sum_stop (hc : IsMetric c) :
    (gamma:ℝ)*restorationTotal C L hc 𝕣 (activated L rx) (H.stopAt 𝕗) =
    atSites L (H.stoppedRefund rx a) := by
  rw [restorationTotal,L.sum_removed hc,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,mul_add,H.at_stop C rx a i (U := L.U i) (mem_insert_self _ _),
     H.at_stop C rx a i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))]
  exact rfl

end Reservations.Assembly.SiteRequests.Selection
#print axioms Reservations.Assembly.SiteRequests.Selection.sum_stop
