import Reservations.CloudRestoreFit
import Reservations.CloudRestoreSiteBase
import Reservations.SiteAccessMute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap Purchase Purchase.Offer RecursiveTSP Finset Classical Grid Bands HeadT1 ChainWalls
set_option maxHeartbeats 5000000
set_option maxRecDepth 9700
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
  (root : Fin n) (en stop : Piece n → Prop) (rule : RetRule n)
  (fee : (Piece n → Prop) → Finset (Piece n) → ℝ)
local notation "E" => everyEdge d hx
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "prior" => prefixCost hn C (E) hc ht (T:=T) (W) root
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "restored" => recover hn C L hc ht (T:=T) root en (fun _ => False)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "entryCost" => prefixBound hn C (E) hc ht (T:=T) (W) root

local notation "σ" => sigmaPos C (E) hc ht root (portionAt (T:=T) C (E) hc ht)
local notation "disc" => discounts C L root
local notation "due" => Reservations.Laminar.HeadSite.Access.retainedNeed hn C L hc ht (T:=T) root en stop

theorem discount_average (hn2 : 2 ≤ n) (nn : ∀ K S, 0 ≤ fee K S)
    {gain : ℝ → ℝ} (hi : IntervalIntegrable gain MeasureTheory.volume 0 1)
    (run : ∀ z, running hn C L hc ht hT root rule fee z =
      prior + (∑ r, restored r) - att - gain z) :
    (∫ z in (0:ℝ)..1, limitedAmount hn C L hc ht hn2 hT root rule fee (disc) z) ≤
      due + (∑ U ∈ members c ∩ L.removals, arrival hc d.u U * paidDelta C L root en stop U) - (∫ z in (0:ℝ)..1, gain z) := by
  have fixed := intervalIntegrable_const (a := (0:ℝ)) (b := (1:ℝ))
    (μ := MeasureTheory.volume) (c := prior + (∑ r, restored r) - att)
  obtain ⟨g,hg,h,b⟩ := discount_integral x root
    (limitedAmount hn C L hc ht hn2 hT root rule fee (disc))
    (fun z => prior + (∑ r, restored r) - att - gain z) (fixed.sub hi)
    (univ.image (paperTail C (T:=T))) (σ) (sigmaPos_nonneg C (E) hc ht root _)
    (disc) (discounts_nn C L root) (fun z _ => by
      rw [← run]
      exact limited_tail_bound hn C L hc ht hn2 hT root rule fee (disc) z)
  have cap := (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (limited_integrable hn C L hc ht hn2 hT root rule fee (disc) nn) hg h).trans b
  rw [intervalIntegral.integral_sub fixed hi,intervalIntegral.integral_const,
    sub_zero,one_smul,prefixCost_eq,attachment_members,recover_eq] at cap
  simp only [unspent,muted,and_false,false_and,ite_false,sub_self,add_zero,
    mul_sub,sum_sub_distrib,mul_add,sum_add_distrib] at cap
  unfold Reservations.Laminar.HeadSite.Access.retainedNeed retainedOpening paidDelta
  simp only [mul_sub,sum_sub_distrib,mul_add,sum_add_distrib]
  linarith only [cap,discount_clear C L hc ht (T:=T) root]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.discount_average
