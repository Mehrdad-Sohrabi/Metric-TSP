import Reservations.ProposalTodaySelection
import Reservations.ProposalTodaySimple
import Reservations.SiteNeedyValid
import Reservations.SiteExtraAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The high and medium site activations use no omitted mass -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access
open Exterior.Proposals.Small.Survivor (Simple)
set_option maxHeartbeats 5500000
set_option maxRecDepth 13000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
local notation "A" => supplement L rx

theorem capped_request (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (l w : Fin L.m → ℝ) (ht : HighDirections L t)
    {i : Fin L.m} (hu : upperPair L rx i) (hz : highCount L i = 0) :
    (fundedRequests L p q t l w).extraAt ((A).pair rx) (A).inc (smallerEnd L i) ≤ 0.5 := by
  let Z := fundedRequests L p q t l w
  let U := smallerEnd L i
  have ht₀ : t i = 0 := by
    rcases (ht i).1 hu.1 with h|⟨v,hv,_⟩
    · exact h.1
    have hz₀ : (L.localPlan (L.site i)).highAssigned (L.step i) (largerEnd L i) = ∅ := card_eq_zero.mp hz
    rw [hz₀] at hv
    exact (notMem_empty v hv).elim
  have hi : Z.incoming i U ≤ 0 := by
    have h := (Z.incoming_bounds i U).2
    have eq : Z.pool i U = t i := (high_small_pool p q t l w hu.1).1
    rw [eq,ht₀,max_self] at h
    exact h
  have hlo : ¬lowOpen L i :=
    fun h => (hu.1.1.trans_lt h.1).not_ge (by norm_num [k0,fH])
  have hn : (A).inc i U ≤ 0 := le_of_not_gt fun h =>
    hlo (supplement_active (L:=L) (rx:=rx) (i:=i) (U:=U) (.inl h)).1
  have hm : (A).mate i U ≤ 0 := le_of_not_gt fun h =>
    hlo (supplement_active (L:=L) (rx:=rx) (i:=i) (U:=U) (.inr h)).1
  have hr : 0.5 < exactRate L rx i := by
    by_contra! h
    have h' : highLower L rx i = true := decide_eq_true h
    exact Bool.false_ne_true (hu.2.1.symm.trans h')
  have hp : (A).pair rx i U ≤ 0.5 := by
    have h := (mate_parameters L rx hu).2.2.2
    push_cast at h
    have h' := (Rat.cast_lt (K:=ℝ)).mpr hr
    norm_num at h'
    rw [ExtraAttachments.pair]
    unfold U at hm ⊢
    linarith only [hm,h,h']
  change Z.extraAt ((A).pair rx) (A).inc U ≤ 0.5
  rw [Z.extraAt_eq _ _ i (smallerEnd_spec L i).1,extraIncoming]
  split
  · norm_num
  split <;> linarith only [hi,hn,hp]

theorem nonlow_simple (ht : HighDirections L t) {i : Fin L.m} (hz : (k0:ℝ) ≤ (L.trial i).z)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Simple (Grid.excess x U) (rateMap (L:=L) (bonusRate L rx) U) ((𝒵).extraAt ((A).pair rx) (A).inc U) := by
  rw [rateMap_eq _ i hu,HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)]
  have ends : U = smallerEnd L i ∨ U = largerEnd L i := by
    have h : U = (L.step i).U ∨ U = (L.step i).V :=
      (mem_insert.mp hu).imp_right mem_singleton.mp
    rw [smallerEnd,largerEnd]
    split
    · exact h
    exact h.symm
  rcases ends with rfl|rfl
  · refine ⟨exactSmall L rx i, (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm,?_⟩
    rw [bonusRate]
    split
    · rw [ite_eq_left rfl]
      split
      next h => exact .inr (.inr ⟨rfl,capped_request L rx p q l w ht h.1 h.2⟩)
      exact .inr (.inl rfl)
    rw [ite_eq_right hz.not_gt]
    exact .inl rfl
  refine ⟨exactLarge L rx i, (largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm,?_⟩
  have hn : largerEnd L i ≠ smallerEnd L i := by
    unfold largerEnd smallerEnd
    have hne : (L.step i).U ≠ (L.step i).V := (L.avail i).adj.ne
    split
    · exact hne.symm
    exact hne
  simp only [bonusRate,hn,hz.not_gt,ite_false,ite_self,true_or]

end Reservations.Assembly
#print axioms Reservations.Assembly.nonlow_simple
