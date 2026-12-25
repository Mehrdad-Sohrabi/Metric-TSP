import Reservations.SiteMute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Directional majorant for the reduced flow
On erased directions the majorant is the entire original mass.
On every other paid direction it is the original chain prefix.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadT1
open scoped Classical
set_option maxHeartbeats 4700000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

theorem original_prefix (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (hT : IsKruskal (-c) T) (root : Fin n) (z : ℝ) (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
       (((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
          Twins.volume ((paperPool hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root).a (Fin.castAdd _ j,b))) ≤
    prefixMajorant hn C L hc hK (T := T) W root j b z := by
  refine (paper_loss_le hn C L hc hK hT root j b
    (starWNode hn (keep := initKeep x root (Retention.eta z))
      (htop := initKeep_top x root _) (hsingle := initKeep_single x root _)
      (adjOf C j) (W j b) b)
    (starWNode_cand hn (adjOf C j) (W j b) b) _).trans ?_
  change ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      (((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
          (starW hn (keep := initKeep x root (Retention.eta z)) (adjOf C j) (W j b) b).val) ≤ _
  unfold prefixMajorant
  have hs := ((C.fullPrescription T).links L hc hK).pos (Fin.castAdd (zeroEdges c T).card j)
  by_cases hcl : Cleared C root j
  · rw [ite_eq_left hcl]
    have h0 : massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
        (starW hn (keep := initKeep x root (Retention.eta z)) (adjOf C j) (W j b) b).val = 0 := by
      unfold massIn clearedPor clearAt
      simp [show root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V from hcl]
    rw [h0,sub_zero]
  · rw [ite_eq_right hcl]
    refine mul_le_mul_of_nonneg_left ?_ hs
    have htel := Family.chain_telescope (keep := initKeep x root (Retention.eta z)) (w := W j b)
      (initKeep_single x root _) (sideNode hn (adjOf C j) b)
      (fun E => massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b E)
    have hstar : (starW hn (keep := initKeep x root (Retention.eta z)) (adjOf C j) (W j b) b) =
        (ofBands d hn).chain (initKeep x root (Retention.eta z)) (W j b) (sideNode hn (adjOf C j) b) :=
      rfl
    rw [hstar]
    have hcard : (sideNode hn (adjOf C j) b).val.card = (sideOf (adjOf C j) b).card := rfl
    rw [hcard] at htel
    have hside : (sideNode hn (adjOf C j) b).val = sideOf (adjOf C j) b := rfl
    rw [hside] at htel
    have hroot : root ∉ sideOf (adjOf C j) b := by
      intro h
      apply hcl
      cases b
      · exact .inl h
      · exact .inr h
    have hstep : ∀ k ∈ range (sideOf (adjOf C j) b).card,
        (if (∀ i ≤ k, ¬ initKeep x root (Retention.eta z) ((ofBands d hn).freeSeq (W j b)
          (sideNode hn (adjOf C j) b) i).val) then
          massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
            ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) k).val -
          massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
            ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) (k+1)).val else 0) ≤
        stepLoss hn C L hc hK (T := T) W root j b k *
          (if z < cutoffOf hn C W root j b k then 1 else 0) := by
      intro k _
      by_cases hev : ∀ i ≤ k, ¬ initKeep x root (Retention.eta z) ((ofBands d hn).freeSeq (W j b)
          (sideNode hn (adjOf C j) b) i).val
      · rw [ite_eq_left hev]
        have hlt : z < cutoffOf hn C W root j b k := by
          apply lt_chainMin
          intro i hi
          have hsub : ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) i).val ⊆
              sideOf (adjOf C j) b :=
            Family.freeSeq_le (w := W j b) (sideNode hn (adjOf C j) b) i
          exact not_initKeep_lt (hev i hi) (fun h => hroot (hsub h))
        rw [ite_eq_left hlt,mul_one]
        rfl
      · rw [ite_eq_right hev]
        exact mul_nonneg (stepLoss_nonneg hn C L hc hK (T := T) W root j b k)
          (by split_ifs <;> norm_num)
    have := sum_le_sum hstep
    linarith

end Reservations.Laminar.HeadSite
namespace Reservations.Laminar.HeadSite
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
variable (stop : Piece n → Prop)
local notation "𝚇" => eraseAt (T:=T) C L root stop
local notation "𝚂" => muteUnit C L hc hK (T:=T) root stop
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))
local notation "q" => Finset.card (zeroEdges c T)
def mutePrefix (r : HeadTripod.Rows C) (z : ℝ) :=
  if 𝚇 (Fin.castAdd q r.1,r.2) then ((C.fullPrescription T).links 𝔼 hc hK).s (Fin.castAdd _ r.1) * ((C.fullPrescription T).links 𝔼 hc hK).ledger.m (Fin.castAdd _ r.1)
  else prefixMajorant hn C 𝔼 hc hK (T:=T) W root r.1 r.2 z

def muteBound (r : HeadTripod.Rows C) :=
  if 𝚇 (Fin.castAdd q r.1,r.2) then ((C.fullPrescription T).links 𝔼 hc hK).s (Fin.castAdd _ r.1) * ((C.fullPrescription T).links 𝔼 hc hK).ledger.m (Fin.castAdd _ r.1)
  else prefixBound hn C 𝔼 hc hK (T:=T) W root r.1 r.2

theorem mute_loss {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    (hT : IsKruskal (-c) T) :
    ((sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase 𝚇).loss
        (((C.fullPrescription T).links L hc hK)).ledger.m =
      ((paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C 𝔼 hc hK hT root).erase 𝚇).loss
        ((C.fullPrescription T).links 𝔼 hc hK).ledger.m - attachmentTotal C L hc hK (T := T) := by
  have ha : (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).a =
      (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C 𝔼 hc hK hT root).a := by
    change poolFlow root _ (rootFree _ root (sitePortion (T := T) C)) =
      poolFlow root _ (rootFree _ root (portionAt (T := T) C 𝔼 hc hK))
    rw [site_heads hn C hc hK hT root,site_portions C hc hK]
  unfold PrimaryFlow.loss attachmentTotal
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun dd _ => ?_
  simp only [PrimaryFlow.erase,ha,price_eq C L hc hK]
  ring

theorem mute_prefix_loss (hT : IsKruskal (-c) T) (z : ℝ) :
    ((paperPool hn (keep := initKeep x root (Retention.eta z))
      (htop := initKeep_top x root _) (hsingle := initKeep_single x root _)
      C 𝔼 hc hK hT root).erase 𝚇).loss ((C.fullPrescription T).links 𝔼 hc hK).ledger.m ≤
      ∑ r : HeadTripod.Rows C, mutePrefix hn C L hc hK (T:=T) root stop r z := by
  unfold PrimaryFlow.loss
  rw [Fintype.sum_prod_type,Fin.sum_univ_add,Fintype.sum_prod_type]
  have hfree : ∀ k : Fin (zeroEdges c T).card, (∑ b : Bool,
      ((C.fullPrescription T).links 𝔼 hc hK).s (Fin.natAdd (Fintype.card C.Edge) k) *
        (((C.fullPrescription T).links 𝔼 hc hK).ledger.m (Fin.natAdd (Fintype.card C.Edge) k) -
          Twins.volume (((paperPool hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _)
            C 𝔼 hc hK hT root).erase 𝚇).a (Fin.natAdd (Fintype.card C.Edge) k,b)))) = 0 := by
    intro k
    rw [full_s_free C 𝔼 hc hK (T := T) k]
    simp
  rw [sum_congr rfl fun k _ => hfree k,sum_const_zero,add_zero]
  refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
  by_cases hh : 𝚇 (Fin.castAdd q j,b)
  · simp [PrimaryFlow.erase,mutePrefix,hh,Twins.volume]
    exact le_rfl
  simp only [PrimaryFlow.erase,mutePrefix,hh,ite_false]
  exact original_prefix hn C 𝔼 hc hK W hT root z j b

theorem mute_integrable (r : HeadTripod.Rows C) :
    IntervalIntegrable (mutePrefix hn C L hc hK (T:=T) root stop r) MeasureTheory.volume 0 1 := by
  by_cases h : 𝚇 (Fin.castAdd q r.1,r.2)
  · unfold mutePrefix; simp only [h,ite_true]
    exact intervalIntegrable_const
  unfold mutePrefix; simp only [h,ite_false]
  exact prefixMajorant_integrable hn C 𝔼 hc hK W root r.1 r.2

theorem mute_integral (r : HeadTripod.Rows C) :
    (∫ z in (0:ℝ)..1, mutePrefix hn C L hc hK (T:=T) root stop r z) ≤
      muteBound hn C L hc hK (T:=T) root stop r := by
  by_cases h : 𝚇 (Fin.castAdd q r.1,r.2)
  · simp [mutePrefix,muteBound,h]
  simp only [mutePrefix,muteBound,h,ite_false]
  exact prefixMajorant_integral_le hn C 𝔼 hc hK W root r.1 r.2

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.mute_prefix_loss
#print axioms Reservations.Laminar.HeadSite.mute_integral
