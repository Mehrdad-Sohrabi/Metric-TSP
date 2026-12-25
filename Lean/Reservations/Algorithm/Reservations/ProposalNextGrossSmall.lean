import Reservations.ProposalNextEarnings
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Gross loss at small cells with two witnessed poles -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole Column Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "ℛ" => restricted hn C L hc hK (T:=T) 𝕣 en P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution E
local notation "δ" => gross_freeDebt hn C L hc hK (T:=T) P + activeDebt hn C L hc hK (T:=T) m en a P


local notation "D" => actual hn C L hc hK (T:=T) en P
local notation "𝕦" => width hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕝" => amount hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕥" => Small.uncovered x P.P
local notation "𝕋" => Small.reserve x P.P


open Exterior.Trees

theorem gross_outstanding (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24)
    (ha : ∀ U ∈ L.removals, 0 ≤ a U) (h : 0 < δ) :
    (D).extraDebit (poleFee P) + 1.5*E < (D).loss ∧
      ∀ z, (D).loss - (D).extraDebit (poleFee P) ≤ z + 1.5*E →
        δ ≤ headCoeff * charge (P.P ∈ L.removals) E (a P.P) z := by
  by_cases hm : P.P ∈ L.removals
  · have hg : 0 < claim x m a P.P := by
      by_contra hh
      simp only [gross_freeDebt,hm,or_true,ite_true,activeDebt,hh,and_false,ite_false,add_zero] at h
      exact lt_irrefl _ h
    rw [gross_freeDebt,ite_eq_left (Or.inr hm),zero_add,activeDebt,ite_eq_left ⟨hm,hg⟩,
      extraScore] at h ⊢
    rw [actual,ite_eq_left hm]
    have hl : 0 < (ℛ).loss - (ℛ).extraDebit (poleFee P) - 1.5*E := by
      by_contra! hh
      rw [max_eq_left hh,mul_zero,mul_zero,mul_zero] at h
      exact lt_irrefl _ h
    refine ⟨by linarith only [hl],?_⟩
    intro z hz
    rw [charge,ite_eq_left hm,max_eq_right hl.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [hz])
        (F_nn (parent_excess_nn P hx))) (ha _ hm)) head_nn
  have hh : lowParent L P := ⟨hr,hm,he.trans (by norm_num [y])⟩
  rw [gross_freeDebt,ite_eq_right (not_or_intro hr hm),activeDebt,
    ite_eq_right (fun h => hm h.1),add_zero] at h ⊢
  rw [actual,ite_eq_right hm]
  have h' := gross_gap_low_forces hn C L hc hK (T:=T) P hh h
  have lo := (𝕄).gap_positive (parent_excess_nn P hx) hh.2.2 h'
  refine ⟨by rw [show (1.5:ℝ) = 3/2 by norm_num]; exact lo,?_⟩
  intro z hz
  refine (gross_gap_low hn C L hc hK (T:=T) P hh).trans ?_
  rw [charge,ite_eq_right hm,Cell.lowNeed,max_eq_right ((lt_max_iff.mp h').resolve_left
    (lt_irrefl _)).le]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hz (F_nn (parent_excess_nn P hx))) le_rfl) head_nn

theorem gross_measured_pair (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24)
    (ha : ∀ U ∈ L.removals, 0 ≤ a U) (h : 0 < δ)
    (no : (D).NoSplit (edgeGraph (C.tree P))) {v w : Fin P.children.card}
    (hne : v ≠ w) (hpair : (D).large = {v,w}) :
    𝕦 v w ≤ 1/2 ∧ 0 < 𝕥 (P.kid v) (P.kid w) (𝕦 v w) ∧
      δ ≤ headCoeff * charge (P.P ∈ L.removals) E (a P.P) (𝕥 (P.kid v) (P.kid w) (𝕦 v w)) := by
  obtain ⟨gap,lim⟩ := gross_outstanding hn C L hc hK (T:=T) en m a P hr he ha h
  have eq := actual_excess hn C L hc hK (T:=T) en P
  obtain ⟨v',w',hne',hp',hle,hde⟩ := (D).positive_remainder (child_connected C P) no
    (fun u _ => poleFee_nn P hx u) ((parent_excess_nn P hx).trans eq.ge) (eq.le.trans he)
    (by rw [eq]; exact gap)
  have hp : (v' = v ∧ w' = w) ∨ (v' = w ∧ w' = v) := by
    have hv : v' ∈ ({v,w} : Finset _) := by rw [← hpair,hp']; simp
    have hw : w' ∈ ({v,w} : Finset _) := by rw [← hpair,hp']; simp
    simp only [mem_insert,mem_singleton] at hv hw
    grind
  have re : (D).lesser v' w' = (D).lesser v w ∧
      (D).target (poleFee P) v' w' = (D).target (poleFee P) v w := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    constructor
    · exact sum_congr rfl fun _ _ => min_comm _ _
    rw [Cell.target,Cell.target,add_comm ((D).topDef _),add_comm (poleFee P _)]
  rw [re.1,eq] at hle
  rw [re.1,re.2,actual_target hn C L hc hK en P hr] at hde
  rw [actual_width hn C L hc hK en P hr]
  unfold Small.uncovered
  have heq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
    exact rfl
  rw [heq]
  exact ⟨by linarith only [hle],by linarith only [gap,hde],lim _ (by linarith only [hde])⟩

theorem gross_small_price (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24) (ha : ∀ U ∈ L.removals, 0 ≤ a U)
    (h : 0 < δ) (no : (D).NoSplit (edgeGraph (C.tree P)))
    {v w : Fin P.children.card} (hne : v ≠ w) (hpair : (D).large = {v,w})
    {I B : Piece (n+1)} (hi : Admissible.Side x P.P 𝕣 I)
    (original : ∀ A ∈ d.nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ)
    (hs : HeadTripod.Witness.shortfall (x:=x) P.P (fun A => 2*𝕝 v w A) I)
    (hB : B ∈ d.nodes) (hsub : P.P ⊆ B) (hL : pairSum x P.P (I \ B) ≤ 1.5*ex x I) :
    δ ≤ (K:ℝ)*headCoeff * expected hx μ P.P I B (P.kid v) (P.kid w) +
      unpaid hn C L hc hK (T:=T) en a P v w I B := by
  have heq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
    exact rfl
  obtain ⟨hw,hg,price⟩ := gross_measured_pair hn C L hc hK (T:=T) en m a P hr he ha h no hne hpair
  have g : Small.Cell x 𝕣 P.P I (P.kid v) (P.kid w) :=
    ⟨hr,hi,heq.le.trans he,(P.mem_children.mp (P.kid_mem v)).2,
      (P.mem_children.mp (P.kid_mem w)).2,(P.mem_children.mp (P.kid_mem v)).1.nonempty,
      (P.mem_children.mp (P.kid_mem w)).1.nonempty,HeadTripod.child_separation P v w hne⟩
  have wit := exposure hn C L hc hK (T:=T) 𝕣 P (D).live v w hne hi original hs hB hsub hL hw hg
  have k0 : 0 ≤ (K:ℝ) := by exact_mod_cast (show (0:ℚ) ≤ K by decide +kernel)
  have hg' := Small.guaranteed_bound hx μ hμ g wit
  rw [heq] at hg'
  have hm := mul_le_mul_of_nonneg_left hg' k0
  refine price.trans ?_
  rw [unpaid,numeric]
  rw [mul_comm (K:ℝ),mul_assoc headCoeff (K:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_iff_le_add'.mp (le_max_right _ _)).trans (add_le_add hm le_rfl)) head_nn

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.gross_small_price
