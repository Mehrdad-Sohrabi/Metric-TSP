import Reservations.SiteHeadAssigned
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Directions surviving the root clearing
For a removed member ignore edges to removed neighbors containing
the root. Their cleared orientations cannot participate in a split.
The selected volumes on original attachments to final children are
unaffected at every root-free removed member.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1
set_option maxHeartbeats 4200000
set_option maxRecDepth 5300
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Piece n → ℝ) (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "D" => cellOf hn C W

def barred (U : Piece n) := U ∈ L.removals ∧ root ∈ U

def blocked := atChild C (fun _ => barred L root)

def live (U : Piece n) :=
  if root ∈ U then 0 else atChild C (fun _ V => ¬barred L root V) U

theorem live_nn (U : Piece n) : 0 ≤ live C L root U := by
  unfold live atChild
  split
  · exact le_rfl
  exact sum_nonneg fun j _ => edge_nn U hx (adjOf C j) _

theorem incident_eq {U : Piece n} (h : root ∉ U) :
    live C L root U + blocked C L root U = inbound C U := by
  rw [live,ite_eq_right h]
  unfold blocked inbound atChild
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold edgeCredit
  by_cases hu : barred L root (adjOf C j).U <;>
    by_cases hv : barred L root (adjOf C j).V <;>
    simp [hu,hv] <;> ring

theorem blocked_zero {U : Piece n} (h : root ∈ U) : blocked C L root U = 0 := by
  unfold blocked atChild
  refine sum_eq_zero fun j _ => ?_
  have h0 : ¬ ((adjOf C j).U = U ∧ barred L root (adjOf C j).V) :=
    fun a => disjoint_left.mp (adjOf C j).sep (a.1.symm ▸ h) a.2.2
  have h1 : ¬ ((adjOf C j).V = U ∧ barred L root (adjOf C j).U) :=
    fun a => disjoint_left.mp (adjOf C j).sep a.2.2 (a.1.symm ▸ h)
  rw [edgeCredit,ite_eq_right h0,ite_eq_right h1,add_zero]

theorem outbound_live {U : Piece n} (h : root ∉ U) :
    outbound C L U ≤ live C L root U := by
  rw [live,ite_eq_right h]
  unfold outbound atChild
  refine sum_le_sum fun j _ => ?_
  let A := adjOf C j
  have hv (V) (hV : V ∈ (L.localPlan A.parent).final) : ¬barred L root V :=
    fun ht => (L.final_iff_not_removed ((L.localPlan A.parent).final_sub hV)).mp hV ht.1
  have h0 := volume_nn hx A
  unfold edgeCredit
  apply add_le_add
  · split
    · rename_i ha
      rw [ite_eq_left ⟨ha.1,hv _ ha.2⟩]
    split; exacts [h0,le_rfl]
  · split
    · rename_i ha
      rw [ite_eq_left ⟨ha.1,hv _ ha.2⟩]
    split; exacts [h0,le_rfl]

theorem live_sum (U : Piece n) :
    live C L root U =
    ∑ j : 𝕀, if root ∈ U then 0 else edgeCredit U (adjOf C j) (fun V => ¬barred L root V) := by
  unfold live atChild
  split <;> simp_all

theorem uncleared_edge (j : 𝕀) (U : Piece n) (h : ¬ Cleared C root j) :
    (if root ∈ U then 0 else edgeCredit U (adjOf C j) (fun V => ¬barred L root V)) =
      edgeCredit U (adjOf C j) (fun _ => True) := by
  have hu : root ∉ (adjOf C j).U := fun h' => h (.inl h')
  have hv : root ∉ (adjOf C j).V := fun h' => h (.inr h')
  by_cases h₀ : root ∈ U
  · have ne : (adjOf C j).U ≠ U := fun e => hu (e.symm ▸ h₀)
    have ne' : (adjOf C j).V ≠ U := fun e => hv (e.symm ▸ h₀)
    simp [h₀,edgeCredit,ne,ne']
  simp [h₀,edgeCredit,barred,hu,hv]

theorem live_traffic {A : (𝔽).Node} (hw : PrefersRemaining C L W)
    (ha : A.val ∈ L.removals) :
    traffic hn C 𝔼 hc hK (T := T) W root A ≤
      live C L root A.val * Child.distribution (Grid.excess x A.val) := by
  have hf := HeadPole.F_nn (excess_nonneg x hx A.val ((𝔽).ne _ A.property))
  obtain ⟨v,hv⟩ := (𝔽).ne _ A.property
  by_cases hs : A.val = {v}
  · rw [(zero_node hn C 𝔼 hc hK (T := T) W root A (.inr ⟨v,hs⟩)).1]
    exact mul_nonneg (live_nn C L root A.val) hf
  obtain ⟨B,hb,_⟩ := (𝔽).point_child hv hs
  unfold traffic
  rw [live_sum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_nonneg (by split; exacts [le_rfl,edge_nn _ hx _ _]) hf
  rename_i hcl
  rw [uncleared_edge C L root j _ hcl,edge_credit_eq,sum_mul]
  refine sum_le_sum fun b _ => ?_
  exact (enters_le hn C 𝔼 hc hK W root j b A hcl ⟨B,hb⟩).trans
    (start_bound hn C L hc hK W hw ha j b)

theorem live_incoming (P : d.Region) (hw : PrefersRemaining C L W) (ha : P.P ∈ L.removals) :
    HeadT1.incoming hn C 𝔼 hc hK (T := T) W root P P.P ≤
      live C L root P.P * Child.distribution (Grid.excess x P.P) := by
  have hf := HeadPole.F_nn (HeadPole.parent_excess_nn P hx)
  unfold HeadT1.incoming visits
  rw [live_sum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_nonneg (by split; exacts [le_rfl,edge_nn _ hx _ _]) hf
  rename_i hcl
  rw [uncleared_edge C L root j _ hcl,edge_credit_eq,sum_mul]
  refine sum_le_sum fun b _ => ?_
  exact (visit_direction hn C 𝔼 hc hK W root P P.P j b hcl).trans
    (start_bound hn C L hc hK W (A := regionNode hn P) hw ha j b)

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.live_traffic
#print axioms Reservations.Laminar.HeadSite.live_incoming

end

/-!
# Ordinary local prices with both orientations of cleared edges removed
A discarded parent receives only the volume surviving the clearing.
The normalized matrix and all prices are unchanged.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "𝕄" => site_lossCell hn C L hc hK (T := T) 𝕣 P
local notation "I" => incoming hn C 𝔼 hc hK (T := T) W 𝕣 P
local notation "J" => site_rowShare hn C L hc hK (T := T) 𝕣 P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕍" => HeadTripod.remaining L P
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W 𝕣 P
local notation "E" => Grid.excess x P.P

theorem live_mass (ha : P.P ∈ L.removals) :
    (∑ r ∈ (𝕄).live, (𝕄).mass r) ≤ live C L 𝕣 P.P := by
  change ∑ r, ∑ v ∈ 𝕍, J r (P.kid v) / F ≤ _
  rw [sum_comm]
  simp_rw [← sum_div,site_rowShare_sum]
  rw [rem_sum L P I]
  rcases (F_nn (parent_excess_nn P hx)).eq_or_lt with h|h
  · rw [← h,div_zero]
    exact live_nn C L 𝕣 _
  have hin := live_incoming hn C L hc hK (T := T) W 𝕣 P (site_prefers C L hc hK 𝕣) ha
  rw [incoming_total] at hin
  exact (div_le_iff₀ h).mpr ((sum_le_sum_of_subset_of_nonneg (L.localPlan P).final_sub
    (fun U _ _ => HeadT1.incoming_nn hn C 𝔼 hc hK W 𝕣 P U)).trans hin)

theorem live_first_bound (ha : P.P ∈ L.removals) :
    𝔻 ≤ live C L 𝕣 P.P := by
  have hm := (𝕄).total (live C L 𝕣 P.P) (live_mass hn C L hc hK P ha)
  have h0 : 0 ≤ ∑ i ∈ (𝕄).live, (𝕄).kept i := sum_nonneg (𝕄).keep_nn
  rw [site_loss_eq]
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right h0).trans hm)
    (F_nn (parent_excess_nn P hx))).trans
      (mul_le_of_le_one_left (live_nn C L 𝕣 _) (F_le _))

theorem live_ordinary (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ live C L 𝕣 P.P) (hi : ordinaryRange E m) :
    𝔻 ≤ live C L 𝕣 P.P - m/2 + F*((𝕄).extraDebit (poleFee P))/2 := by
  have h := (𝕄).ordinary_part (live_mass hn C L hc hK P ha) hm (range_ordinary hi)
  have hh := (𝕄).fee_le_extra (poleFee P) (fun u _ => poleFee_nn P hx u)
  have hf := F_nn (parent_excess_nn P hx)
  have hn' : 0 ≤ live C L 𝕣 P.P - m/2 := by linarith only [hm,live_nn C L 𝕣 P.P]
  rw [site_loss_eq]
  linarith only [mul_le_mul_of_nonneg_left h hf,mul_le_mul_of_nonneg_left hh hf,
    mul_le_of_le_one_left hn' (F_le E)]

theorem live_full (ha : P.P ∈ L.removals) :
    siteDelta hn C L hc hK (T := T) P ≤ headCoeff * live C L 𝕣 P.P - savings L P := by
  unfold siteDelta
  linarith only [mul_le_mul_of_nonneg_left (live_first_bound hn C L hc hK (T := T) P ha)
    head_nn,localExtra_sum L P,best_nonpos L P]

theorem live_half (hr : 𝕣 ∉ P.P) (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ live C L 𝕣 P.P) (hi : ordinaryRange E m) :
    siteDelta hn C L hc hK (T := T) P ≤
      headCoeff * (live C L 𝕣 P.P - m/2) + halfExtra E - savings L P := by
  have ht := best_half L P hr ha (half_range hi)
  have h := mul_le_mul_of_nonneg_left
    (live_ordinary hn C L hc hK (T := T) P ha hm hi) head_nn
  have hd := site_extra hn C L hc hK (T := T) P
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (candidateD_nn L P) (F_le E)) head_nn
  unfold siteDelta halfExtra
  linarith only [ht,h,hd,hle,localExtra_sum L P]


end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.live_half

end

/-!
# Applying the skipped-level comparison after root clearing
The lost portions can use only the live incoming volume.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 4300000
set_option maxRecDepth 5200

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Piece n → ℝ) (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W root
local notation "k" => skipped hc d.u

def liveReturn (U : Piece n) :=
  removedGap (k U) (Grid.excess x U) + (gamma:ℝ)*rho*(k U)*(live C L root U/2)

theorem liveReturn_nn {U : Piece n} (hU : U ∈ members c) :
    0 ≤ liveReturn C L hc root U := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  exact add_nonneg (removed_gap_nn hk (Grid.excess_nn hx hU))
    (mul_nonneg (mul_nonneg (mul_nonneg gamma_nn (by norm_num [rho])) hk)
      (div_nonneg (live_nn C L root U) zero_le_two))

theorem live_node (hw : PrefersRemaining C L W) {U : Piece n} (hU : U ∈ members c) :
    (gamma:ℝ)*rho*(k U * onGrid d hn Q U) ≤ (gamma:ℝ)*rho*(k U * capQ L root U) +
      if U ∈ L.removals then liveReturn C L hc root U else 0 := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  have he := Grid.excess_nn hx hU
  have hg : 0 ≤ (gamma:ℝ)*rho := mul_nonneg gamma_nn (by norm_num [rho])
  unfold onGrid
  split
  · rename_i hu
    let A : (𝔽).Node := ⟨U,hu⟩
    have hcap := traffic_cap hn C 𝔼 hc hK (T := T) W root A (empty_prefers C W)
    change Q A ≤ capQ 𝔼 root U at hcap
    simp only [capQ,empty_removals,notMem_empty,or_false] at hcap
    by_cases hm : U ∈ L.removals
    · have hcut : Q A ≤ (2+Grid.excess x U)*Child.distribution (Grid.excess x U) := by
        refine hcap.trans ?_
        split
        · exact mul_nonneg (add_nonneg zero_le_two he) (F_nn he)
        exact le_rfl
      have hI := (live_traffic hn C L hc hK (T := T) W root (A := A) hw hm).trans
        (mul_le_of_le_one_right (live_nn C L root U) (F_le _))
      rw [capQ,ite_eq_left (.inr hm),mul_zero,mul_zero,zero_add,ite_eq_left hm]
      exact removed_skip hk he hcut hI
    simp only [hm,↓reduceIte,add_zero,capQ,or_false]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hk) hg
  rw [mul_zero,mul_zero]
  exact add_nonneg (mul_nonneg hg (mul_nonneg hk (capQ_nn L root (member_info hU).1)))
    (by split; exacts [liveReturn_nn C L hc root hU,le_rfl])

theorem live_skipped_sum (hw : PrefersRemaining C L W) :
    (gamma:ℝ)*rho*(∑ A : (𝔽).Node, k A.val * Q A) ≤
    (∑ U ∈ members c, (gamma:ℝ)*rho*(k U * capQ L root U)) +
    (∑ U ∈ members c ∩ L.removals, liveReturn C L hc root U) := by
  have hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Q B = 0 := by
    intro B h
    exact (zero_node hn C 𝔼 hc hK W root B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ root) id h)).1
  rw [sum_grid hn hc _ _ hz,mul_sum,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun U hU => live_node hn C L hc hK W root hw hU


end Reservations.Laminar.HeadSite

namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1 Cover Twins
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W root
local notation "Y" => localMass hn C 𝔼 hc hK (T := T) W root
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W root
local notation "𝔾" => reachedLoss hn C 𝔼 hc hK (T := T) W root

theorem live_reached_payment :
    (gamma:ℝ)*𝔾 ≤
      headCoeff * (L.exterior + ∑ P : d.Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, (gamma:ℝ)*rho*(skipped hc d.u U * capQ L root U)) +
      (∑ U ∈ members c ∩ L.removals, liveReturn C L hc root U) +
      contCoeff * L.sumFinal (fun P U => P.outer U *
        Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))) := by
  have hw := site_prefers C L hc hK (T := T) root
  have h₁ := mul_le_mul_of_nonneg_left (site_flow_paid hn C L hc hK (T := T) W root hw) cont_nn
  have h₂ := live_skipped_sum hn C L hc hK (T := T) W root hw
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc hK (T := T) root) head_nn
  rw [reachedLoss_nodes]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.live_reached_payment

end
