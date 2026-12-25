import Reservations.WallGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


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
variable (K : Piece (n+1) → Prop)
local notation "𝕂" => aboveKeep K P.P
local notation "𝔸" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P
local notation "𝕆" => HeadTripod.observed (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P
local notation "𝕋" => flexTotal 𝕟 C 𝕗 𝕣 𝕂 P.P P
local notation "𝕧" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 𝕂 P
local notation "𝔹₀" => flexAmount 𝕟 C 𝕃 hc ht (T:=K₀) en P

variable {p q : Fin P.children.card} {r : HeadTripod.Rows C}
local notation "𝕦" => omitted hc hx C ht en P K
local notation "𝕊" => missingRows hc hx C ht en P K
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Listed" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "Residual" => gross_residual hc hx C ht en (𝕀) (𝕓) Listed
local notation "Bill" => jointOpenBill hc hx C ht en m a P
local notation "Enabled" => enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "Picked" => pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)

variable (other : RetRule (n+1)) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled other Picked
local notation "Keep" => procKeep x 𝕣 Rule z
local notation "Walls" => procWalls x 𝕣 Rule z

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (due : 0 < jointOpenBill hc hx C ht en m a P)
    (liveDebt : 0 < regionBalance hc hx C ht en m a P)
include ok ha due liveDebt
local notation "β" => incomingOuter (𝔇) P.P
local notation "τ" => transit hc hx C ht en P Keep univ

/-- All missing directions together are bounded by the single incoming
outer mass of this cell. -/
theorem transit_cap (he : E ≤ (Column.y:ℝ)) : τ ≤ β := by
  have hr := (gate hc hx C ht en m a P ok ha due liveDebt he).1
  obtain ⟨R,hR⟩ := parent_region P hc hr
  have t := transit_le hc hx C ht en P Keep hR univ
  rw [univ_inter] at t
  rw [incomingOuter_eq hR]
  exact t

omit ok ha due liveDebt in
theorem transit_nonneg (A : Piece (n+1)) :
    0 ≤ transit hc hx C ht en P K A :=
  sum_nonneg fun _ h => (mem_filter.mp h).2.1.le

omit ok ha due liveDebt in
theorem transit_mono (A : Piece (n+1)) :
    transit hc hx C ht en P K A ≤ transit hc hx C ht en P K univ := by
  unfold transit
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨live,pos,_,miss⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨live,pos,subset_univ _,miss⟩
  exact fun _ h _ => (mem_filter.mp h).2.1.le

theorem discarded (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) :
    P.P ∉ (𝕃).removals ∧ 0 < τ ∧ τ ≤ β := by
  have t := discarded_short hc hx C ht en m a P other z ok ha due liveDebt he hd
  obtain ⟨nr,p,q,A,_,lt,le,_⟩ := short_row hc hx C ht en P Keep t
  have h := (sub_pos.mpr lt).trans_le le
  exact ⟨nr,((h.trans_le (omitted_le_transit hc hx C ht en P Keep p q A)).trans_le
    (transit_mono hc hx C ht en P Keep A)),transit_cap hc hx C ht en m a P other z ok ha due liveDebt he⟩

/-- If the parent contributes no transit mass, the low joint bill
forces actual retention, including at remaining cells. -/
theorem local_kept (he : E ≤ (Column.y:ℝ)) (zero : β = 0) : Keep P.P := by
  by_contra hd
  obtain ⟨_,pos,le⟩ := discarded hc hx C ht en m a P other z ok ha due liveDebt he hd
  exact pos.not_ge (le.trans_eq zero)

/-- The paid matrix's maximum split excess cannot exceed the mass
of absent directions. Rule (i) is tested before any first drops. -/
theorem spill_cap (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) :
    (D).spill G ≤ τ := by
  obtain ⟨hr,yes⟩ := gate hc hx C ht en m a P ok ha due liveDebt he
  have bad := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P Enabled other Picked z hr hd
  have no := HeadTripod.observed_noSplit (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Keep P hr
    (fun h => bad (.inl ⟨⟨P,rfl,yes⟩,h⟩))
  unfold HeadTripod.Cell.spill
  refine (fold_max_le _).mpr ⟨transit_nonneg hc hx C ht en P Keep univ,?_⟩
  intro e h
  have split := no e.1 e.2 (mem_filter.mp h).2
  rw [HeadTripod.observed_flex,HeadTripod.observed_excess] at split
  have cap := amount_le hc hx C ht en P Keep e.1 e.2 univ
  rw [total_left,total_right] at cap
  have t := omitted_le_transit hc hx C ht en P Keep e.1 e.2 univ
  rw [actual_excess,Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))]
  linarith only [split,cap,t]

/-- The low part of the physical bill is bounded by the normalized
loss after the common pole fees and local parent rate. -/
theorem bill_low (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) :
    Bill ≤ headCoeff * (D).lowNeed (HeadTripod.poleFee P) := by
  have hr := (gate hc hx C ht en m a P ok ha due liveDebt he).1
  have hm := (discarded hc hx C ht en m a P other z ok ha due liveDebt he hd).1
  have off := (open_data hc hx C ht en m a P due).1
  have before := gross_residual_le hc hx C ht en (𝕀) (𝕓) Listed P
  rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hm h.1),add_zero,
    gross_freeDebt,ite_eq_right (not_or_intro hr hm)] at before
  have bound := before.trans (gross_gap_low 𝕟 C 𝕃 hc ht (T:=K₀) P ⟨hr,hm,he⟩)
  have pos := (lt_max_iff.mp due).resolve_left (lt_irrefl _)
  rw [jointOpenBill,max_eq_right pos.le,gross_openBill,ite_eq_right off,
    actual,ite_eq_right hm]
  exact (sub_le_self _ (mul_nonneg (by norm_num [Column.mu,Column.rho])
    (childReturn_nn 𝕃 P.P))).trans bound

local notation "Fees" => HeadTripod.poleFee P
local notation "Allowance" => headCoeff * (F * (τ / 2))

/-- If the fee exceeds half the missing mass at its own rate, the
excess loss is still positive after this deduction. -/
theorem after_deduction (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P)
    (big : Allowance < Bill) :
    parentRate E < F * ((D).loss - (D).extraDebit Fees - τ / 2) := by
  by_contra! h
  apply big.not_ge
  apply (bill_low hc hx C ht en m a P other z ok ha due liveDebt he hd).trans
  apply mul_le_mul_of_nonneg_left _ head_nn
  rw [HeadTripod.Cell.lowNeed,actual_excess]
  refine max_le (mul_nonneg (F_nn (parent_excess_nn P hx))
    (div_nonneg (transit_nonneg hc hx C ht en P Keep univ) zero_le_two)) ?_
  rw [mul_sub] at h
  linarith only [h]

/-- The three-pole estimate uses *half* the maximum split excess.
Consequently a higher bill can only occur with two poles. -/
theorem two_poles (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P)
    (big : Allowance < Bill) : (D).large.card = 2 := by
  have h := after_deduction hc hx C ht en m a P other z ok ha due liveDebt he hd big
  have hr := (gate hc hx C ht en m a P ok ha due liveDebt he).1
  have cnt := (gross_force_small hc hx C ht en (𝕀) (𝕓) P
    (fun U hu => (mixed_ok C 𝕃 en m a ok ha U hu).1)
    (open_data hc hx C ht en m a P due).2 hr he).1
  rcases cnt with two|three
  · exact two
  have upper := (D).three_spill (HeadTripod.child_connected C P) three.ge
  rw [actual_excess] at upper
  have spill := spill_cap hc hx C ht en m a P other z ok ha due liveDebt he hd
  have fee := (D).fee_le_extra Fees (fun v _ => HeadTripod.poleFee_nn P hx v)
  have le : (D).loss - (D).extraDebit Fees - τ / 2 ≤ 1.5 * E := by
    linarith only [upper,spill,fee]
  have nn := parent_excess_nn P hx
  exact (h.not_ge ((mul_le_mul_of_nonneg_left le (F_nn nn)).trans
    (rate_low_enough nn he))).elim

/-- Above the allowance, the lesser pole shares exceed the local
parent rate even after deducting half the omitted flow. -/
theorem pole_gap (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P)
    (big : Allowance < Bill) {v w : Fin P.children.card}
    (vw : v ≠ w) (large : (D).large = {v,w}) :
    parentRate E < F * ((D).lesser v w - τ / 2) := by
  have hv := (D).large_sub (show v ∈ (D).large by simp [large])
  have hw := (D).large_sub (show w ∈ (D).large by simp [large])
  have hj (u) (_ : u ∈ (D).rem) := HeadTripod.poleFee_nn P hx u
  have nn (u) : 0 ≤ min (1/2) ((D).topDef u + Fees u) :=
    le_min (by norm_num) (add_nonneg (le_max_left _ _) (HeadTripod.poleFee_nn P hx u))
  apply (after_deduction hc hx C ht en m a P other z ok ha due liveDebt he hd big).trans_le
  apply mul_le_mul_of_nonneg_left _ (F_nn (parent_excess_nn P hx))
  rw [(D).two_extra vw (by rw [large]; ext; simp) Fees hj]
  linarith only [(D).away_poles vw hv hw,nn v,nn w]

local notation "Live" => flexTotal 𝕟 C 𝕗 𝕣 (aboveKeep Keep P.P) P.P P
local notation "Flow" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (aboveKeep Keep P.P) P

/-- Both split inequalities are needed. The first supplies a lower
bound on the live mass, the second forces the excess below 0.093. -/
theorem pair_interval (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P)
    (big : Allowance < Bill) {v w q : Fin P.children.card}
    (vw : v ≠ w) (large : (D).large = {v,w}) (adj : (G).Adj v q)
    (path : ((G).deleteEdges {s(v,q)}).Reachable q w) :
    E < 0.093 ∧ 3 * E < Live v q := by
  have hv := (D).large_sub (show v ∈ (D).large by simp [large])
  have hw := (D).large_sub (show w ∈ (D).large by simp [large])
  have lower := (D).lesser_le vw hv hw (a:=v) (b:=q) (.refl _) path
  have paid := pole_gap hc hx C ht en m a P other z ok ha due liveDebt he hd big vw large
  have nn := parent_excess_nn P hx
  constructor
  · by_contra! hl
    have upper := (D).edge_bound G v q adj
    rw [actual_excess] at upper
    have spill := spill_cap hc hx C ht en m a P other z ok ha due liveDebt he hd
    have cap : (D).lesser v w - τ / 2 ≤ (1 + E)/2 := by
      linarith only [lower,upper,spill]
    rw [parent_low hl he] at paid
    exact paid.not_ge ((mul_le_mul_of_nonneg_left cap (F_nn nn)).trans
      (mul_le_of_le_one_left (by linarith only [nn] : 0 ≤ (1 + E)/2) (F_le E)))
  have lt : 1.5 * E < (D).lesser v w - τ / 2 := by
    by_contra! le
    exact paid.not_ge ((mul_le_mul_of_nonneg_left le (F_nn nn)).trans (rate_low_enough nn he))
  have cap := amount_le hc hx C ht en P Keep v q univ
  rw [total_left,total_right] at cap
  have loss := omitted_le_transit hc hx C ht en P Keep v q univ
  linarith only [lower,lt,cap,loss]

/-- A positive unlisted low bill at the *scheduled* regions either
fits the single transit allowance or yields a genuine admissible
witness for the live directions. The witness is in original cities. -/
theorem paid_or_witness (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) :
    Bill ≤ Allowance ∨
      (P.P ∉ (𝕃).removals ∧ E < 0.093 ∧
        ∃ v w q I, v ≠ w ∧ (D).large = {v,w} ∧ (G).Adj v q ∧
          ((G).deleteEdges {s(v,q)}).Reachable q w ∧ 3 * E < Live v q ∧
          HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
          HeadTripod.Witness.shortfall (x:=x) P.P (Flow v q) I ∧
          HeadTripod.Witness.deficient (x:=x) P.P (Flow v q) I) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have big := lt_of_not_ge h
  obtain ⟨hr,yes⟩ := gate hc hx C ht en m a P ok ha due liveDebt he
  obtain ⟨v,w,vw,large⟩ := card_eq_two.mp (two_poles hc hx C ht en m a P other z ok ha due liveDebt he hd big)
  obtain ⟨q,adj,path⟩ := HeadTripod.first_edge ((HeadTripod.child_connected C P) v w) vw
  obtain ⟨small,live⟩ := pair_interval hc hx C ht en m a P other z ok ha due liveDebt he hd big vw large adj path
  have failed := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P Enabled other Picked z hr hd
  have ex : ∃ I, HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
      HeadTripod.Witness.shortfall (x:=x) P.P (Flow v q) I := by
    by_contra none
    have mass : cutSum x P.P - 2 ≤ Live v q := by
      have nn := parent_excess_nn P hx
      have low : E ≤ Live v q := by linarith only [nn,live]
      rwa [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))] at low
    obtain ⟨edge,ne⟩ := edgeGraph_adj.mp adj
    exact failed (.inr (.inr ⟨⟨P,rfl,v,q,edge,ne⟩,⟨yes,none,.inl (.inr small),w,vw,large,path⟩,allCuts_pass hc hx C ht P Keep none mass⟩))
  obtain ⟨I,adm,short⟩ := ex
  have nr := (discarded hc hx C ht en m a P other z ok ha due liveDebt he hd).1
  refine ⟨nr,small,v,w,q,I,vw,large,adj,path,live,adm,short,
    HeadTripod.Witness.deficient_of_shortfall hx hr adm.1 short⟩

theorem half_outer (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P)
    (region : 0.093 ≤ E ∨ (D).large.card ≠ 2) :
    Bill ≤ headCoeff * (F * (β / 2)) := by
  have le : Bill ≤ Allowance := by
    rcases paid_or_witness hc hx C ht en m a P other z ok ha due liveDebt he hd with h|h
    · exact h
    obtain ⟨_,lt,v,w,q,I,vw,large,_⟩ := h
    exact (region.elim (not_le.mpr lt) (fun h => h (card_eq_two.mpr ⟨v,w,vw,large⟩))).elim
  apply le.trans
  apply mul_le_mul_of_nonneg_left _ head_nn
  apply mul_le_mul_of_nonneg_left _ (F_nn (parent_excess_nn P hx))
  exact div_le_div_of_nonneg_right (transit_cap hc hx C ht en m a P other z ok ha due liveDebt he) zero_le_two

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.removed_special
#print axioms Reservations.Review.Initial.Access.LowWalls.paid_or_witness
#print axioms Reservations.Review.Initial.Access.LowWalls.half_outer
