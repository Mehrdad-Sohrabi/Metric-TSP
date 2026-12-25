import Reservations.SiteMutePrefix
import Reservations.SiteMuteReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Deleting the unused attachments at original prices
The erased portion on an interior direction pays exactly the
difference between the old volume and the spent loss on its chain.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 1200000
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
def innerAdjust (r : HeadTripod.Rows C) :=
  if source C r ∈ L.removals ∧ ¬ Cleared C root r.1 then
    volume (𝔸 r.1) - spent hn C L hc hK (T:=T) root r else 0

def outerAdjust (r : HeadTripod.Rows C) :=
  if muted L root stop (source C r) ∧ destination C r ∉ L.removals then volume (𝔸 r.1) else 0

theorem clear_direction (r : HeadTripod.Rows C) :
    Cleared C root r.1 ↔ root ∈ destination C r ∨ root ∈ source C r := by
  obtain ⟨j,b⟩ := r
  cases b
  · exact Iff.rfl
  exact or_comm

theorem rows_live (U : Piece n) :
    live C L root U =
    ∑ r : HeadTripod.Rows C, if destination C r = U ∧ root ∉ U ∧ ¬barred L root (source C r)
      then volume (𝔸 r.1) else 0 := by
  rw [live_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,add_comm]
  by_cases hr : root ∈ U <;> simp [hr,edgeCredit,destination,source,sideOf]
  split_ifs <;> rfl

theorem inner_rows (U : Piece n) :
    live C L root U - routed hn C L hc hK (T:=T) root U =
    ∑ r : HeadTripod.Rows C, if destination C r = U then
      innerAdjust hn C L hc hK (T:=T) root r else 0 := by
  by_cases hr : root ∈ U
  · rw [live,routed,ite_eq_left hr,ite_eq_left hr,sub_self]
    symm
    refine sum_eq_zero fun r _ => ?_
    split
    · rename_i h
      simp [innerAdjust,clear_direction,h,hr]
    exact rfl
  rw [rows_live,routed,ite_eq_right hr,outbound_rows,interior,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hd : destination C r = U
  swap
  · simp [hd]
  by_cases hm : source C r ∈ L.removals
  swap
  · simp [hd,hr,hm,innerAdjust,barred]
  by_cases hs : root ∈ source C r
  · have hcl := (clear_direction C root r).mpr (.inr hs)
    simp [hd,hr,hs,hm,innerAdjust,barred,spent,hcl]
  have hcl : ¬Cleared C root r.1 := by rw [clear_direction,hd]; simp [hr,hs]
  simp [hd,hr,hs,hm,innerAdjust,barred,hcl]

theorem outer_rows (U : Piece n) :
    outbound C L U - unspent C L root stop U =
    ∑ r : HeadTripod.Rows C, if source C r = U then outerAdjust C L root stop r else 0 := by
  have h : outbound C L U = ∑ r : HeadTripod.Rows C,
      if source C r = U ∧ destination C r ∉ L.removals then volume (𝔸 r.1) else 0 := by
    rw [outbound_rows,Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool,Fintype.sum_bool,add_comm]
    rfl
  rw [unspent,h]
  split
  · rename_i hm
    rw [sub_zero]
    refine sum_congr rfl fun r _ => ?_
    by_cases he : source C r = U <;> simp [he,outerAdjust,hm]
  rename_i hm
  rw [sub_self]
  symm
  refine sum_eq_zero fun r _ => ?_
  by_cases he : source C r = U <;> simp [he,outerAdjust,hm]

theorem destination_mem (r : HeadTripod.Rows C) :
    destination C r ∈ (𝔸 r.1).parent.children := by
  obtain ⟨j,b⟩ := r
  cases b
  · exact (𝔸 j).left
  exact (𝔸 j).right

theorem source_mem (r : HeadTripod.Rows C) :
    source C r ∈ (𝔸 r.1).parent.children :=
  destination_mem C (r.1,!r.2)

theorem sites_rows (V : HeadTripod.Rows C → Piece n) (f : HeadTripod.Rows C → ℝ)
    (hv : ∀ r, V r ∈ (𝔸 r.1).parent.children) :
    (∑ U ∈ members c ∩ L.removals, arrival hc d.u U *
       (∑ r : HeadTripod.Rows C, if V r = U then f r else 0)) =
      ∑ r : HeadTripod.Rows C, (𝔸 r.1).parent.price *
        (if V r ∈ L.removals then f r else 0) := by
  conv_lhs => enter [2,U]; rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  obtain ⟨hm,hh⟩ := child_info hc _ (hv r)
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_inter,hm,true_and,hh]

def recover (r : HeadTripod.Rows C) :=
  (𝔸 r.1).parent.price * (if destination C r ∈ L.removals then
    innerAdjust hn C L hc hK (T:=T) root r else 0) +
  (𝔸 r.1).parent.price * (if source C r ∈ L.removals then
    outerAdjust C L root stop r else 0)

theorem recover_eq :
    (∑ r : HeadTripod.Rows C, recover hn C L hc hK (T:=T) root stop r) =
    ∑ U ∈ members c ∩ L.removals, arrival hc d.u U *
      ((live C L root U - routed hn C L hc hK (T:=T) root U) +
       (outbound C L U - unspent C L root stop U)) := by
  unfold recover
  rw [sum_add_distrib]
  conv_rhs =>
    enter [2,U]
    rw [inner_rows,outer_rows,mul_add]
  rw [sum_add_distrib]
  rw [sites_rows C L hc _ _ (destination_mem C), sites_rows C L hc _ _ (source_mem C)]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.recover_eq

noncomputable section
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
local notation "𝔾" => reachedLoss hn C 𝔼 hc hK (T:=T) W root
local notation "𝚈" => prefixBound hn C 𝔼 hc hK (T:=T) W root
local notation "𝚁" => muteBound hn C L hc hK (T:=T) root stop
local notation "𝙿" => mutePrefix hn C L hc hK (T:=T) root stop
local notation "𝙹" => recover hn C L hc hK (T:=T) root stop
local notation "𝕃" => attachmentTotal C L hc hK (T:=T)

theorem erased_iff (r : HeadTripod.Rows C) :
    𝚇 (Fin.castAdd q r.1,r.2) ↔
      (source C r ∈ L.removals ∧ destination C r ∈ L.removals) ∨ muted L root stop (source C r) := by
  simp only [eraseAt,paperSide,Fin.addCases_left]
  rfl

theorem prefix_spent (r : HeadTripod.Rows C) :
    𝚈 r.1 r.2 = (𝔸 r.1).parent.price * (if Cleared C root r.1 then volume (𝔸 r.1)
      else spent hn C L hc hK (T:=T) root r) := by
  unfold prefixBound
  rw [paid_price]
  split
  · rw [paid_volume,ite_eq_left (every_accept _)]
  rename_i h
  rw [massIn_side_eq C 𝔼 hc hK root r.1 r.2 h,sub_self,zero_add,spent,ite_eq_right h]
  rfl

theorem recover_row (r : HeadTripod.Rows C) :
    𝚁 r ≤ 𝚈 r.1 r.2 + 𝙹 r := by
  rw [muteBound,erased_iff,paid_price,paid_volume,ite_eq_left (every_accept _),prefix_spent]
  unfold recover innerAdjust outerAdjust
  have hn' : 0 ≤ (𝔸 r.1).parent.price := (d.positive _).le
  have h1 := mul_nonneg hn' (volume_nn hx (𝔸 r.1))
  have h2 := mul_nonneg hn' (spent_nn hn C L hc hK (T:=T) root r)
  by_cases hs : source C r ∈ L.removals
  swap
  · have hh : ¬ muted L root stop (source C r) := fun hh => hs hh.1
    simp [hs,hh]
  by_cases hd : destination C r ∈ L.removals
  · by_cases hcl : Cleared C root r.1 <;> simp [hs,hd,hcl] <;> linarith only
  by_cases hm : muted L root stop (source C r)
  · by_cases hcl : Cleared C root r.1 <;> simp [hs,hd,hcl,hm] <;> linarith only [h1,h2]
  simp [hs,hd,hm]

theorem recover_total :
    (∑ r, 𝚁 r) ≤ clearedTotal C 𝔼 hc hK (T:=T) root + 𝔾 +
      ∑ U ∈ members c ∩ L.removals, arrival hc d.u U *
        ((live C L root U - routed hn C L hc hK (T:=T) root U) +
         (outbound C L U - unspent C L root stop U)) := by
  have h := sum_le_sum (s:=univ) (fun r _ => recover_row hn C L hc hK (T:=T) root stop r)
  rw [sum_add_distrib,recover_eq] at h
  conv_rhs at h => lhs; rw [Fintype.sum_prod_type]
  rw [← prefixCost_eq]
  exact h

theorem muted_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) :
    SmallerBound hn C L hc hK hn2 hT root 𝚇
      (retainedNeed hn C L hc hK (T:=T) root stop) := by
  let f z := smallerNeedOf hn C L hc hK hn2 hT root (initKeep x root (Retention.eta z))
    (initKeep_top x root _) (initKeep_single x root _) z 𝚇
  let a (z : ℝ) := ∑ r, 𝙿 r z
  have ha : IntervalIntegrable a MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (univ : Finset (HeadTripod.Rows C)) fun r _ =>
      mute_integrable hn C L hc hK (T:=T) root stop r
    convert this using 1
    funext z
    simp [a,Finset.sum_apply]
  have he := intervalIntegrable_const (a := (0:ℝ)) (b := (1:ℝ))
    (μ := MeasureTheory.volume) (c := 𝕃)
  have h := needBound_core_tight x root f (fun z => a z - 𝕃) (ha.sub he)
    (univ.image (paperTail C (T := T))) 𝚂 (mute_nn C L hc hK root stop)
  have hh : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      f z ≤ (a z - 𝕃) + ∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U * max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
    intro z _
    refine (muted_need hn C L hc hK root stop hn2 hT _ _ _ z).trans ?_
    rw [mute_loss]
    exact add_le_add (sub_le_sub (mute_prefix_loss hn C L hc hK root stop hT z) le_rfl) le_rfl
  obtain ⟨g,hg,hdom,hint⟩ := h hh
  refine ⟨g,hg,hdom,hint.trans ?_⟩
  rw [intervalIntegral.integral_sub ha he,intervalIntegral.integral_const,smul_eq_mul,
    sub_zero,one_mul]
  have hcost : (∫ z in (0:ℝ)..1, a z) ≤ ∑ r, 𝚁 r := by
    unfold a
    rw [intervalIntegral.integral_finsetSum fun r _ => mute_integrable hn C L hc hK root stop r]
    exact sum_le_sum fun r _ => mute_integral hn C L hc hK root stop r
  have ht := hcost.trans (recover_total hn C L hc hK root stop)
  have hb := mute_clear C L hc hK (T:=T) root stop
  rw [attachment_members,retainedNeed]
  simp only [retainedOpening,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at ht ⊢
  linarith only [ht,hb]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.muted_bound

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 3800000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n

theorem retained_rows (stop : Piece (n+1) → Prop) {ε : ℝ} (he : 0 < ε) :
    ∃ tab, SmallerOpen hc hx C ht hn2 tab ∧
      ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β ≤
        retainedCharge hc hx C ht stop β + (gamma:ℝ)*ε := by
  obtain ⟨tab,need,price⟩ := smaller_rows hc hx C ht hn2
    (muted_bound 𝕟 C 𝕃 hc ht 𝕣 stop hn2 ht) he
  exact ⟨tab,need,price _⟩

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.retained_rows
