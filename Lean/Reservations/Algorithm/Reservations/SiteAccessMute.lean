import Reservations.SiteAccessLedger
import Reservations.SiteMutePrefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Physical deletion with an activated mate direction
The only additional orientations left in the diagram are outgoing
from a designated source. The restoration at the source is charged
and each recipient uses its actual additional volume.
-/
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
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))
local notation "σ" => sigmaPos C 𝔼 hc hK root (portionAt (T := T) C 𝔼 hc hK)

def eraseAt (dd : Dir 𝔹) : Prop :=
  let u := paperSide (T:=T) C dd.1 (!dd.2)
  let v := paperSide (T:=T) C dd.1 dd.2
  (withoutPair L root en u ∧ v ∈ L.removals) ∨ muted L root en stop u

def muteLift (U : Finset (Cities n)) : Prop :=
  ∃ V, Family.lift V = U ∧ muted L root en stop V

def muteUnit (U : Finset (Cities n)) :=
  if muteLift L root en stop U then 0 else σ U

theorem mute_lift_eq (V : Piece n) :
    muteLift L root en stop (Family.lift V) ↔ muted L root en stop V := by
  constructor
  · rintro ⟨U,h,hu⟩
    exact (lift_inj h) ▸ hu
  exact fun h => ⟨V,rfl,h⟩

theorem mute_nn (U : Finset (Cities n)) : 0 ≤ muteUnit C L hc hK (T:=T) root en stop U := by
  unfold muteUnit
  split
  · exact le_rfl
  exact sigmaPos_nonneg C 𝔼 hc hK root _ _

theorem mute_le (U : Finset (Cities n)) : muteUnit C L hc hK (T:=T) root en stop U ≤ σ U := by
  unfold muteUnit
  split
  · exact sigmaPos_nonneg C 𝔼 hc hK root _ _
  exact le_rfl

local notation "𝚂" => muteUnit C L hc hK (T:=T) root en stop
local notation "𝚇" => eraseAt (T:=T) C L root en stop
theorem muted_unit {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (U : Finset (Cities n)) :
    tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) hn2 hT hc)
      ((sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase 𝚇) U ≤
      (Column.J:ℝ) * 𝚂 U := by
  unfold tailUnitPos
  refine mul_le_mul_of_nonneg_left ?_ J_nonneg
  refine (Finset.fold_max_le _).mpr ⟨mute_nn C L hc hK root en stop U,fun dd hd => ?_⟩
  obtain ⟨_,htail,h,t,hpos⟩ := Finset.mem_filter.mp hd
  rw [withDiagram_tail hn C hc (sitePortion (T := T) C) hn2 hT root] at htail
  have hn' : ¬ eraseAt (T:=T) C L root en stop dd := by
    intro hh
    simp [PrimaryFlow.erase,hh] at hpos
  have hm : ¬ muteLift L root en stop U := by
    rintro ⟨V,hv,h⟩
    rw [← htail,paperTail] at hv
    exact hn' (Or.inr ((lift_inj hv) ▸ h))
  rw [muteUnit,ite_eq_right hm,← site_sigma C L hc hK root]
  simp only [PrimaryFlow.erase,hn',ite_false] at hpos
  have hpos' : 0 < poolFlow root
      (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root)
      (rootFree (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) root (sitePortion (T := T) C)) dd h t := hpos
  obtain ⟨e,he⟩ := poolFlow_pos' hpos'
  obtain ⟨hp,h0,h1⟩ := rootFree_pos he
  rw [headsWith_side hn C (sitePortion (T := T) C) hT root] at h0 h1
  exact (Finset.le_fold_max _).mpr
    (.inr ⟨dd,Finset.mem_filter.mpr ⟨mem_univ _,htail,h0,h1,e,hp⟩,le_rfl⟩)

theorem muted_need (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) :
    smallerNeedOf hn C L hc hK hn2 hT root K htop hsingle z 𝚇 ≤
      ((sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase 𝚇).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U *
          max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  unfold smallerNeedOf
  rw [withTails_eq hn C hc (sitePortion (T := T) C) hn2 hT root]
  exact need_le_of_unit root z
    (fun U => tailUnitPos_nonneg _ _ U)
    (fun U => muted_unit hn C L hc hK root en stop (keep := K) (htop := htop) (hsingle := hsingle)
      hn2 hT U)

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.muted_need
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
local notation "𝚂" => muteUnit C L hc hK (T:=T) root en stop

def muteRefund (U : Piece n) := if root ∈ U then 0 else uncharged L root en stop U
theorem mute_restored_le :
    (∑ U ∈ univ.image (paperTail C (T := T)),
      𝚂 U * restore (cutSum (splitPoint x root) U - 2)) ≤
      Grid.bill hc d.u (𝔼).removals (muteRefund L root en stop) := by
  let S := (univ.image (paperTail C (T := T))).filter fun U => 0 < 𝚂 U
  let A := Grid.active hc d.u (𝔼).removals
  let f := fun U => 𝚂 U * restore (cutSum (splitPoint x root) U - 2)
  have hsub : S ⊆ A.image Family.lift := by
    intro U hU
    obtain ⟨V,hv,h,_,_⟩ := tail_active C 𝔼 hc hK root ((mem_filter.mp hU).2.trans_le (mute_le C L hc hK root en stop U))
    exact mem_image.mpr ⟨V,hv,h⟩
  calc
    _ = ∑ U ∈ S, f U := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro U hU h
      have hn : ¬0 < 𝚂 U := fun h' => h (mem_filter.mpr ⟨hU,h'⟩)
      unfold f
      rw [le_antisymm (not_lt.mp hn) (mute_nn C L hc hK root en stop _),zero_mul]
    _ ≤ ∑ U ∈ A.image Family.lift, f U := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ =>
        mul_nonneg (mute_nn C L hc hK root en stop U) (restore_nn _))
    _ ≤ _ := by
      rw [sum_image lift_inj.injOn]
      refine sum_le_sum fun V hV => ?_
      unfold f
      by_cases hp : 0 < 𝚂 (Family.lift V)
      · obtain ⟨V',_,he,hr,hle⟩ := tail_active C 𝔼 hc hK root (hp.trans_le (mute_le C L hc hK root en stop _))
        have he' := lift_inj he
        subst V'
        have hnot : ¬ muted L root en stop V := by
          intro h
          rw [muteUnit,ite_eq_left ((mute_lift_eq L root en stop V).mpr h)] at hp
          exact (lt_irrefl _ hp)
        rw [cutSum_splitPoint_lift root _ hr,muteRefund,ite_eq_right hr,uncharged,ite_eq_right hnot,Grid.excess,
          ite_eq_right (Grid.member_info (mem_filter.mp hV).1).2]
        exact mul_le_mul_of_nonneg_right ((mute_le C L hc hK root en stop _).trans hle) (restore_nn _)
      · rw [le_antisymm (not_lt.mp hp) (mute_nn C L hc hK root en stop _),zero_mul]
        refine mul_nonneg (mem_filter.mp hV).2.2.le ?_
        unfold muteRefund uncharged
        split_ifs <;> first | exact le_rfl | exact restore_nn _

def afterBill (U : Piece n) :=
  if U ∈ L.removals then afterField C L root en stop U else rootOrRestore x root U

theorem after_bill_sum :
    (∑ U ∈ members c, arrival hc d.u U * afterBill C L root en stop U) =
    Grid.bill hc d.u L.removals (rootOrRestore x root) +
      ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * afterField C L root en stop U := by
  rw [← active_sum hc (shift_ok d) L.removals (afterBill C L root en stop)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun U hU => ?_) (sum_congr rfl fun U hU => ?_)
  · rw [afterBill,ite_eq_right (mem_filter.mp hU).2.1]
  rw [afterBill,ite_eq_left (mem_inter.mp hU).2]

theorem mute_clear :
    clearedTotal C 𝔼 hc hK (T := T) root +
      (∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U * restore (cutSum (splitPoint x root) U - 2)) ≤
    2 * chargeTotal hc d.u (roots c root) +
      (Grid.bill hc d.u L.removals (rootOrRestore x root) +
        ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * afterField C L root en stop U) := by
  have hs := active_sum hc (shift_ok d) (𝔼).removals (muteRefund L root en stop)
  have hr := mute_restored_le C L hc hK (T:=T) root en stop
  rw [empty_removals,inter_empty,sum_empty,add_zero] at hs
  rw [Grid.bill,empty_removals,hs] at hr
  rw [← after_bill_sum,clearing_identity]
  refine (add_le_add le_rfl hr).trans (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (root_fee_total (d := d) hc root) zero_le_two) le_rfl))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  rw [mul_left_comm (2:ℝ),← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (prices_nn hc (shift_ok d) hU).1
  have hne := (member_info hU).2
  have hi := inbound_cut C (hx := hx) (T := T) hc hK U
  unfold afterBill afterField rootOrRestore rootFee muteRefund uncharged muted
  by_cases h : root ∈ U <;> by_cases hm : U ∈ L.removals <;>
    simp [h,hm,hne,Grid.excess] <;> linarith only [hi]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.mute_clear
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
local notation "𝚂" => muteUnit C L hc hK (T:=T) root en stop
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
      ∑ r : HeadTripod.Rows C, mutePrefix hn C L hc hK (T:=T) root en stop r z := by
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
    IntervalIntegrable (mutePrefix hn C L hc hK (T:=T) root en stop r) MeasureTheory.volume 0 1 := by
  by_cases h : 𝚇 (Fin.castAdd q r.1,r.2)
  · unfold mutePrefix; simp only [h,ite_true]
    exact intervalIntegrable_const
  unfold mutePrefix; simp only [h,ite_false]
  exact prefixMajorant_integrable hn C 𝔼 hc hK W root r.1 r.2

theorem mute_integral (r : HeadTripod.Rows C) :
    (∫ z in (0:ℝ)..1, mutePrefix hn C L hc hK (T:=T) root en stop r z) ≤
      muteBound hn C L hc hK (T:=T) root en stop r := by
  by_cases h : 𝚇 (Fin.castAdd q r.1,r.2)
  · simp [mutePrefix,muteBound,h]
  simp only [mutePrefix,muteBound,h,ite_false]
  exact prefixMajorant_integral_le hn C 𝔼 hc hK W root r.1 r.2

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.mute_prefix_loss
#print axioms Reservations.Laminar.HeadSite.Access.mute_integral
end
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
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
variable (en stop : Piece n → Prop)
local notation "𝚇" => eraseAt (T:=T) C L root en stop
local notation "𝚂" => muteUnit C L hc hK (T:=T) root en stop
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))
local notation "q" => Finset.card (zeroEdges c T)
def innerAdjust (r : HeadTripod.Rows C) :=
  if withoutPair L root en (source C r) ∧ ¬ Cleared C root r.1 then
    volume (𝔸 r.1) - spent hn C L hc hK (T:=T) root r else 0

def outerAdjust (r : HeadTripod.Rows C) :=
  if muted L root en stop (source C r) ∧ destination C r ∉ L.removals then volume (𝔸 r.1) else 0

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
    live C L root U - routed hn C L hc hK (T:=T) root en U =
    ∑ r : HeadTripod.Rows C, if destination C r = U then
      innerAdjust hn C L hc hK (T:=T) root en r else 0 := by
  by_cases hr : root ∈ U
  · rw [live,routed,ite_eq_left hr,ite_eq_left hr,sub_self]
    symm
    refine sum_eq_zero fun r _ => ?_
    split
    · rename_i h
      simp [innerAdjust,clear_direction,h,hr]
    exact rfl
  rw [rows_live,routed,ite_eq_right hr,support_rows,interior,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hd : destination C r = U
  swap
  · simp [hd]
  by_cases hm : source C r ∈ L.removals
  swap
  · simp [hd,hr,hm,innerAdjust,barred,withoutPair]
  by_cases hs : root ∈ source C r
  · have hcl := (clear_direction C root r).mpr (.inr hs)
    simp [hd,hr,hs,hm,innerAdjust,barred,spent,hcl,withoutPair]
  have hcl : ¬Cleared C root r.1 := by rw [clear_direction,hd]; simp [hr,hs]
  by_cases he : en (source C r) <;> simp [hd,hr,hs,hm,innerAdjust,barred,hcl,he,withoutPair]

theorem outer_rows (U : Piece n) :
    outbound C L U - unspent C L root en stop U =
    ∑ r : HeadTripod.Rows C, if source C r = U then outerAdjust C L root en stop r else 0 := by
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
    innerAdjust hn C L hc hK (T:=T) root en r else 0) +
  (𝔸 r.1).parent.price * (if source C r ∈ L.removals then
    outerAdjust C L root en stop r else 0)

theorem recover_eq :
    (∑ r : HeadTripod.Rows C, recover hn C L hc hK (T:=T) root en stop r) =
    ∑ U ∈ members c ∩ L.removals, arrival hc d.u U *
      ((live C L root U - routed hn C L hc hK (T:=T) root en U) +
       (outbound C L U - unspent C L root en stop U)) := by
  unfold recover
  rw [sum_add_distrib]
  conv_rhs =>
    enter [2,U]
    rw [inner_rows,outer_rows,mul_add]
  rw [sum_add_distrib]
  rw [sites_rows C L hc _ _ (destination_mem C), sites_rows C L hc _ _ (source_mem C)]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.recover_eq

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
local notation "𝚂" => muteUnit C L hc hK (T:=T) root en stop
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))
local notation "q" => Finset.card (zeroEdges c T)
local notation "𝔾" => reachedLoss hn C 𝔼 hc hK (T:=T) W root
local notation "𝚈" => prefixBound hn C 𝔼 hc hK (T:=T) W root
local notation "𝚁" => muteBound hn C L hc hK (T:=T) root en stop
local notation "𝙿" => mutePrefix hn C L hc hK (T:=T) root en stop
local notation "𝙹" => recover hn C L hc hK (T:=T) root en stop
local notation "𝕃" => attachmentTotal C L hc hK (T:=T)

theorem erased_iff (r : HeadTripod.Rows C) :
    𝚇 (Fin.castAdd q r.1,r.2) ↔
      (withoutPair L root en (source C r) ∧ destination C r ∈ L.removals) ∨ muted L root en stop (source C r) := by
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
  by_cases hz : withoutPair L root en (source C r)
  swap
  · have hh : ¬ muted L root en stop (source C r) := fun hh => hz ⟨hh.1,.inr hh.2.2.2⟩
    simp [hz,hh]
  have hs := hz.1
  by_cases hd : destination C r ∈ L.removals
  · by_cases hcl : Cleared C root r.1 <;> simp [hz,hs,hd,hcl] <;> linarith only
  by_cases hm : muted L root en stop (source C r)
  · by_cases hcl : Cleared C root r.1 <;> simp [hz,hs,hd,hcl,hm] <;> linarith only [h1,h2]
  simp [hz,hs,hd,hm]

theorem recover_total :
    (∑ r, 𝚁 r) ≤ clearedTotal C 𝔼 hc hK (T:=T) root + 𝔾 +
      ∑ U ∈ members c ∩ L.removals, arrival hc d.u U *
        ((live C L root U - routed hn C L hc hK (T:=T) root en U) +
         (outbound C L U - unspent C L root en stop U)) := by
  have h := sum_le_sum (s:=univ) (fun r _ => recover_row hn C L hc hK (T:=T) root en stop r)
  rw [sum_add_distrib,recover_eq] at h
  conv_rhs at h => lhs; rw [Fintype.sum_prod_type]
  rw [← prefixCost_eq]
  exact h

theorem muted_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) :
    SmallerBound hn C L hc hK hn2 hT root 𝚇
      (retainedNeed hn C L hc hK (T:=T) root en stop) := by
  let f z := smallerNeedOf hn C L hc hK hn2 hT root (initKeep x root (Retention.eta z))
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
    (univ.image (paperTail C (T := T))) 𝚂 (mute_nn C L hc hK root en stop)
  have hh : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      f z ≤ (a z - 𝕃) + ∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U * max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
    intro z _
    refine (muted_need hn C L hc hK root en stop hn2 hT _ _ _ z).trans ?_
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
  have hb := mute_clear C L hc hK (T:=T) root en stop
  rw [attachment_members,retainedNeed]
  simp only [retainedOpening,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at ht ⊢
  linarith only [ht,hb]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.muted_bound

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access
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

theorem retained_rows (en stop : Piece (n+1) → Prop) {ε : ℝ} (he : 0 < ε) :
    ∃ tab, SmallerOpen hc hx C ht hn2 tab ∧
      ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β ≤
        retainedCharge hc hx C ht en stop β + (gamma:ℝ)*ε := by
  obtain ⟨tab,need,price⟩ := smaller_rows hc hx C ht hn2
    (muted_bound 𝕟 C 𝕃 hc ht 𝕣 en stop hn2 ht) he
  exact ⟨tab,need,price _⟩

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.retained_rows
