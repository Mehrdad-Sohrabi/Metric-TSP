import Reservations.PathTodayTransport

/-!
# §6.7. Incidence allowance on the exchanged basis

Only links on intact strings and failed internal tests require counting.
At a vertex with two terminal contacts both links can be counted, since
retaining them both forces an intact string in either basis.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J A : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V : Piece n}
  {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

theorem at_rim (hf : F ⊆ q.heavyPool J) (he : e ∈ F) (hu : E.owner e ∈ A)
    (hv : E.peer e ∉ q.ordinary) : e ∈ q.rimLinks J A := by
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hf he,?_⟩,?_⟩
  · have hm : E.owner e ∈ Sym2.map q.U e := by rw [E.actual e he]; simp
    induction e using Sym2.ind with
    | _ i j =>
      change E.owner s(i,j) ∈ s(q.U i,q.U j) at hm
      rcases Sym2.mem_iff.mp hm with eq|eq
      · exact ⟨i,Sym2.mem_mk_left _ _,eq ▸ hu⟩
      exact ⟨j,Sym2.mem_mk_right _ _,eq ▸ hu⟩
  intro hi
  have hm : E.peer e ∈ Sym2.map q.U e := by rw [E.actual e he]; simp
  apply hv
  induction e using Sym2.ind with
  | _ i j =>
    change E.peer s(i,j) ∈ s(q.U i,q.U j) at hm
    rcases Sym2.mem_iff.mp hm with eq|eq
    · rw [eq]; exact (mem_filter.mp hi).2 _ (Sym2.mem_mk_left _ _)
    rw [eq]; exact (mem_filter.mp hi).2 _ (Sym2.mem_mk_right _ _)

theorem Shift.shared_pair (g : D.Shift E) (hj : q.relevant J) (h : q.First H J)
    (hu : U ∈ J ∩ q.ordinary) (h₂ : 2 ≤ (E.held U).card)
    (ht : ∀ V ∈ E.held U, V ∉ q.ordinary) :
    2 ≤ (E.sharedEnds H U).card := by
  let A := cluster (core R.graph J) (J ∩ q.ordinary) U
  have ha : A ∈ q.strings J := mem_image_of_mem _ hu
  have huA : U ∈ A := cluster_self _ hu
  have links (V) (hv : V ∈ E.held U) :
      ∃ e ∈ F, e ∈ q.rimLinks J A ∧ E.owner e = U ∧ E.peer e = V := by
    have hn := ht V hv
    obtain ⟨e,he,ho,hp⟩ := E.held_mem.mp hv
    exact ⟨e,he,at_rim (E:=E) g.basis.sub he (ho.symm ▸ huA) (hp.symm ▸ hn),ho,hp⟩
  obtain ⟨V,hv,W,hw,hne⟩ := one_lt_card.mp h₂
  obtain ⟨e,he,her,heo,hep⟩ := links V hv
  obtain ⟨p,hp,hpr,hpo,hpp⟩ := links W hw
  have ne : e ≠ p := fun g => hne (hep.symm.trans (by rw [g,hpp]))
  have hF : A ∈ q.unbroken F J := by
    refine q.unbroken_mem.mpr ⟨ha,fun y hy => ?_⟩
    by_cases hi : y ∈ q.insideLinks J
    · exact q.pinned_inside hj h g.preserve hi
    have h₀ : y ∈ q.rimLinks J A := mem_sdiff.mpr ⟨hy,hi⟩
    rw [q.rim_exhaust hj ha her hpr ne,mem_insert,mem_singleton] at h₀
    exact h₀.elim (fun g => g.symm ▸ he) (fun g => g.symm ▸ hp)
  rw [← q.pinned_preserves hj h g.basis g.preserve] at hF
  refine one_lt_card.mpr ⟨V,mem_filter.mpr ⟨hv,?_⟩,W,mem_filter.mpr ⟨hw,?_⟩,hne⟩
  · rw [← heo,← hep]
    exact (E.held_index g.basis.sub he _).mpr
      (mem_union_left _ (mem_biUnion.mpr ⟨A,hF,her⟩))
  rw [← hpo,← hpp]
  exact (E.held_index g.basis.sub hp _).mpr
    (mem_union_left _ (mem_biUnion.mpr ⟨A,hF,hpr⟩))

theorem spent_pos_held (hx : x ∈ subtourLP n) (hu : U ∈ J ∩ q.ordinary)
    (hs : 0 < E.spent U) : 2 ≤ (E.held U).card ∧ (E.untested U).Nonempty := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have ht : E.testSlot U ≤ (E.tests U).card := by
    rw [testSlot]
    split
    next h => exact_mod_cast card_pos.mpr h
    exact Nat.cast_nonneg _
  have hp : 0 < E.testSlot U + ((E.untested U).card:ℝ)-1 :=
    pos_of_mul_pos_left hs hn
  have he : ((E.tests U).card:ℝ) + (E.untested U).card = (E.held U).card :=
    by exact_mod_cast card_inter_add_card_sdiff (E.held U) (E.chosen U)
  constructor
  · have : (1:ℝ) < (E.held U).card := by linarith only [he,hp,ht]
    exact_mod_cast this
  apply card_pos.mp
  have ht' : E.testSlot U ≤ 1 := by unfold testSlot; split <;> norm_num
  exact_mod_cast (by linarith only [hp,ht'] : (0:ℝ) < (E.untested U).card)

/-- A rate for charging each shared link covers either one terminal
contact or half the charge at a vertex with two such contacts. -/
structure IncidenceRate (w r : ℝ) : Prop where
  weight_nn : 0 ≤ w
  rate_nn : 0 ≤ r
  free : 3*w ≤ qE + 1
  one_nn : 0 ≤ 2*w - qE
  one : (2*w-qE)*(Column.theta:ℝ) ≤ r
  two : (3*w-qE)*(Column.theta:ℝ) ≤ 2*r

theorem heavyRate : IncidenceRate wi 0.167 := by
  obtain ⟨hw,hq,_,hp,_⟩ := dense_rates
  obtain ⟨h₁,_,h₂⟩ := retained_rates
  exact ⟨hw,by norm_num,h₁,by linarith only [hw,hq],hp,by linarith only [h₂]⟩

theorem middleRate : IncidenceRate qE 0.048 := by
  constructor <;> norm_num [qE,Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,
    Column.rho,Column.v,Column.B,Column.h,Column.fH,Column.theta,Column.R,Column.f]

variable {w r : ℝ}

theorem Shift.charge_end (g : D.Shift E) (hw : IncidenceRate w r) (C : q.CycleSet J)
    (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hu : U ∈ J ∩ q.ordinary) :
    w*(q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U) ≤
      qE*q.loss U + (q.loss U - E.spent U) + r*((E.sharedEnds H U).card:ℝ) := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp (mem_inter.mp hu).2).2.1
  have hb := (q.ordinary_degree (mem_filter.mp hj.1).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2)
  have hC := (card_le_card (C.contactEnds_sub hj.1 U)).trans_eq hb
  have h₂ : w * (((C.contactEnds U).card:ℝ)*q.loss U) ≤ w * (2*q.loss U) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hn)
      hw.weight_nn
  have hr := hw.free
  have hr' : 0 ≤ 3*w - qE := by linarith only [hw.weight_nn,hw.one_nn]
  have hr'' := hw.two
  by_cases hs : 0 < E.spent U
  swap
  · linarith only [mul_le_mul_of_nonneg_right hr hn,h₂,not_lt.mp hs,
      mul_nonneg hw.rate_nn (Nat.cast_nonneg (α:=ℝ) (E.sharedEnds H U).card)]
  obtain ⟨hfull,hmiss⟩ := spent_pos_held hx hu hs
  have ha := E.spent_le_loss hx hj.1 hu
  rcases le_or_gt (C.contactEnds U).card 1 with hc|hc
  · have h₁ : w * (((C.contactEnds U).card:ℝ)*q.loss U) ≤ w * (1*q.loss U) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hn)
        hw.weight_nn
    have hh : (1:ℝ) ≤ (E.sharedEnds H U).card := by
      exact_mod_cast g.shared_pos hj h t hk hu hfull hmiss
    have hm := mul_le_mul_of_nonneg_left hl hw.one_nn
    linarith only [ha,h₁,mul_le_mul_of_nonneg_left hh hw.rate_nn,hm,hw.one]
  have ht : ∀ V ∈ E.held U, V ∉ q.ordinary := by
    have eq := eq_of_subset_of_card_le (C.contactEnds_sub hj.1 U) (hb.le.trans hc)
    intro V hV
    have hh : V ∈ C.contactEnds U := eq.symm ▸ E.held_sub U hV
    exact (mem_sdiff.mp (mem_filter.mp hh).1).2
  have hh : (2:ℝ) ≤ (E.sharedEnds H U).card := by exact_mod_cast g.shared_pair hj h hu hfull ht
  linarith only [ha,h₂,mul_le_mul_of_nonneg_left hh hw.rate_nn,hr'',mul_le_mul_of_nonneg_left hl hr']

theorem Shift.charge_all (g : D.Shift E) (hw : IncidenceRate w r) (C : q.CycleSet J)
    (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    w*(q.hardLoss J + C.interiorFee) + r*(q.cycles J:ℝ) ≤ qE*q.hardLoss J +
      (q.hardLoss J - E.used) + r*((q.denseEdges H T J).card:ℝ) := by
  have h₀ := sum_le_sum (s:= J ∩ q.ordinary) fun _ hu => g.charge_end hw C hx hj h t hk hu
  have h₁ := E.sharedEnds_count g.basis.sub H
  have h₂ : ((q.remainingLinks H T J).card:ℝ) + q.cycles J ≤ (q.denseEdges H T J).card :=
    by exact_mod_cast remainingLinks_count hj h t hk
  have hb := mul_le_mul_of_nonneg_left (le_trans (add_le_add h₁ (le_refl _)) h₂) hw.rate_nn
  rw [q.hard_eq hj, blockLosses,CycleSet.interiorFee,used]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h₀
  linarith only [h₀,hb]

end Reservations.Bands.Region.Schedule.HeavyDirections
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.charge_all
