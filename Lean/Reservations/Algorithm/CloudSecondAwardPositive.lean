import CloudSecondAwardPoint
import CloudAwardLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

namespace Award
variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
variable {j m q t : J} {u v b : Bool} {a : A}
include H g hb


theorem positive_slot (hs : Short D 6 a) (ha : a ≠ 0) (hd : a ≠ D.mark j) (b : Bool) :
    2 * μ (fun z => miss a z.x * ind (C.inSpan z (D.value j b))) =
      1/4 - μ (fun z => miss a z.x * ind (lost C j b z)) := by
  have km := Knows.miss' (k:=D.ht j) C hs (by decide)
  have pair := H.pair_coin
    (km.mul (Knows.pin_early C g _ (D.top j b) ((Short.value D _ _).mono (by decide)))) (by decide)
  have value (z : Outcome J A) :
      miss a z.x * ind (C.inSpan z (D.value j b)) +
      miss a z.x * ind (C.inSpan {z with s := Selection.flip j z.s} (D.value j b)) =
        miss a z.x * miss (D.mark j) z.x - miss a z.x * ind (lost C j b z) := by
    have eq := (D.slot_pairedR (C.rule z) z.x z.s j b).trans (D.ind_allowedAt (C.rule z) z.x z.s j b)
    rw [← mul_add,← mul_sub]
    exact congrArg (miss a z.x * ·) (by simpa only [lost,ind_and,dry,fails,miss,Source.inSpan,Source.rule] using eq)
  have p := H.mask_eq g hb (f:=fun x => miss a x * miss (D.mark j) x)
    ((Knows.miss' C hs (by decide)).mul (Knows.miss' C (Short.mark D j) (by decide))) (by decide)
  rw [D.fair_pairP g.complete (hs.below hb) (D.mark_below j) ha (C.hh.nz _) hd] at p
  refine pair.trans ?_
  rw [funext value,H.sub,p]

theorem positive_design (hs : Short D 6 a) (j m q : J) (u v : Bool)
    (h : 64 * D.E 0 (fun x => miss a x * (miss (D.mark j) x * ∑ s : J → Bool,
      ind ((x (D.mark m) = 0 ∧ s m = u) ∨ (x (D.mark q) = 0 ∧ s q = v)))) ≤
        7 * samples J) :
    μ (fun z => miss a z.x * ind (dry D j z ∧ basic D m q u v z)) ≤ 7/64 := by
  let f := fun (x : Mask A) s => miss a x * (miss (D.mark j) x * ind (D.designPair m q u v x s))
  have e := H.local_mean g hb (f:=f) ((Knows.miss' C hs (by decide)).mul
    ((Knows.miss' C (Short.mark D j) (by decide)).mul ((knows_pair C 0 m q u v).map ind))) (by decide)
  simp only [ind_and]
  change μ (fun z => f z.x z.s) ≤ _
  rw [e]
  simp only [f,designPair,← mul_sum]
  apply (div_le_iff₀ samples_pos).mpr
  linarith only [h]

theorem positive_reduction (hs : Short D 6 a) (ha : a ≠ 0) (hd : a ≠ D.mark j)
    (hE : ∀ z, ind (lost C j b z) ≤ ind (dry D j z ∧ basic D m q u v z) +
      ∑ c ∈ C.δ.red j b, ind (fee C j c (basic D m q u v) z))
    (hT : ∀ c ∈ C.δ.red j b, Tariff C μ j m q u v c)
    (h : μ (fun z => miss a z.x * ind (dry D j z ∧ basic D m q u v z)) ≤ 7/64) :
    5/128 ≤ μ (fun z => miss a z.x * ind (C.inSpan z (D.value j b))) := by
  have upper := H.mono (fun z => mul_le_mul_of_nonneg_left (hE z) (miss_bounds a z.x).1)
  let F := fun c (z : Outcome J A) => miss a z.x * ind (fee C j c (basic D m q u v) z)
  have fees : (∑ c ∈ C.δ.red j b, μ (F c)) ≤ 1/16 := by
    calc _ ≤ ∑ _c ∈ C.δ.red j b, (1 : ℝ)/32 := by
          refine sum_le_sum (fun c hc => ?_)
          refine le_trans ?_ ((hT c hc).base none (narrow_none D))
          rw [cost_none]
          exact H.mono (fun z => mul_le_of_le_one_left (ind_nonneg _) (miss_bounds _ _).2)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hcard : ((C.δ.red j b).card : ℝ) ≤ 2 := by exact_mod_cast C.δ.red_two j b
        linarith only [hcard]
  rw [← H.sum] at fees
  simp only [mul_add,mul_sum,H.add] at upper
  unfold F at fees
  linarith only [positive_slot H g hb hs ha hd b,fees,h,upper]

theorem approved (hqm : D.ht q < D.ht m) (he : D.mark j = D.value m u + D.value q v)
    (hE : ∀ z, ind (lost C j b z) ≤ ind (dry D j z ∧ basic D m q u v z) +
      ∑ c ∈ C.δ.red j b, ind (fee C j c (basic D m q u v) z))
    (hT : ∀ c ∈ C.δ.red j b, Tariff C μ j m q u v c) :
    (∀ a : A, Short D 6 a → D.ZeroRow j a →
      5/128 ≤ μ (fun z => miss a z.x * ind (C.inSpan z (D.value j b)))) ∧
    (∀ t : J, D.IndepAt j t →
      5/128 ≤ μ (fun z => miss (D.mark t) z.x * ind (C.inSpan z (D.value j b)))) := by
  have hmj := D.lower_top (D.repr_top u v hqm he) (D.mark_lower j)
  have hqj := hqm.trans hmj
  constructor
  · intro a hs h
    refine positive_reduction H g hb hs h.nz (h.diff j le_rfl) hE hT
      (positive_design H g hb hs j m q u v ?_)
    exact D.witness_design_zero C.hh g.complete h.low h.nz u v (D.ht_ne hqm) (D.ht_ne hmj)
      (D.ht_ne hqj) (h.diff j le_rfl) (h.diff m hmj.le) (h.diff q hqj.le)
      (h.free (D.ht_ne hqm) he) (h.free (D.ht_ne hqm).symm (he.trans (add_comm _ _)))
  intro t h
  have hs := (Short.mark D t).mono (show 2 ≤ 6 by decide)
  exact positive_reduction H g hb hs (C.hh.nz _) (fun h' => D.ht_ne h.1 (C.hh.inj h')) hE hT
    (positive_design H g hb hs j m q u v (D.aside_pair C.hh g.complete h hmj hqj (D.ht_ne hqm) u v))

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.approved

