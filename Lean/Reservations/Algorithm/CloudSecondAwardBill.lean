import CloudSecondAwardTests
import CloudSecondAwardPair
import CloudSecondAwardDuo
import CloudSecondAwardPositive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Combining the two designation prices and the remaining tests. A
special test covers its own event and leaves at most one further fee. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


variable {j m q k : J} {u v b : Bool}

def Bill (C : Source D) (j : J) (b : Bool) (E V : Event J A) :=
  ∀ z, ind (E z) ≤ ind (dry D j z ∧ V z) +
    ∑ c ∈ C.δ.red j b, ind (fee C j c V z)

theorem Bill.weaken {V : Event J A} (h : Bill C j b E V) (hle : ∀ z, G z → E z) :
    Bill C j b G V := fun z => (ind_imp (hle z)).trans (h z)

theorem single_bill (C : Source D) (p : D.SinglePair j) (b : Bool)
    (V : Mask A → (J → Bool) → Prop)
    (hv : ∀ x s, D.designPair p.k p.i p.c p.b x s → V x s) :
    Bill C j b (denied C j b (basic D p.k p.i p.c p.b)) (fun z => V z.x z.s) := by
  intro z
  let T := C.δ.tests C.hh z.ω
  let Δ := C.δ.pass C.hh z.ω
  have wit : T.wit j b = ∅ := by simp [T,Descending.tests,p.single]
  have he := p.pair.trans (add_comm _ _)
  by_cases hd : dry D j z
  · simp only [denied,fee,hd,true_and]
    by_cases hw : basic D p.k p.i p.c p.b z
    · rw [ind_oneP (hv z.x z.s hw)]
      exact (ind_le_one _).trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => ind_nonneg _)))
    rw [or_iff_left hw]
    have h := D.excl_designP T Δ.toDescentM Δ.hopp j b p.earlier he wit
      (fun _ h => D.common_single C.hh p h) V hv z.x z.s
    refine h.trans (add_le_add le_rfl (sum_le_sum ?_))
    intro c _
    apply ind_imp
    rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨⟨D.LR_mono _ _ _ (D.bound j).le h₁,
      fun y => h₂ ((D.stableR _ _ _ (D.mark_lower j) (D.bound j).le).mp y)⟩,h₃⟩
  simp [denied,fee,hd,ind]

theorem ordinary_bill (C : Source D) (p : D.SinglePair j) (b : Bool) :
    Bill C j b (denied C j b (basic D p.k p.i p.c p.b)) (basic D p.k p.i p.c p.b) :=
  single_bill C p b (D.designPair p.k p.i p.c p.b) (fun _ _ h => h)

theorem special_free (C : Source D) (p : D.SinglePair j) :
    ∀ z, ¬fee C j (D.mark p.k + D.mark p.i) (special D p.k p.i p.c p.b) z := by
  intro z hz
  have he := p.pair.trans (add_comm _ _)
  have htop := D.repr_top _ _ p.earlier he
  have low : D.Below (D.ht j) (D.mark j + (D.mark p.k + D.mark p.i)) :=
    D.below_add (D.mark_lower j) (D.below_add
      (fun i hi => D.mark_lower p.k i (p.below.le.trans hi))
      (fun i hi => D.mark_lower p.i i ((p.earlier.trans p.below).le.trans hi)))
  exact D.special_zeroP (C.rule z) p.earlier he z.x z.s
    ⟨⟨(D.stableR _ _ _ low (D.bound j).le).mp hz.2.1.1,
      fun h => hz.2.1.2 (D.LR_mono _ _ _ (D.bound j).le h)⟩,hz.2.2⟩

include H
theorem bill_le {V : Event J A} (hB : Bill C j b E V)
    {r t : ℝ} (hV : cost μ d (fun z => dry D j z ∧ V z) ≤ r) (ht : 0 ≤ t)
    (hF : ∀ c ∈ C.δ.red j b, cost μ d (fee C j c V) ≤ t) :
    cost μ d E ≤ r + 2*t := by
  refine (sum_bound H (C.δ.red j b) (fun c => fee C j c V) _ hB d).trans (add_le_add hV ?_)
  refine (Finset.sum_le_sum hF).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.δ.red_two j b) ht

theorem special_le (p : D.SinglePair j)
    (hs : D.mark p.k + D.mark p.i ∈ C.δ.red j b)
    {r t : ℝ} (hV : cost μ d (fun z => dry D j z ∧ special D p.k p.i p.c p.b z) ≤ r)
    (ht : 0 ≤ t)
    (hF : ∀ c ∈ C.δ.red j b, c ≠ D.mark p.k + D.mark p.i →
      cost μ d (fee C j c (special D p.k p.i p.c p.b)) ≤ t) :
    cost μ d (denied C j b (basic D p.k p.i p.c p.b)) ≤ r + t := by
  let W := special D p.k p.i p.c p.b
  have hB : Bill C j b (denied C j b (basic D p.k p.i p.c p.b)) W :=
    single_bill C p b (fun x s => D.SpecW x s p.k p.i p.c p.b) (fun _ _ h => D.specW_of h)
  refine (sum_bound H (C.δ.red j b) (fun c => fee C j c W) _ hB d).trans (add_le_add hV ?_)
  rw [← add_sum_erase _ _ hs,cost_zero H d (special_free C p),zero_add]
  refine (Finset.sum_le_sum (g:=fun _ => t) (fun c hc =>
    hF c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have le : ((C.δ.red j b).erase (D.mark p.k + D.mark p.i)).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hs]
    have := C.δ.red_two j b
    omega
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le : (((C.δ.red j b).erase
    (D.mark p.k + D.mark p.i)).card:ℝ) ≤ 1) ht).trans (by simp)

include g hb
theorem basic_le (hqm : D.ht q < D.ht m) (he : D.mark j = D.value m u + D.value q v)
    (hB : Bill C j b E (basic D m q u v)) (hT : ∀ c ∈ C.δ.red j b, Tariff C μ j m q u v c)
    (hn : D.mark m + D.mark q ∉ C.δ.red j b) :
    cost μ none E ≤ 17/64 := by
  have hjm := D.lower_top (D.repr_top u v hqm he) (D.mark_lower j)
  have hV := basic_cost H g hb u v (D.ht_ne hqm) (D.ht_ne hjm) (D.ht_ne (hqm.trans hjm))
  exact (bill_le H hB hV (by norm_num : (0:ℝ) ≤ 3/128) (fun c hc =>
    (hT c hc).main (fun eq => hn (eq ▸ hc)))).trans (by norm_num)

theorem cond_le (hqm : D.ht q < D.ht m) (he : D.mark j = D.value m u + D.value q v)
    (hB : Bill C j b E (basic D m q u v)) (hT : ∀ c ∈ C.δ.red j b, Tariff C μ j m q u v c)
    (k : J) : cost μ (some (D.mark k)) E ≤ 5/16 := by
  have hjm := D.lower_top (D.repr_top u v hqm he) (D.mark_lower j)
  have hV := basic_cond H g hb u v (D.ht_ne hqm) (D.ht_ne hjm) (D.ht_ne (hqm.trans hjm)) k
  exact (bill_le H hB hV (by norm_num : (0:ℝ) ≤ 1/32)
    (fun c hc => (hT c hc).base _ (narrow_mark D k))).trans (by norm_num)

theorem sharp_le (hqm : D.ht q < D.ht m) (he : D.mark j = D.value m u + D.value q v)
    (hB : Bill C j b E (basic D m q u v)) (hT : ∀ c ∈ C.δ.red j b, Tariff C μ j m q u v c)
    (jk : j ≠ k) (hn : D.NoComplement j k) : cost μ (some (D.mark k)) E ≤ 9/32 := by
  have hjm := D.lower_top (D.repr_top u v hqm he) (D.mark_lower j)
  obtain ⟨nk,ns⟩ := hn hqm he
  have hV := basic_sharp H g hb u v (D.ht_ne hqm) (D.ht_ne hjm) (D.ht_ne (hqm.trans hjm)) jk nk ns
  exact (bill_le H hB hV (by norm_num : (0:ℝ) ≤ 1/32)
    (fun c hc => (hT c hc).base _ (narrow_mark D k))).trans (by norm_num)

theorem single_le (p : D.SinglePair j) (b : Bool) :
    cost μ none (denied C j b (basic D p.k p.i p.c p.b)) ≤ 17/64 := by
  by_cases hs : D.mark p.k + D.mark p.i ∈ C.δ.red j b
  · have hV := spec_cost H g hb p.c p.b (D.ht_ne p.earlier) (D.ht_ne p.below)
      (D.ht_ne (p.earlier.trans p.below))
    exact (special_le H p hs hV (by norm_num : (0:ℝ) ≤ 1/64)
      (fun _ hc hn => special_test H g hb p hc hn hs)).trans (by norm_num)
  exact basic_le H g hb p.earlier (p.pair.trans (add_comm _ _))
    (ordinary_bill C p b) (fun _ hc => single_tariff H g hb p hc) hs

theorem special_cond (p : D.SinglePair j) (b : Bool)
    (hs : D.mark p.k + D.mark p.i ∈ C.δ.red j b) (k : J) :
    cost μ (some (D.mark k)) (denied C j b (basic D p.k p.i p.c p.b)) ≤ 9/32 := by
  have hV := spec_cond H g hb p.c p.b (D.ht_ne p.earlier) (D.ht_ne p.below)
    (D.ht_ne (p.earlier.trans p.below)) k
  refine (special_le H p hs hV (by norm_num : (0:ℝ) ≤ 1/32) ?_).trans (by norm_num)
  intro c hc _
  exact (mono H _ (fun z h => ⟨h.1,h.2.1,fun y => h.2.2 (D.specW_of y)⟩)).trans
    (single_cond H g hb p hc k)

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.single_le
#print axioms Reservations.Paper.Fair.Search.Select.Award.special_cond
