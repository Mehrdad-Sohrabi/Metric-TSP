import CloudAwardEmptyPositive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A lower bound with one more zero mask equation

For an owned top with no higher opposite tests, a failure when that
owner is wet forces one of the common exclusions. Its conditional
price and a three-equation mask probability suffice.
-/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t : J} {b e : Bool}
    {d : A} {m : ℕ}

theorem no_higher (hu : ¬D.Represented (D.mark j)) (hm : D.Top (D.ht i) (D.mark j))
    (low : ∀ a ∈ C.δ.red j b, ∃ t e, D.ht t ≤ D.ht i ∧ a = D.value t e)
    (z : Outcome J A) (hit : lost C j b z) (off : ¬dry D i z) : bareLoss C j z := by
  rcases loss_parts hu z hit with h | ⟨a,ha,ha'⟩
  · exact h
  obtain ⟨t,e,lt,rfl⟩ := low _ ha
  rcases lt.eq_or_lt with eq|lt
  · obtain rfl := D.inj eq
    refine ⟨hit.1,.inr ⟨{D.mark j + D.value t e},
      D.mem_common.mpr (.inr (.inl ⟨hu,t,e,hm,rfl⟩)),?_⟩⟩
    intro a h
    obtain rfl := mem_singleton.mp h
    exact ha'.2.1
  have hlt : D.Below (D.ht i) (D.value t e) := fun l hl => (D.top _ _).1 l (lt.trans_le hl)
  have he := (D.entryR _ _ _ i (D.top_add_belowP hm hlt)).mp ha'.2.1
  exact (off he.1.1).elim

theorem low_point (hu : ¬D.Represented (D.mark j)) (hm : D.Top (D.ht i) (D.mark j))
    (low : ∀ a ∈ C.δ.red j b, ∃ t e, D.ht t ≤ D.ht i ∧ a = D.value t e)
    (d : A) (z : Outcome J A) :
    miss d z.x * ind (lost C j b z) ≤
      miss d z.x * miss (D.mark j) z.x * miss (D.mark i) z.x +
        (1 - miss (D.mark i) z.x) * ind (bareLoss C j z) := by
  have nn := (miss_bounds d z.x).1
  have le := (miss_bounds d z.x).2
  by_cases hi : dry D i z
  · have eq : miss (D.mark i) z.x = 1 := by simp [miss,ind,show z.x (D.mark i) = 0 from hi]
    rw [eq,sub_self,zero_mul,add_zero,mul_one]
    exact mul_le_mul_of_nonneg_left (ind_imp (fun h => h.1)) nn
  have eq : miss (D.mark i) z.x = 0 := by simp [miss,ind,show z.x (D.mark i) ≠ 0 from hi]
  rw [eq,mul_zero,zero_add,sub_zero,one_mul]
  exact (mul_le_of_le_one_left (ind_nonneg _) le).trans
    (ind_imp (fun hit => no_higher hu hm low z hit hi))

variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
include H g hb

theorem zero_low (b : Bool) (hd : Short D 6 d) (h : D.ZeroRow j d)
    (hu : ¬D.Represented (D.mark j)) (hm : D.Top (D.ht i) (D.mark j))
    (exc : D.mark i ≠ d + D.mark j)
    (low : ∀ a ∈ C.δ.red j b, ∃ t e, D.ht t ≤ D.ht i ∧ a = D.value t e) :
    1/32 ≤ μ (fun z => miss d z.x * ind (C.inSpan z (D.value j b))) := by
  have lt := D.lower_top hm (D.mark_lower j)
  have eq : μ (fun z => miss d z.x * miss (D.mark j) z.x * miss (D.mark i) z.x) = 1/8 := by
    rw [H.mask_eq g hb (f:=fun x => miss d x * miss (D.mark j) x * miss (D.mark i) x)
      (((Knows.miss' C hd (by decide)).mul (Knows.miss' C (Short.mark D j) (by decide))).mul
        (Knows.miss' C (Short.mark D i) (by decide))) (by decide)]
    exact D.fair_three_row C.hh g.complete h.low h.nz (h.diff j le_rfl) (h.diff i lt.le)
      (D.ht_ne lt) exc
  have cut := H.mono (low_point hu hm low d)
  rw [H.add,eq] at cut
  have cost := bare_price H g hb (residual_price H g hb) (narrow_mark D i) hm hu
  rw [cost_some H] at cost
  exact homogeneous_slot H g hb b hd h (by linarith only [cost,cut])

theorem unrep_zero (b : Bool) (hd : Short D 6 d) (h : D.ZeroRow j d)
    (hu : ¬D.Represented (D.mark j))
    (exc : ∀ mm, D.Top (D.ht mm) (D.mark j) → D.mark mm ≠ d + D.mark j) :
    1/32 ≤ μ (fun z => miss d z.x * ind (C.inSpan z (D.value j b))) := by
  obtain ⟨m,hm⟩ := g.complete _ (C.hh.nz j)
  cases ho : D.owner m with
  | none => exact zero_cheap H g hb b hd h hu hm (.inl ho)
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    by_cases high : ∃ t e, D.value t e ∈ C.δ.red j b ∧ D.ht i < D.ht t ∧ D.ht t < D.ht j
    · obtain ⟨t,e,mem,lt,lt'⟩ := high
      exact zero_cheap H g hb b hd h hu hm (.inr ⟨_,mem,
        opp_high H g hb (narrow_none D).good hm lt lt' e⟩)
    apply zero_low H g hb b hd h hu hm (exc i hm)
    intro a ha
    obtain ⟨t,e,lt,rfl⟩ := C.δ.slots _ _ a ha
    exact ⟨t,e,le_of_not_gt (fun h => high ⟨t,e,ha,h,lt⟩),rfl⟩

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.unrep_zero
