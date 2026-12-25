import Reservations.PaperLowIndependent

/-!
# The revised alpha of 104 in the two anomalous forms

On the event C=J=0, the fraction with at least one active lower
witness mark is at most three quarters. Otherwise the adjusted
payment is zero, so on average the clipped sum loses at most
three eighths of the available upper payment. This proof works
even with every already-funded triple removed.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}

theorem single_small_empty (v : D.SinglePair q.i)
    (one : number (Profile.single v).code = 100)
    (x : Mask A) (s : J → Bool) (on : x (D.mark q.i) = 0)
    (bit : x (D.value q.i q.b) = 0)
    (off : ¬ (x (D.mark v.i) = 0 ∨ x (D.mark v.k) = 0)) :
    smallDraw (Profile.single v) x s = 0 := by
  have code : (Profile.single v).code = .l100 := by
    rcases single_layout v with e|e
    · exact e
    rw [e] at one
    exact absurd one (by decide)
  have h := (binary (x (D.mark v.i))).resolve_left (not_or.mp off).1
  have k := (binary (x (D.mark v.k))).resolve_left (not_or.mp off).2
  have vals : x (D.value v.k v.c) = x (D.value v.i v.b) := by
    apply add_left_cancel (a:=x (D.value v.i v.b))
    rw [←map_add,←v.pair,on,double_zero]
  have zero : ∀ (t a b : Bool) (u : F), smallRead .l100 0 t (two_key u 1 1 a b) = 0 := by
    decide +kernel
  simp only [smallDraw,Profile.read,code,singlePanel,on,(active_bit v.zero q.b on).trans bit,
    symbol,h,k,vals,small_read]
  change (smallRead .l100 0 _ (two_key _ 1 1 _ _) : ℝ) / 50000000000 = 0
  rw [zero,Int.cast_zero,zero_div]

theorem single_code (Z : D.Family) (one : number (Z q.i).code = 100) :
    ∃ v : D.SinglePair q.i, Z q.i = .single v ∧ ¬D.pairedChild q.i := by
  cases h : Z q.i with
  | empty no =>
    rw [h,code_empty] at one
    contradiction
  | double P =>
    rw [h] at one
    have := code_double P
    omega
  | single v =>
    refine ⟨v,rfl,fun two => ?_⟩
    rw [h,code_single_paired v two] at one
    contradiction

namespace LowPanel
variable (S : LowPanel q) {p : D.SinglePair q.k}

theorem anomaly_C (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hpc : ¬D.pairedChild j) (one : number (Z q.i).code = 100)
    (ne : ¬S.exceptional)
    (hp : Z q.k = .single p) (pk : p.k = S.k) (pc : p.c = !S.d)
    (code : (Profile.single p).code = .l100) (bad : S.anomaly p)
    (hα : (w.numbers j).α ≤ 104) (b C : Bool) : cSide w q b C := by
  obtain ⟨v,hv,_⟩ := single_code (q:=q) Z one
  let act (x : Mask A) := x (D.mark v.i) = 0 ∨ x (D.mark v.k) = 0
  let Y (x : Mask A) := 1/2 * ind (S.hit 0 x)
  let V (x : Mask A) := 1/2 * (ind (S.hit 0 x) * ind (act x))
  let E := (Profile.single q).event 55
  let T := smallDraw (Z q.i)
  have same : (fun x s => E x s * V x * T x s) = fun x s => E x s * Y x * T x s := by
    funext x s
    by_cases a : ((Profile.single q).item x s).key = 55
    · by_cases on : act x
      · simp only [V,Y,ind_oneP on,mul_one]
      obtain ⟨m,v₀,_⟩ := symbol_five.mp ((key55_iff q x s).mp a).1
      have z : T x s = 0 := by
        unfold T
        rw [hv]
        exact single_small_empty v (by rwa [←hv]) x s m v₀ on
      rw [z,mul_zero,mul_zero]
    rw [show E x s = 0 from ind_zeroP a,zero_mul,zero_mul,zero_mul,zero_mul]
  have rv : D.Earlier (D.ht S.k) V := by
    intro n hn x
    simp only [V,act,S.read_hit 0 n hn x,LinearMap.add_apply,
      D.mark_lower v.k n ((v.below.trans S.lk).le.trans hn),
      D.mark_lower v.i n ((v.earlier.trans (v.below.trans S.lk)).le.trans hn), add_zero]
  have ry : D.Earlier (D.ht S.k) Y := by
    intro n hn x
    simp only [Y,S.read_hit 0 n hn x]
  have my : D.E 0 (fun x => lowMask q 0 x * Y x) = 1/32 := by
    simp only [Y,mul_left_comm (lowMask q 0 _) (1/2)]
    rw [D.E_mul,S.hit_mass reg hh ne]
    norm_num
  have mv : D.E 0 (fun x => lowMask q 0 x * V x) ≤ 3/128 := by
    have h := S.active_mass reg hh pk pc bad v
    rw [S.hit_mass reg hh ne] at h
    simp only [V,act,mul_left_comm (lowMask q 0 _) (1/2)]
    rw [D.E_mul]
    linarith only [h]
  have yes := small_repr Z one
  obtain ⟨⟨G⟩,_⟩ := free_repr hh Z yes
  have base := meanC_small reg hh Z q hpc G one S.top S.lk b C
  have pay := small_gain_exact w q (.inl ⟨rfl,one⟩) S.lk S.ki Y
    (S.offer_hit w hp pk code (.inl ⟨rfl,rfl⟩)) b C (!C)
  have nn (x : Mask A) : 0 ≤ V x :=
    mul_nonneg (by norm_num) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
  have bound := bonus_overlap q (Z q.i) yes (.inl ⟨rfl,one⟩) V nn b C (!C)
  unfold E T at same
  rw [same] at bound
  have stageV := low_stage reg hh q hpc S.top S.lk true V rv b C
  have stageY := low_stage reg hh q hpc S.top S.lk true Y ry b C
  simp only [↓reduceIte] at stageV stageY
  rw [my] at stageY
  unfold smallDraw at bound pay
  unfold cSide Totals.takeC
  linarith only [hα,base,pay,bound,mv,stageV,stageY]

end LowPanel
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.LowPanel.anomaly_C
