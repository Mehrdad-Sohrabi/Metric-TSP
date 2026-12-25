import Reservations.SmallActual
import Reservations.IntermediatePrice

/-!
# All ranges of the nonmixed regional tariff

The normalized score is computed from the actual conditional means.
Using this score in the tour construction requires the singleton
comparison, which appears explicitly in the final theorem.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def nonmixed (e : ℝ) : Stage := if e ≤ 1 then .ordinary else .last

theorem ordinary_payment (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 1) :
    demandAt L .ordinary P ≤ (Column.rH:ℝ)*(3/4*cr .first*scoreAt L hx ν .ordinary P hp)+
      phiBill (excess x P)+tollAt L false P := by
  by_cases hh : excess x P ≤ 0.020
  · have he' : demandAt L .ordinary P ≤
        3/4*cr .first*(Column.rH:ℝ)*scoreAt L hx ν .ordinary P hp +
        earlyPrice (excess x P) + tollAt L false P := early_sum L hx ν hν h hP hp hh false
    rw [phiBill,ite_eq_left hh]
    linarith only [he']
  have h2 : excess x P < 2 := by linarith
  have hs : Stage.ordinary.allowed (excess x P) := he
  exact nonmixed_first (lt_of_not_ge hh) he (demand_bound L hx h.1 .ordinary)
    (toll_nn L hx h false) (score_nn L hx ν hν h hP hp h2 hs)
    (paid_plain L hx ν hν h hP hp h2 hs rfl _ (by norm_num [Column.rH]))

theorem last_payment (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) (h1 : 1 < excess x P) :
    demandAt L .ordinary P ≤ (Column.rB:ℝ)*(3/4*cr .high*scoreAt L hx ν .last P hp)+
      phiBill (excess x P)+tollAt L false P := by
  have hs : Stage.last.allowed (excess x P) := ⟨h1.le,he.le⟩
  exact nonmixed_last h1 he (demand_bound L hx h.1 .ordinary)
    (last_weight L hx h.1) (toll_nn L hx h false)
    (paid_plain L hx ν hν h hP hp he hs rfl _ (late_bounds h1.le he.le).1)

theorem tariff_payment (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) :
    (Column.cQ:ℝ)*demandAt L .ordinary P ≤
      (Column.extCost:ℝ)*scoreAt L hx ν (nonmixed (excess x P)) P hp +
      (Column.cQ:ℝ)*(phiBill (excess x P)+tollAt L false P) := by
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  unfold nonmixed
  split
  · rename_i he'
    have hs : Stage.ordinary.allowed (excess x P) := he'
    have h0 := score_nn L hx ν hν h hP hp he hs
    linarith only [mul_le_mul_of_nonneg_right common_rate.1 h0,
      mul_le_mul_of_nonneg_left (ordinary_payment L hx ν hν h hP hp he') hq]
  · rename_i he'
    have hs : Stage.last.allowed (excess x P) := ⟨(lt_of_not_ge he').le,he.le⟩
    have h0 := score_nn L hx ν hν h hP hp he hs
    linarith only [mul_le_mul_of_nonneg_right common_rate.2.1 h0,
      mul_le_mul_of_nonneg_left (last_payment L hx ν hν h hP hp he (lt_of_not_ge he')) hq]

theorem charge_equiv (z : ℝ) : τ z = Incidence.tau Incidence.paperPolicy.θ z := by
  unfold τ Incidence.tau Incidence.odds
  have he : bStar = (Column.theta:ℝ)/(1-Column.theta) := parameters.2.2.2.2.1
  rw [he,mul_comm (1-z)]
  rfl

theorem list_payment (hD : castShore P ∈ D) :
    demandAt L .ordinary P = L.fee (castShore P) := by
  rw [RegionList.fee,← list_image L hD,sum_image cast_inj.injOn]
  exact sum_congr rfl fun U _ => charge_equiv _

def required (P : Shore n) :=
  L.price (castShore P)*((Column.cQ:ℝ)/(Column.extCost:ℝ))*
    (L.fee (castShore P) - phiBill (excess x P) - tollAt L false P)

theorem tariff_claim (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) (test : tested L hx ν (nonmixed (excess x P)) P hp) :
    L.Row hx lam_nn δ ν (castShore P) (required L P) := by
  let s := nonmixed (excess x P)
  have h1 := tariff_payment L hx ν hν h hP hp he
  rw [list_payment L h.1] at h1
  have hext : 0 < (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
  have bound : required L P ≤ L.price (castShore P) * scoreAt L hx ν s P hp := by
    unfold required
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.2.1.le
    rw [div_mul_eq_mul_div,div_le_iff₀ hext]
    unfold s
    linarith only [h1]
  exact .inr ⟨P,rfl,hP,he,hp,_,_,_,threshold_valid L hx s _ h.1,test,
    bound.trans_eq (charge_form L hx ν hν h.1 hP hp h.2.1 s)⟩

end Reservations.Exterior.Controls.Region.Stage
