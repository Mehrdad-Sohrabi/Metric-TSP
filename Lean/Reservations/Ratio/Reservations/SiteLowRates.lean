import Reservations.SiteIncrements
import Reservations.Low

/-! # Transferring the manuscript's rational site tests to the actual schedule

The trial rate and the member excesses are rational because the LP point
has rational coordinates. There is no rounding of either table argument.
The identities below also identify the rational allowance in the site
checks with the corresponding term of the real-valued ledger.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def exactRate (i : Fin L.m) : ℚ :=
  1 - ∑ e ∈ (L.step i).forbidden, (rx e).choose

def exactExcess (rx : RationalData x) (U : Piece (n+1)) : ℚ :=
  (∑ e ∈ cutEdges U, (rx e).choose) - 2

def exactSmall (i : Fin L.m) := min (exactExcess rx (L.U i)) (exactExcess rx (L.V i))
def exactLarge (i : Fin L.m) := max (exactExcess rx (L.U i)) (exactExcess rx (L.V i))

theorem exactRate_cast (i : Fin L.m) : (exactRate L rx i : ℝ) = (L.trial i).z := by
  have hm := (L.avail i).mass_eq (x := x)
  unfold exactRate
  push_cast
  rw [sum_congr rfl (fun e _ => (rx e).choose_spec.symm),hm,Incidence.Trial.z,
    (L.trial_eq i).1,(L.trial_eq i).2]
  ring

theorem exactExcess_cast (U : Piece (n+1)) : (exactExcess rx U : ℝ) = cutSum x U - 2 := by
  unfold exactExcess
  push_cast
  rw [sum_congr rfl (fun e _ => (rx e).choose_spec.symm)]
  rfl

theorem exactSmall_cast (i : Fin L.m) : (exactSmall L rx i : ℝ) = smallEx L i := by
  rw [exactSmall,Rat.cast_min,exactExcess_cast,exactExcess_cast]
  rfl

theorem exactLarge_cast (i : Fin L.m) : (exactLarge L rx i : ℝ) = largeEx L i := by
  rw [exactLarge,Rat.cast_max,exactExcess_cast,exactExcess_cast]
  rfl

theorem exactTotal_cast (i : Fin L.m) :
    ((exactSmall L rx i + exactLarge L rx i : ℚ) : ℝ) = L.excess i := by
  rw [Rat.cast_add,exactSmall_cast,exactLarge_cast,small_add_large]

theorem low_domain (i : Fin L.m) (hz : (L.trial i).z < (k0:ℝ)) :
    Sites.f ≤ exactRate L rx i ∧ exactRate L rx i < Sites.κ ∧
    0 ≤ exactSmall L rx i ∧ exactSmall L rx i ≤ Sites.y ∧
    exactSmall L rx i ≤ exactLarge L rx i ∧ exactLarge L rx i ≤ Sites.aH := by
  have hf : (k0:ℝ) ≤ (fH:ℝ) := Incidence.paperPolicy.ordered'
  obtain ⟨hl,hr⟩ := sc_cut L i
  obtain ⟨hs,h1⟩ := sc_eligible_medium L i (hz.trans_le hf)
  have he : largeEx L i ≤ (aH:ℝ) := by
    have ht := (L.selected i).eligible.2.2
    change Incidence.paperPolicy.threshold (largeEx L i) ≤ (L.trial i).z at ht
    by_contra hn
    change ¬ largeEx L i ≤ Incidence.paperPolicy.aH at hn
    rw [Incidence.Policy.threshold,ite_eq_right hn,ite_eq_left h1] at ht
    exact hz.not_ge ht
  have hmin : 0 ≤ smallEx L i := le_min hl hr
  have hle : smallEx L i ≤ largeEx L i := (min_le_left _ _).trans (le_max_left _ _)
  rw [← exactSmall_cast L rx i] at hmin hs hle
  rw [← exactLarge_cast L rx i] at hle he
  rw [← exactRate_cast L rx i] at hz
  have hlow := (L.valid i).2.2.2
  rw [← exactRate_cast L rx i] at hlow
  exact ⟨Rat.cast_le.mp hlow,Rat.cast_lt.mp hz,by exact_mod_cast hmin,
    Rat.cast_le.mp hs,Rat.cast_le.mp hle,Rat.cast_le.mp he⟩

theorem site_path_cast (z : ℚ) :
    (Sites.A₀ z : ℝ) = pathPrice z + 2*(d:ℝ)*(1+(z:ℝ)) := by
  have hh : (0:ℝ) < Column.h := by exact_mod_cast (by decide +kernel : (0:ℚ) < Column.h)
  have hmin (x : ℝ) : min 1 (x/(Column.h:ℝ)) = min (Column.h:ℝ) x / (Column.h:ℝ) := by
    rcases le_total (Column.h:ℝ) x with h|h
    · rw [min_eq_left h,min_eq_left ((one_le_div hh).mpr h),div_self hh.ne']
    rw [min_eq_right h,min_eq_right ((div_le_one hh).mpr h)]
  have hω : (Sites.ω:ℝ) = (B:ℝ)/((v:ℝ)*(Column.h:ℝ)) := by
    change ((B/(v*Column.h) : ℚ) : ℝ) = _
    push_cast
    rfl
  have hc : Sites.zc ≤ z ↔ 1-(theta:ℝ) ≤ (z:ℝ) := by
    change 1-theta ≤ z ↔ _
    exact_mod_cast Iff.rfl
  unfold Sites.A₀ Sites.posPart pathPrice
  rw [hmin]
  by_cases hz : Sites.zc ≤ z
  · rw [ite_eq_left hz,ite_eq_left (hc.mp hz)]
    push_cast
    rw [hω]
    change 2 + ((rho:ℝ)+B-z)/v + 2*(d:ℝ)*(1+z) - _*min (Column.h:ℝ) (max 0 (1-z-theta)) +
      (1-(chi:ℝ))*B/v = _
    ring
  · rw [ite_eq_right hz,ite_eq_right (mt hc.mpr hz)]
    push_cast
    rw [hω]
    change 2 + ((rho:ℝ)+B-z)/v + 2*(d:ℝ)*(1+z) - _*min (Column.h:ℝ) (max 0 (1-z-theta)) + 0 = _
    ring

theorem site_balance_cast (z E : ℚ) :
    (Sites.D z E : ℝ) = scAllow z E := by
  have hA : Sites.Aτ = Column.A := by decide +kernel
  have hfee : (Sites.LN:ℝ) = PairBudget.fee := by
    change (((Column.P-3.74)*hp*ds : ℚ) : ℝ) = _
    unfold PairBudget.fee PairBudget.M
    push_cast
    ring
  have hw : (Sites.ωb:ℝ) = (rho:ℝ)/v := by
    change ((rho/v:ℚ):ℝ) = _
    push_cast
    rfl
  have hscore : ((Sites.w z - Sites.ds*E/2:ℚ):ℝ) = scScore z E := by
    change (((1+Column.u)*z-ds*(1+2*z)-ds*E/2:ℚ):ℝ) = _
    unfold scScore
    push_cast
    rfl
  have hp' : Sites.ds*E/2 - Sites.w z = -(Sites.w z - Sites.ds*E/2) := by ring
  rw [Sites.D,hp',hA]
  simp only [Sites.posPart,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_max,
    Rat.cast_min,Rat.cast_neg,Rat.cast_zero,Rat.cast_one,site_path_cast,hfee,hw] at *
  rw [hscore, max_comm 0 (scScore z E),max_comm 0 (-scScore z E),
    show ((24.55:ℚ):ℝ) = 24.55 by norm_num]
  exact rfl

end Reservations.Assembly
