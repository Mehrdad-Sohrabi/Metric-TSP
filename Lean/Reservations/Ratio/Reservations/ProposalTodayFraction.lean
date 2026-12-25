import Reservations.ProposalTodaySettlement

/-!
# A single activation fraction for all measured widths

Only incoming credit up to the advertised target is needed. Choosing
the smallest mixing fraction that earns that credit avoids any
dependence on a witness or its two poles. Every valid witness can then
pay the cell using this same fraction.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
open scoped Classical
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000

def premium (e b : ℝ) := ∃ j : ℚ, e = (j:ℝ) ∧ (Sites.Low.coeff j:ℝ) < b

def assigned (e b : ℝ) :=
  ∃ j : ℚ, e = (j:ℝ) ∧ (Sites.Low.coeff j:ℝ) < b ∧ b = (Sites.Low.assignedCoeff j:ℝ)

def target (e b m : ℝ) :=
  if assigned e b then min m 0.845 else if premium e b then min m 0.5 else m

def omitted (e b L : ℝ) := if assigned e b then 1.26*L else 0

def room (e I : ℝ) := max 0 (I-(3+(Column.phi:ℝ))*e)

def fraction (e b m I : ℝ) := b * room e (target e b m) / room e I

variable {e b m I r u T L t F : ℝ} {j : ℚ}

theorem target_le (e b m : ℝ) : target e b m ≤ m := by
  unfold target; split_ifs <;> first | exact min_le_left _ _ | exact le_rfl

theorem target_nonneg (e b : ℝ) (hm : 0 ≤ m) : 0 ≤ target e b m := by
  unfold target; split_ifs <;> first | exact le_min hm (by norm_num) | exact hm

theorem target_of_ge {e b m : ℝ} (hm : m ≤ 0.5) : target e b m = m := by
  unfold target; split_ifs <;> first | exact min_eq_left (by linarith) | rfl

theorem omitted_nonneg (e b : ℝ) (hl : 0 ≤ L) : 0 ≤ omitted e b L := by
  rw [omitted]; split <;> first | exact mul_nonneg (by norm_num) hl | exact le_rfl

theorem room_nonneg (e m : ℝ) : 0 ≤ room e m := le_max_left _ _

theorem room_le (e : ℝ) (h : m ≤ I) : room e m ≤ room e I :=
  max_le_max le_rfl (by linarith only [h])

theorem fraction_nonneg (e m I : ℝ) (hb : 0 ≤ b) : 0 ≤ fraction e b m I :=
  div_nonneg (mul_nonneg hb (room_nonneg _ _)) (room_nonneg _ _)

theorem fraction_min (hr : 0 ≤ r) (h : b * room e (target e b m) ≤ r * room e I) :
    fraction e b m I ≤ r := by
  rcases (room_nonneg e I).eq_or_lt with hz|hp
  · rw [fraction,← hz,div_zero]
    exact hr
  exact (div_le_iff₀ hp).mpr h

theorem fraction_le (e : ℝ) (hb : 0 ≤ b) (h : m ≤ I) : fraction e b m I ≤ b :=
  fraction_min hb (mul_le_mul_of_nonneg_left (room_le e ((target_le _ _ _).trans h)) hb)

theorem fraction_eq (e b : ℝ) (h : m ≤ I) :
    fraction e b m I * room e I = b * room e (target e b m) := by
  rcases (room_nonneg e I).eq_or_lt with hz|hp
  · have ht := le_antisymm ((room_le e ((target_le e b m).trans h)).trans_eq hz.symm)
      (room_nonneg _ _)
    rw [ht,← hz,mul_zero,mul_zero]
  exact div_mul_cancel₀ _ hp.ne'

theorem fraction_paid (hc : Choice e b) (hb : 0 ≤ b)
    (h : obstruction e u T (fraction e b m I)) (hm : m ≤ I) (hi : 2*u+e ≤ I)
    (ht : 0 ≤ t) (hL : 0 ≤ L) :
    fraction e b m I * t ≤ (K:ℝ)*guaranteed e u T L t + omitted e b L := by
  have h' : obstruction e u T b := by
    obtain ⟨hn,he,hu,h₂,h₀,hl,hp⟩ := h
    exact ⟨hn,he,hu,h₂,h₀,hl,hp.trans_le (fraction_le _ hb hm)⟩
  obtain ⟨j,rfl,hj,he,above,cases⟩ := larger hc h'
  obtain ⟨_,_,hu,h₂,h₀,hl,_⟩ := h'
  have hp : (3.5:ℝ) ≤ 3+(Column.phi:ℝ) := by norm_num [Column.phi]
  have hi' : target j b m ≤ I := (target_le _ _ _).trans hm
  have finish {cost r : ℝ} (paid : Paid j u T L t b cost r)
      (credit : b * room j (target j b m) ≤ r * room j I + max 0 (target j b m-I)) :
      fraction j b m I * t ≤ (K:ℝ)*guaranteed j u T L t + cost := by
    rw [max_eq_left (sub_nonpos.mpr hi'),add_zero] at credit
    exact (mul_le_mul_of_nonneg_right (fraction_min paid.1 credit) ht).trans paid.2.2.2
  by_cases ha : assigned j b
  · have hh := ha
    obtain ⟨q,hq,_,eq⟩ := hh
    have eq' : j = q := Rat.cast_injective (α:=ℝ) hq
    subst q
    obtain ⟨r,pay,credit⟩ := assigned_receipt hj he hu h₂ h₀ hl hL ht
    rw [← eq] at pay credit
    rw [omitted,ite_eq_left ha]
    exact finish pay (credit I _ _ hi (by rw [target,ite_eq_left ha]; exact min_le_right _ _) hp)
  rcases cases with ⟨eq,he'⟩|eq
  · obtain ⟨r,pay,credit⟩ := capped_receipt hj he' hu h₂ h₀ hl L ht
    rw [← eq] at pay credit
    have pr : premium j b := ⟨j,rfl,above⟩
    rw [omitted,ite_eq_right ha]
    exact finish pay (credit I _ _ hi (by
      rw [target,ite_eq_right ha,ite_eq_left pr]; exact min_le_right _ _) (by linarith only [hp]))
  exact (ha ⟨j,rfl,above,eq⟩).elim

theorem fraction_price (hc : Choice e b) (hb : 0 ≤ b)
    (h : obstruction e u T (fraction e b m I)) (hm : m ≤ I) (hi : 2*u+e ≤ I)
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hF : F ≤ 1) :
    max 0 (fraction e b m I * (F*t) - (K:ℝ)*guaranteed e u T L t) ≤ omitted e b L :=
  max_le (omitted_nonneg e b hL) (sub_le_iff_le_add'.mpr
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht hF) (fraction_nonneg e m I hb)).trans
      (fraction_paid hc hb h hm hi ht hL)))

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.fraction_price
