import Reservations.Purchase
import Reservations.Constants

/-!
# Initial wall coverage and completion prices in §8

The cut bound uses actual subtour coordinates. The cheapest-label estimate
allows distinct portions on the same label with total mass at most its LP
value. Membership in the appropriate price interval is needed only at
labels carrying a nonzero common portion.
-/
noncomputable section
namespace Reservations.Completion
open TSPGap Finset Column
set_option maxHeartbeats 1600000
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {W D : Finset (Fin n)}

theorem incoming (x : Sym2 (Fin n) → ℝ) (hd : Disjoint W D) :
    pairSum x W (W ∪ D)ᶜ = (cutSum x W + cutSum x (W ∪ D) - cutSum x D)/2 := by
  have h : Wᶜ = D ∪ (W ∪ D)ᶜ := by
    ext i
    have h' : i ∈ W → i ∉ D := fun h => disjoint_left.mp hd h
    simp only [mem_compl,mem_union]
    tauto
  have hs : Disjoint D (W ∪ D)ᶜ :=
    disjoint_left.mpr fun i hi he => mem_compl.mp he (mem_union_right _ hi)
  have eq := cutSum_eq_pairSum x W
  rw [h, pairSum_union_right x W hs] at eq
  linarith only [eq,cutSum_add_cutSum_of_disjoint x hd]

theorem ordinary_wall (hx : x ∈ subtourLP n) (hd : Disjoint W D)
    (hw : W.Nonempty) (hu : W ∪ D ≠ univ)
    {η : ℝ} (lt : η < 2) (bound : cutSum x D ≤ 2+η) :
    1 ≤ (1 - η/2)⁻¹ * pairSum x W (W ∪ D)ᶜ := by
  have hW : W ≠ univ := fun h => hu (by simp [h])
  rw [incoming x hd,inv_mul_eq_div]
  apply (le_div_iff₀ (by linarith : 0 < 1 - η/2)).mpr
  linarith only [bound,hx.2.2 W hw hW,hx.2.2 _ (hw.mono subset_union_left) hu]

theorem deficit (hx : x ∈ subtourLP n) (hd : Disjoint W D)
    (hw : W.Nonempty) (hu : W ∪ D ≠ univ) :
    1 - pairSum x W (W ∪ D)ᶜ ≤ (cutSum x D-2)/2 := by
  have hW : W ≠ univ := fun h => hu (by simp [h])
  rw [incoming x hd]
  linarith only [hx.2.2 W hw hW,hx.2.2 _ (hw.mono subset_union_left) hu]

/-- A special-wall deficit forces both opposite sides to send strictly
more than one unit to the wall. -/
theorem both_sides (hx : x ∈ subtourLP n) (hd : Disjoint W D)
    (hw : W.Nonempty) (hu : W ∪ D ≠ univ)
    (short : pairSum x W (W ∪ D)ᶜ < 1) :
    1 < pairSum x W D ∧ 1 < pairSum x (W ∪ D)ᶜ D := by
  have hW : W ≠ univ := fun h => hu (by simp [h])
  have h₁ := hx.2.2 W hw hW
  have h₂ := hx.2.2 _ (hw.mono subset_union_left) hu
  have eq := incoming x hd
  have he := cutSum_eq_pairSum x (W ∪ D)ᶜ
  rw [cutSum_compl,compl_compl,pairSum_union_right x _ hd,pairSum_comm x _ W] at he
  constructor <;> linarith only [h₁,h₂,eq,he,short,cutSum_add_cutSum_of_disjoint x hd]

variable {I E : Type} [Fintype I] [Fintype E]

def missing (s m : I → ℝ) := ∑ i, s i * (1 - m i)

def fixedLoss (s m π : I → ℝ) (z c scale : E → ℝ) (common : I → E → ℝ) :=
    (∑ i, s i*(1-m i)*((rho:ℝ)-π i)) +
    ∑ e, (z e - ∑ i, common i e)*(c e-scale e)

omit [Fintype I] in
theorem local_average (s m π cheap : ℝ) (a c scale : E → ℝ)
    (hc : cheap = s + s*π) (hm : m = ∑ e, a e)
    (ha : ∀ e, 0 ≤ a e) (ok : ∀ e, 0 < a e → scale e = s ∧ cheap ≤ c e) :
    cheap ≤ s + (∑ e, a e*(c e-scale e)) + s*(1-m)*π := by
  have h : m*(cheap-s) ≤ ∑ e, a e*(c e-scale e) := by
    rw [hm,sum_mul]
    refine sum_le_sum fun e _ => ?_
    rcases (ha e).eq_or_lt with h|h
    · simp [← h]
    · obtain ⟨hs,he⟩ := ok e h
      rw [hs]
      exact mul_le_mul_of_nonneg_left (sub_le_sub he (le_refl s)) h.le
  rw [hc] at h ⊢
  linarith

theorem cheapest_total (s m π cheap : I → ℝ) (z c scale : E → ℝ)
    (common : I → E → ℝ)
    (hc : ∀ i, cheap i = s i + s i*π i)
    (hm : ∀ i, m i = ∑ e, common i e)
    (ha : ∀ i e, 0 ≤ common i e)
    (ok : ∀ i e, 0 < common i e → scale e = s i ∧ cheap i ≤ c e)
    {gap : ℝ} (tree : (∑ i, s i) = (∑ e, z e * scale e) - gap)
    (unit : ∑ e, z e * c e = 1) :
    (∑ i, cheap i) ≤ 1 - gap + (rho:ℝ)*missing s m - fixedLoss s m π z c scale common := by
  have lower := sum_le_sum (s := univ) (fun i _ =>
    local_average (s i) (m i) (π i) (cheap i) (common i) c scale (hc i) (hm i) (ha i) (ok i))
  simp only [sum_add_distrib] at lower
  have exchange : (∑ e, (∑ i, common i e)*(c e-scale e)) =
      ∑ i, ∑ e, common i e*(c e-scale e) := by
    simp only [sum_mul]
    exact sum_comm
  have rest : (∑ e, (z e-∑ i, common i e)*(c e-scale e)) =
      1 - (∑ e, z e*scale e) - ∑ i, ∑ e, common i e*(c e-scale e) := by
    simp only [sub_mul,sum_sub_distrib,exchange]
    simp only [mul_sub,sum_sub_distrib,unit]
  have prem : (∑ i, s i*(1-m i)*((rho:ℝ)-π i)) =
      (rho:ℝ)*missing s m - ∑ i, s i*(1-m i)*π i := by
    unfold missing
    rw [mul_comm, sum_mul]
    simp only [mul_sub,sum_sub_distrib]
  unfold fixedLoss
  rw [prem,rest]
  linarith only [tree,lower]

theorem constants :
    0 ≤ (b:ℝ) ∧ 0 ≤ (J:ℝ) ∧
    2*(J:ℝ)+(b:ℝ)*rho = t ∧ 2*(p:ℝ)+b = 2-p ∧ (t:ℝ)*gamma = J := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast positive.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast (by decide +kernel : 0 ≤ b)
  · exact_mod_cast (by decide +kernel : 0 ≤ J)
  · exact_mod_cast (by decide +kernel : 2*J+b*rho = t)
  · exact_mod_cast (by decide +kernel : 2*p+b = 2-p)
  · rw [gamma,Rat.cast_div,mul_div_cancel₀ _ ht.ne']

def offerLimit (Λ gap fix F clear loss restored special A I : ℝ) :=
  2-(p:ℝ) + 2*(p:ℝ)*(Λ-1) - (b:ℝ)*(gap+fix) +
    (t:ℝ)*(F+(gamma:ℝ)*(clear+loss+restored+special-A-I))

theorem assemble {Λ gap fix F clear loss restored special A I M var : ℝ}
    (hc : M ≤ 1-gap+(rho:ℝ)*F-fix)
    (hv : var ≤ 2*(p:ℝ)*Λ+(J:ℝ)*(2*F+clear+loss-A-I)+(J:ℝ)*(restored+special)) :
    var+(b:ℝ)*M ≤ offerLimit Λ gap fix F clear loss restored special A I := by
  obtain ⟨hb,_,ht,hp,hj⟩ := constants
  unfold offerLimit
  have h := mul_le_mul_of_nonneg_left hc hb
  linear_combination hv + h + F*ht + hp + (clear+loss+restored+special-A-I)*(-hj)

end Reservations.Completion
