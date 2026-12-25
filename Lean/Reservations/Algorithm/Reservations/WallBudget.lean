import Reservations.WallAnchor

/-! The advance bound for rules (i) and (iii). The cheapest direction
supplies one endpoint of each purchase. Its excess over the base
is funded by the unspent mass, since the total mass covers twice
the purchase volume. All other endpoints consume at most their own
available masses. The signature agrees with TwoChain.rule_iii_wall
except that a cut up to four is allowed. -/
noncomputable section
namespace Reservations.WallCharge
open Finset TSPGap Admissible
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 6800
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D : Finset (Fin n)} {r : Fin n}

section Cost
variable {ι C : Type} [Fintype ι] [Fintype C] [DecidableEq C]
  (aux : ι → ι → C) (a : ι) (h t : ι → ℝ)

def buy (c : C) : ℝ :=
  ∑ j, ((if aux j a = c then h j else 0) + (if aux a j = c then t j else 0))

theorem buy_sum (f : C → ℝ) :
    ∑ c, f c * buy aux a h t c = ∑ j, (f (aux j a) * h j + f (aux a j) * t j) := by
  unfold buy
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_add,mul_ite,sum_add_distrib]

theorem cheapest (m : ι → ℝ) (cost : C → ℝ) (base : ℝ) (ex : ι → ℝ)
    (hb : 0 ≤ base) (hex : ∀ j, 0 ≤ ex j)
    (hw : ∀ j k, j ≠ k → cost (aux j k) ≤ base + ex j + ex k) (e : ℝ)
    (small : ∀ j, ex a ≤ ex j) (hn : 0 ≤ h) (tn : 0 ≤ t) (ha : h a = 0) (ta : t a = 0)
    (cap : h + t ≤ m) (vol : (∑ j, h j) + (∑ j, t j) ≤ e / 2) (big : e ≤ ∑ j, m j) :
    ∑ c, cost c * buy aux a h t c ≤ base * (e / 2) + ∑ j, ex j * m j := by
  rw [buy_sum]
  calc
    _ ≤ ∑ j, ((base + 2 * ex a) * (h j + t j) + (ex j - ex a) * m j) := by
      refine sum_le_sum fun j _ => ?_
      have bound : cost (aux j a) * h j + cost (aux a j) * t j ≤
          (base + ex j + ex a) * h j + (base + ex a + ex j) * t j := by
        by_cases same : j = a
        · simp [same,ha,ta]
        exact add_le_add (mul_le_mul_of_nonneg_right (hw j a same) (hn j))
          (mul_le_mul_of_nonneg_right (hw a j (Ne.symm same)) (tn j))
      refine bound.trans ?_
      have fee := mul_le_mul_of_nonneg_left (show h j + t j ≤ m j from cap j)
        (sub_nonneg.mpr (small j))
      linarith only [fee]
    _ = (base + 2 * ex a) * ((∑ j, h j) + (∑ j, t j)) +
          ((∑ j, ex j * m j) - ex a * ∑ j, m j) := by
      simp only [sum_add_distrib,sub_mul,sum_sub_distrib,← mul_sum]
    _ ≤ _ := by
      have q := mul_le_mul_of_nonneg_left vol
        (add_nonneg hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hex a)))
      have f := mul_le_mul_of_nonneg_left big (hex a)
      linarith only [q,f]

end Cost

theorem advance (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 4)
    (hD2 : 2 ≤ cutSum x D)
    (F : Finset (Finset (Fin n))) (hF : ∀ I ∈ F, Side x D r I)
    {ι : Type} [Fintype ι] [DecidableEq ι] (mass : ι → ℝ) (mnn : ∀ j, 0 ≤ mass j)
    (A : ι → Finset (Fin n)) (Ane : ∀ j, (A j).Nonempty)
    (split : ∀ I ∈ F, ∀ j, A j ⊆ I ∨ A j ⊆ (D ∪ I)ᶜ)
    (nowit : ∀ I ∈ F,
      missing x D I ≤ ∑ j ∈ univ.filter (fun j => A j ⊆ I), mass j ∧
      ((cutSum x D - 2) - (cutSum x I - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ (D ∪ I)ᶜ), mass j)
    (big : cutSum x D - 2 ≤ ∑ j, mass j)
    {C : Type} [Fintype C] [DecidableEq C] (aux : ι → ι → C) (cost : C → ℝ) (base : ℝ)
    (ex : ι → ℝ) (hb : 0 ≤ base) (hex : ∀ j, 0 ≤ ex j)
    (hw : ∀ j k, j ≠ k → cost (aux j k) ≤ base + ex j + ex k)
    (f : Finset (Fin n) → C → ℝ) (hf : ∀ I c, 0 ≤ f I c)
    (enters : ∀ I ∈ F, ∀ j k, A j ⊆ I → A k ⊆ (D ∪ I)ᶜ → f I (aux j k) = 1) :
    ∃ v : C → ℝ, 0 ≤ v ∧ (∀ I ∈ F, missing x D I ≤ ∑ c, f I c * v c) ∧
      ∑ c, cost c * v c ≤ base * ((cutSum x D - 2) / 2) + ∑ j, ex j * mass j := by
  rcases isEmpty_or_nonempty ι with hι|hι
  · refine ⟨0,le_rfl,fun I hI => ?_,?_⟩
    · have h := (nowit I hI).1
      rw [univ_eq_empty,filter_empty,sum_empty] at h
      simpa using h
    simp only [Pi.zero_apply,mul_zero,sum_const_zero]
    exact add_nonneg (mul_nonneg hb (by linarith)) (sum_nonneg fun j _ => mul_nonneg (hex j) (mnn j))
  have lo : D.Nonempty := by
    by_contra no
    have z : cutSum x D = 0 := by
      rw [cutSum_eq_pairSum,not_nonempty_iff_eq_empty.mp no]
      simp [pairSum]
    linarith only [hD2,z]
  obtain ⟨a,_,cheap⟩ := univ.exists_min_image ex (univ_nonempty : (univ : Finset ι).Nonempty)
  choose p hp using Ane
  have inside (I) (hi : I ∈ F) (j) (hit : p j ∈ I) : A j ⊆ I :=
    (split I hi j).resolve_right fun out => mem_compl.mp (out (hp j)) (mem_union_right _ hit)
  have outside (I) (hi : I ∈ F) (j) (miss : p j ∉ I) : A j ⊆ (D ∪ I)ᶜ :=
    (split I hi j).resolve_left fun sub => miss (sub (hp j))
  have safe : ∀ I ∈ F, missing x D I ≤ weight p mass I ∧
      ((cutSum x D - 2) - (cutSum x I - 2)) / 2 ≤ weight p mass (D ∪ I)ᶜ := by
    intro I hi
    have le (U : Finset (Fin n)) : (∑ j ∈ univ.filter (fun j => A j ⊆ U), mass j) ≤
        weight p mass U := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => mnn j)
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2 (hp j)⟩
    exact ⟨(nowit I hi).1.trans (le _),(nowit I hi).2.trans (le _)⟩
  obtain ⟨h,t,hn,tn,cap,ha,ta,vol,H,T⟩ := anchored p F hx hr lo hD hF mass mnn a safe
  refine ⟨buy aux a h t,?_,?_,cheapest aux a h t mass cost base ex hb hex hw _
    (fun j => cheap j (mem_univ _)) hn tn ha ta cap vol big⟩
  · intro c
    exact sum_nonneg fun j _ => add_nonneg
      (ite_nonneg (hn j) le_rfl) (ite_nonneg (tn j) le_rfl)
  intro I hi
  rw [buy_sum]
  have pos (j : ι) : 0 ≤ f I (aux j a) * h j ∧ 0 ≤ f I (aux a j) * t j :=
    ⟨mul_nonneg (hf _ _) (hn j),mul_nonneg (hf _ _) (tn j)⟩
  by_cases hit : p a ∈ I
  · refine (T I hi hit).trans ?_
    unfold weight
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j _ _ => add_nonneg (pos j).1 (pos j).2))
    intro j hj
    have miss : p j ∉ I := fun m => mem_compl.mp (mem_filter.mp hj).2 (mem_union_right _ m)
    have paid := enters I hi a j (inside I hi _ hit) (outside I hi _ miss)
    rw [paid,one_mul]
    exact le_add_of_nonneg_left (pos j).1
  refine (H I hi hit).trans ?_
  unfold weight
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => add_nonneg (pos j).1 (pos j).2))
  intro j hj
  have paid := enters I hi j a (inside I hi _ (mem_filter.mp hj).2) (outside I hi _ hit)
  rw [paid,one_mul]
  exact le_add_of_nonneg_right (pos j).2

end Reservations.WallCharge
#print axioms Reservations.WallCharge.advance
