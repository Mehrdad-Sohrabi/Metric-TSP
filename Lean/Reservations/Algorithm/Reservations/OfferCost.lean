import Reservations.Offers

/-!
# Cost of the seven-position and nine-position actions

All values are in the original price units, before the division by
seven or nine. The multiple-crossing estimate accepts any lower bound
on the total original premium, including rounded, capped premiums.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 900000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {P U : Shore n}
    {c x : Vec n} {s ρ : ℝ} {k : ℕ} {V : Position → Prop}

namespace Panel

variable (t : Panel G W P U c s ρ k)

def premium := ∑ e ∈ t.L, (c e - s)

def cap := min t.premium (s*ρ)

def weight (x : Vec n) (P U : Shore n) := 1 - pairSum x U Pᶜ

theorem premium_nonneg : 0 ≤ t.premium :=
  sum_nonneg fun _ he => sub_nonneg.mpr (t.floor _ he)

theorem premium_eq : t.premium = cost c t.L.val - (t.L.card : ℝ)*s := by
  rw [premium,sum_sub_distrib,sum_const,nsmul_eq_mul,cost,← sum_eq_multiset_sum]

theorem unit_cost (hu : t.L.card = 1) {e : Label n} (he : e ∈ t.L) :
    c e = s + t.premium ∧ cost c t.L.val = c e := by
  obtain ⟨f,hf⟩ := card_eq_one.mp hu
  rw [hf,mem_singleton] at he
  subst f
  simp [premium,hf,cost]

theorem paid_hold (e : Label n) :
    c e * weight x P U + (t.premium - (c e - s)) - s*ρ*k ≤
      (t.move (.hold e)).gain c x P U := by
  have hc : cost c ({e} : Edges n) = c e := by simp [cost]
  rw [premium_eq,weight]
  simp only [Move.gain,Move.held,move,ite_true,cost_add,hc]
  linarith only [t.price]

theorem paid_keep (e : Label n) :
    t.premium - (c e - s) - s*ρ*k ≤ (t.move (.keep e)).gain c x P U := by
  have hc : cost c ({e} : Edges n) = c e := by simp [cost]
  rw [premium_eq]
  simp only [Move.gain,Move.held,move,Bool.false_eq_true,ite_false,add_zero,cost_add,hc]
  linarith only [t.price]

theorem paid_swap (e : Label n) :
    t.premium - (c e - s) - s*ρ*k ≤ (t.move (.swap e)).gain c x P U :=
  t.paid_keep e

theorem unit_base (hu : t.L.card = 1) (hw : 0 ≤ weight x P U)
    {p : Position} (hp : V p) :
    Offer G W P U c x V ((s + t.cap) * weight x P U) 0 := by
  obtain ⟨e,he⟩ := t.positive
  have hf := t.paid_hold (x := x) e
  have hk := (t.unit hu).2
  subst k
  simp only [Nat.cast_zero,mul_zero] at hf
  refine (t.point_offer he hu hp).mono ?_
  have hc := (t.unit_cost hu he).1
  have hl : s + t.cap ≤ c e := by rw [hc]; exact add_le_add_right (min_le_left _ _) _
  apply le_trans (mul_le_mul_of_nonneg_right hl hw)
  linarith only [hf,hc]

theorem unit_substitution (hu : t.L.card = 1) (hw : 0 ≤ weight x P U)
    {p q : Position} (hpq : p ≠ q) (hp : V p) (hq : V q)
    {g : Label n} (hg : g ∈ inner P U) :
    Offer G W P U c x V
      ((s + t.cap)*weight x P U + (s*weight x P U + t.cap - (c g - s))) {g} := by
  obtain ⟨e,he⟩ := t.positive
  have h := t.four_offer (x := x) he he hpq hp (.hold e) (.swap g) he hg
    rfl rfl (by simp) (by simp) (fun _ => hq) rfl
  rw [show (Play.hold e).fresh + (Play.swap g).fresh = {g} by simp [Play.fresh]] at h
  refine h.mono ?_
  have hf := t.paid_hold (x := x) e
  have hr := t.paid_keep (x := x) e
  have hs := t.paid_swap (x := x) g
  have hk := (t.unit hu).2
  subst k
  simp only [Nat.cast_zero,mul_zero] at hf hr hs
  have hc := (t.unit_cost hu he).1
  have hle : t.cap ≤ t.premium := min_le_left _ _
  have hl : s + t.cap ≤ c e := by rw [hc]; exact add_le_add_right hle _
  linarith only [hf,hr,hs,hc,hle,mul_le_mul_of_nonneg_right hl hw,
    mul_le_mul_of_nonneg_right (t.floor e he) hw]

theorem two_cheap (hm : 1 < t.L.card) :
    ∃ e ∈ t.L, ∃ f ∈ t.L, f ≠ e ∧
      (c e - s) + (c f - s) ≤ t.premium ∧ 2 * (c e - s) ≤ t.premium := by
  obtain ⟨e,he,hmin⟩ := exists_min_image t.L c t.positive
  have hc : (t.L.erase e).Nonempty := card_pos.mp (by rw [card_erase_of_mem he]; omega)
  obtain ⟨f,hf⟩ := hc
  obtain ⟨hne,hf⟩ := mem_erase.mp hf
  have sub : ({e,f} : Finset _) ⊆ t.L := insert_subset he (singleton_subset_iff.mpr hf)
  have h := sum_le_sum_of_subset_of_nonneg sub (f := fun e => c e-s)
    (fun e he _ => sub_nonneg.mpr (t.floor e he))
  rw [sum_pair hne.symm] at h
  exact ⟨e,he,f,hf,hne,h,by unfold premium; linarith only [h,hmin f hf]⟩

theorem multi_double (hm : 1 < t.L.card) (hw : 0 ≤ weight x P U)
    {p q : Position} (hpq : p ≠ q) (hp : V p) (hq : V q) :
    Offer G W P U c x V
      (2*s*weight x P U - 4*s*ρ*k + 2*t.premium) 0 := by
  obtain ⟨e,he,f,hf,hne,hs,h2⟩ := t.two_cheap hm
  have h := t.four_offer (x := x) he he hpq hp (.hold e) (.keep f) he hf
    rfl rfl (by simp) (fun h => hne (Play.keep.inj h)) (fun _ => hq) rfl
  rw [show (Play.hold e).fresh + (Play.keep f).fresh = 0 by simp [Play.fresh]] at h
  refine h.mono ?_
  linarith only [t.paid_hold (x := x) e,t.paid_keep (x := x) e,t.paid_keep (x := x) f,
    mul_le_mul_of_nonneg_right (t.floor _ he) hw,hs,h2]

theorem multi_substitution (hm : 1 < t.L.card) (hw : 0 ≤ weight x P U)
    {p : Position} (hp : V p) {g : Label n} (hg : g ∈ inner P U) :
    Offer G W P U c x V (s*weight x P U - 4*s*ρ*k - (c g - s)) {g} := by
  obtain ⟨e,he,f,hf,hne,hs,h2⟩ := t.two_cheap hm
  have hex : ∃ q, p ≠ q := by cases p <;> first | exact ⟨.a,by decide⟩ | exact ⟨.b,by decide⟩
  obtain ⟨q,hpq⟩ := hex
  have h := t.four_offer (x := x) he he hpq hp (.swap g) (.keep f) hg hf
    rfl rfl (by simp) (fun h => hne (Play.keep.inj h)) (by simp [move]) rfl
  rw [show (Play.swap g).fresh + (Play.keep f).fresh = {g} by simp [Play.fresh]] at h
  refine h.mono ?_
  linarith only [t.paid_hold (x := x) e,t.paid_keep (x := x) e,t.paid_keep (x := x) f,
    t.paid_swap (x := x) g,mul_le_mul_of_nonneg_right (t.floor _ he) hw,hs,h2,t.premium_nonneg]

end Panel
end Reservations.Exterior.Exchange
