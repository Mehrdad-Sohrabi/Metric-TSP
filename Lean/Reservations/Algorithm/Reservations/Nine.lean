import Reservations.Two

/-!
# The nine-position inequality on the complete region hierarchy

The first seven positions earn both reservations on a multiple crossing,
and one on a unique crossing. The last two positions supply the second
reservation in the latter case. Region maxima may be selected separately.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1300000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D S R : Finset (Shore n)} {C : Shore n → Finset (Shore n)}
    {P U : Shore n}

structure Bid (G : Edges n) (W : Finset (Label n)) (P U : Shore n) (c x : Vec n) where
  s : ℝ
  ρ : ℝ
  k : ℕ
  t : Panel G W P U c s ρ k
  base : 0 ≤ s
  extra : 0 ≤ ρ
  valid : 0 ≤ Panel.weight x P U

namespace Bid
open Panel
variable (d : Bid G W P U c x)

def nine := 2 * max 0 (d.s * (weight x P U - 2*d.ρ*d.k))

def pair := if d.t.L.card = 1 then d.s * weight x P U else 0

theorem pair_edge (pos : d.pair ≠ 0) :
    ∃ e, (unitMove e).Sound G P U ∧ d.pair ≤ c e * weight x P U := by
  obtain ⟨e,he⟩ := d.t.positive
  unfold pair at pos ⊢
  split_ifs at pos ⊢ with h
  · exact ⟨e,unitSound d.t h he,mul_le_mul_of_nonneg_right (d.t.floor _ he) d.valid⟩
  · contradiction

theorem first_seven {V : Position → Prop} (hv : Run.enough 0 V) :
    Offer G W P U c x V (d.nine - d.pair) 0 := by
  obtain ⟨p,q,hpq,hp,hq⟩ := hv.1 rfl
  have hz := mul_nonneg d.base d.valid
  have none := Offer.zero (W := W) (U := U) (c := c) (x := x) (V := V)
    d.t.positive.choose d.t.base
  by_cases hu : d.t.L.card = 1
  · refine (d.t.unit_base hu d.valid hp).mono ?_
    have hk : (d.k : ℝ) = 0 := by exact_mod_cast (d.t.unit hu).2
    have hcap : 0 ≤ d.t.cap := le_min d.t.premium_nonneg (mul_nonneg d.base d.extra)
    rw [nine,pair,ite_eq_left hu,hk,mul_zero,sub_zero,max_eq_right hz]
    linarith only [mul_nonneg hcap d.valid]
  · have hm : 1 < d.t.L.card := by have := card_pos.mpr d.t.positive; omega
    rw [nine,pair,ite_eq_right hu,sub_zero]
    rcases le_total (d.s * (weight x P U - 2*d.ρ*d.k)) 0 with h|h
    · rwa [max_eq_left h,mul_zero]
    · rw [max_eq_right h]
      refine (d.t.multi_double hm d.valid hpq hp hq).mono ?_
      linarith only [d.t.premium_nonneg]

end Bid

/-- A regional target is allowed to be any lower bound on the largest
proposal, with zero included among the options. -/
def Earnable9 (G : Edges n) (W : Finset (Label n)) (P : Shore n) (C : Finset (Shore n))
    (c x : Vec n) (z : ℝ) : Prop :=
  z ≤ 0 ∨ ∃ U ∈ C, ∃ d : Bid G W P U c x, z ≤ d.nine

theorem split_nine {z : ℝ} {B : Finset (Shore n)}
    (h : Earnable9 G W P B c x z) :
    ∃ g y : ℝ, z ≤ g + y ∧
      (g = 0 ∨ ∃ U ∈ B, ∀ V, Run.enough 0 V → Offer G W P U c x V g 0) ∧
      (y ≠ 0 → ∃ U ∈ B, ∃ e, (unitMove e).Sound G P U ∧ y ≤ c e * Panel.weight x P U) := by
  rcases h with h|⟨U,hu,d,hd⟩
  · exact ⟨0,0,by simpa using h,.inl rfl,fun h => (h rfl).elim⟩
  · exact ⟨d.nine-d.pair,d.pair,by linarith only [hd],
      .inr ⟨U,hu,fun _ hv => d.first_seven hv⟩,fun hp => ⟨U,hu,d.pair_edge hp⟩⟩

theorem nine_tour (sites : Sites G W D C) (z : Shore n → ℝ)
    (regional : ∀ P ∈ D, Earnable9 G W P (C P) c x (z P))
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 - (∑ P ∈ D, z P) / 9) := by
  choose! g y bound play more using fun P hp => split_nine (regional P hp)
  let φ := fun R : Finset (Shore n) => fun M : Edges n => if M = 0 then ∑ P ∈ R, g P else 0
  have step : Advance G W D C c x φ := by
    intro R sub P hp _ M V hv
    by_cases h : M = 0
    · subst M
      rcases play P (sub hp) with hz|⟨U,hu,hpay⟩
      · exact .inl (by simp only [φ,ite_true]; rw [← add_sum_erase _ _ hp,hz,zero_add])
      · have ok := hv U hu
        have h0 : count (0 : Edges n) (outer P U) = 0 := rfl
        rw [h0] at ok
        refine .inr ⟨U,hu,g P,0,hpay _ ok,?_⟩
        simp only [φ,add_zero,ite_true]
        exact (add_sum_erase _ g hp).symm.le
    · exact .inl (by simp [φ,h])
  have first := seven_tour sites (φ := φ) (by simp [φ]) step hn hc hx hg hl
  simp only [φ,ite_true] at first
  let E := D.filter fun P => y P ≠ 0
  have sub : E ⊆ D := filter_subset _ _
  have aux (P) (hp : P ∈ E) := more P (sub hp) (mem_filter.mp hp).2
  let _ : Inhabited (Fin n) := ⟨⟨0,by omega⟩⟩
  choose! U hu a sound price using aux
  have second := two_tour (sites.hier sub hu)
    (fun P hp => sites.sole P (sub hp) _ (hu P hp)) sound price hn hc hx hg hl
  have eq : ∑ P ∈ E, y P = ∑ P ∈ D, y P :=
    sum_subset sub (fun P hp he => by_contra fun hn => he (mem_filter.mpr ⟨hp,hn⟩))
  rw [eq] at second
  have total := sum_le_sum bound
  rw [sum_add_distrib] at total
  rcases le_total ((∑ P ∈ D, z P) / 9) ((∑ P ∈ D, g P) / 7) with h|h
  · exact first.mono (sub_le_sub_left h _)
  · exact second.mono (by linarith only [total,h])

end Reservations.Exterior.Exchange
