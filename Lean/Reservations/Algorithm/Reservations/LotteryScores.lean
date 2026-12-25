import Reservations.Earned
import Reservations.Alternates

/-!
# Identifying the child benchmark with the physical lottery

The lottery in the exchange argument works in units of cost. The scalar
comparison divides by the positive price s of the parent region. Here
the two normalizations, the placement of the null outcome, and the
switch between one and several original crossings are verified exactly.
-/
noncomputable section
namespace Reservations.Exterior.Exchange.Lottery
open Finset TSPGap RecursiveTSP.Pricing Panel
open scoped Classical
set_option maxHeartbeats 900000

variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n} {P U : Shore n}
    (d : Lottery G W P U c x)

def σ := if d.t.L.card = 1 then d.t.cap / d.s else d.rounded / d.s

def premiumAt (e : ↥(inner P U)) := (c e.val - d.s)/d.s

structure Rounding (a : ↥(inner P U) → ℝ) : Prop where
  pos : 0 < d.s
  nn : ∀ i, 0 ≤ a i
  legal : ∀ i, 0 < d.draw.mass (.some i) →
    0 ≤ d.premiumAt i ∧ d.premiumAt i ≤ d.ρ ∧ d.premiumAt i ≤ a i + d.ρ/1000000

variable {a : ↥(inner P U) → ℝ}

def normalized (h : d.Rounding a) : Score.Draw ↥(inner P U) d.ρ where
  p e := d.draw.mass (.some e)
  t := d.premiumAt
  a := a
  positive i := d.draw.nonneg _
  atMost := by
    have hm := d.draw.normalized
    rw [Fintype.sum_option] at hm
    linarith only [hm,d.draw.nonneg .none]
  rounded := h.nn
  legal := h.legal

theorem normalize_mass (h : d.Rounding a)
    {lam : ℝ} (B : Finset (Label n)) (hx : x ∈ subtourLP n) (hl : 0 ≤ lam)
    (hlaw : d.draw = alternateLaw B hx hl P U) :
    (d.normalized h).mass = min 1 (lam*intervalMass x P U B) ∧
    ∀ e, (d.normalized h).p e ≤ lam*x e.val := by
  simp only [Score.Draw.mass,normalized,hlaw]
  exact ⟨alternateWeight_total B hx hl P U,fun e => (alternateWeight_bounds B hx hl P U e.val).2⟩

theorem normalized_bonus (h : d.Rounding a) (v : ℝ) :
    d.draw.avg (d.bonus (d.s*v)) = d.s * (d.normalized h).bonus v := by
  rw [Law.avg,Fintype.sum_option]
  simp only [bonus,mul_zero,zero_add,Score.Draw.bonus,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  change d.draw.mass (.some e) * max 0 (d.s*v-(c e.val-d.s)) =
    d.s*(d.draw.mass (.some e)*max 0 (v - ((c e.val-d.s)/d.s)))
  rw [mul_left_comm d.s (d.draw.mass _),mul_max_of_nonneg _ _ h.pos.le,mul_zero,
    mul_sub,mul_div_cancel₀ _ h.pos.ne']

theorem normalized_nine : d.toBid.nine = 9*d.s*Score.z9 (weight x P U) d.ρ d.k := by
  have h (z : ℝ) : max 0 (d.s*z) = d.s * max 0 z := by rw [mul_max_of_nonneg _ _ d.base,mul_zero]
  rw [Bid.nine,Score.z9,h]
  ring

theorem normalized_A (h : d.Rounding a) :
    d.A = d.s * (d.normalized h).A (weight x P U) d.σ d.t.L.card d.k := by
  rw [A, Score.Draw.A]
  unfold initial
  by_cases hi : d.t.L.card = 1
  · have hs : d.s * (weight x P U+d.σ) = d.s*weight x P U + d.t.cap := by
      rw [σ,ite_eq_left hi,mul_add,mul_div_cancel₀ _ h.pos.ne']
    simp only [hi,ite_true]
    rw [d.draw.avg_add (fun _ => d.unitValue) (d.bonus _),d.draw.avg_const,← hs,
      d.normalized_bonus h,σ,ite_eq_left hi,unitValue]
    have hp := h.pos
    field_simp
  · simp only [ite_eq_right hi,σ,Law.avg_const]
    rw [mul_max_of_nonneg _ _ h.pos.le,mul_zero]
    congr 1
    have hp := h.pos
    field_simp

theorem normalized_B (h : d.Rounding a) :
    d.B = d.s * (d.normalized h).B (weight x P U) d.σ d.t.L.card d.k := by
  rw [B,Score.Draw.B]
  unfold reduced
  by_cases hi : d.t.L.card = 1
  · simp only [hi,ite_true,Law.avg_const,unitValue,σ]
    have hp := h.pos
    field_simp
  · simp only [ite_eq_right hi]
    rw [← d.normalized_bonus h,show d.s*(weight x P U - 4*d.ρ*d.k) =
      d.s*weight x P U - 4*d.s*d.ρ*d.k by ring]

theorem sigma_bounds (hs : 0 < d.s) :
    0 ≤ d.σ ∧ (d.t.L.card = 1 → d.σ ≤ d.ρ) := by
  unfold σ
  constructor
  · split
    · exact div_nonneg (le_min d.t.premium_nonneg (mul_nonneg d.base d.extra)) hs.le
    · exact div_nonneg d.lower hs.le
  · intro h
    rw [ite_eq_left h,div_le_iff₀ hs,mul_comm d.ρ]
    exact min_le_right _ _

def missingMass (x : Vec n) (P U : Shore n) (B : Finset (Label n)) :=
  ∑ e ∈ inner P U, if e ∈ B then 0 else x e

theorem missing_nn (B : Finset (Label n)) (hx : x ∈ subtourLP n) :
    0 ≤ missingMass x P U B :=
  sum_nonneg fun e _ => ite_nonneg le_rfl (hx.1 e)

theorem mass_identity (B : Finset (Label n)) (hu : U ⊆ P) :
    intervalMass x P U B + missingMass x P U B =
      cutSum x U - pairSum x U Pᶜ := by
  have hs : intervalMass x P U B + missingMass x P U B = ∑ e ∈ inner P U, x e := by
    rw [intervalMass,missingMass,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ B <;> simp [h]
  rw [hs,← outer_weight x hu,outer_eq hu]
  have hd : Disjoint (inner P U) (cutEdges U \ internalEdges P) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2
  have he : inner P U ∪ (cutEdges U \ internalEdges P) = cutEdges U := by
    ext e
    simp only [inner,mem_union,mem_inter,mem_sdiff]
    tauto
  rw [eq_sub_iff_add_eq,← sum_union hd,he]
  rfl

theorem alpha_mass (h : d.Rounding a) {lam : ℝ} (B : Finset (Label n))
    (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (hu : U ⊆ P)
    (ne : U.Nonempty) (proper : U ≠ univ)
    (hlaw : d.draw = alternateLaw B hx hl P U) :
    min 1 (lam * (1+weight x P U)) ≤ (d.normalized h).mass + lam * missingMass x P U B := by
  rw [(d.normalize_mass h B hx hl hlaw).1]
  apply le_trans _ (le_of_eq (min_add_add_right _ _ _))
  rw [le_min_iff]
  constructor
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hl (missing_nn B hx)))
  · refine (min_le_right _ _).trans ?_
    rw [← mul_add,mass_identity B hu]
    apply mul_le_mul_of_nonneg_left _ hl
    unfold weight
    linarith only [hx.2.2 U ne proper]

/-- Recovering an alternate crossing in the original cost units,
    with no mass assumption beyond a feasible LP and the given label law. -/
theorem recover_draw (h : d.Rounding a) {lam : ℝ} (B : Finset (Label n))
    (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (hl' : lam ≤ 0.62) (hu : U ⊆ P)
    (ne : U.Nonempty) (proper : U ≠ univ)
    (hlaw : d.draw = alternateLaw B hx hl P U)
    {u v t H J ψ : ℝ} (hu0 : 0 ≤ u) (ht : Score.Tails u v t H J ψ) (ht1 : t ≤ 1)
    (hw : d.ρ/1000000 ≤ weight x P U) :
    let w := weight x P U
    let α := min 1 (lam*(1+w))
    let Δ := lam * missingMass x P U B
    (t ≤ 0 ∨ (d.ρ ≤ w ∧ t*w ≤ α*(w-d.ρ))) →
    d.s*(7*Score.z7 w d.ρ α u v d.k + u*(lam*d.σ-(d.normalized h).expense)) ≤
      Score.earned d.A d.B H J + d.s*Δ*(w+d.ρ)*ψ := by
  intro w α Δ htc
  have hw1 : weight x P U ≤ 1 := sub_le_self _ (pairSum_nonneg hx.1 U Pᶜ)
  have ha : lam ≤ α := le_min (by linarith only [hl'])
    (le_mul_of_one_le_right hl (le_add_of_nonneg_right d.valid))
  obtain ⟨hs,hs'⟩ := d.sigma_bounds h.pos
  have he := Score.recovery (d.normalized h) d.t.L.card d.k d.valid hw1 d.extra hw hs hs'
    (fun hi => (d.t.unit hi).2) hu0 ht (min_le_left _ _) hl' ha
    (mul_nonneg hl (missing_nn B hx)) (d.alpha_mass h B hx hl hu ne proper hlaw) ht1 htc
  rw [d.normalized_A h,d.normalized_B h]
  unfold Score.score7 Score.earned at *
  unfold w α Δ at *
  linarith only [mul_le_mul_of_nonneg_left he d.base]

end Reservations.Exterior.Exchange.Lottery
