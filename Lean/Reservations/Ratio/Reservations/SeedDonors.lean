import Reservations.LiftPlan

/-!
# Reduction to preliminary local charges

A preliminary plan is certified before any transfer. The three comparisons
are combined here for signed ordinary rows, including repeated rows. It
suffices for the preliminary plan to handle the signs of the slot weights.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap
open scoped Classical
set_option maxHeartbeats 1100000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

def Rates.preliminary (a : Rates) (k : ℝ) (i : Bool) (v p : ℝ) :=
  if 0 ≤ v then (a.high i:ℝ) + k/40 ≤ p else p ≤ (a.low i:ℝ)-(a.transfer:ℝ)/40

structure Seed (P : Plan J A) (j : J) (p : D.Profile j) (e k r t : ℝ) : Prop where
  allowance : D.Allowance j p.rates e k
  space : ∀ b, (p.rates.room:ℝ) ≤ D.headroom P j b
  mark : (p.rates.mark:ℝ) - e/10 ≤ 11/20-D.ownMean P j/10
  slot : ∀ b, ∃ i, p.rates.preliminary k i (if b then r else t) (23/40-D.slotMean P j b/5)

def augment (P : Plan J A) (target : J → ℝ) (j : J) (b : Bool) :=
  target j / D.headroom P j b

variable {D} {P : Plan J A} {j : J} {p : D.Profile j} {e k r t : ℝ}

theorem Seed.adjust (h : D.Seed P j p e k r t) (m : ℝ) {target : J → ℝ}
    (val : target j = D.level j p.rates e m r t) (b : Bool) :
    (0 ≤ D.augment P target j b ∧ D.augment P target j b ≤ 1) ∧
    D.augment P target j b * D.headroom P j b = target j := by
  obtain ⟨hn,hp⟩ := D.level_room p.calibrated p.checked h.allowance m r t
  rw [← val] at hn hp
  have he := h.space b
  have hu : 0 < D.headroom P j b := by linarith only [he,hp,hn]
  unfold augment
  refine ⟨⟨div_nonneg hn hu.le,(div_le_iff₀ hu).mpr ?_⟩,div_mul_cancel₀ _ hu.ne'⟩
  linarith only [he,hp]

theorem Seed.lifted (h : D.Seed P j p e k r t) (hh : D.Distinct) (m : ℝ)
    {target : J → ℝ} (val : target j = D.level j p.rates e m r t) :
    D.Lifted (D.enhance P (D.augment P target)) j p.rates e k (target j) r t := by
  have eq (b) := (h.adjust m val b).2
  have hx := (D.level_bounds' p.calibrated h.allowance m r t).2
  constructor
  · rw [D.enhanced_mark hh,eq,eq]
    linarith only [h.mark]
  · intro b
    obtain ⟨i,hi⟩ := h.slot b
    refine ⟨i,?_⟩
    rw [D.enhanced_slot hh,eq]
    unfold Rates.preliminary at hi
    unfold Rates.slotPaid
    split_ifs at hi ⊢ <;> linarith only [hi,hx,val]

variable (D)

def SeedTarget : Prop :=
  ∀ (u : I → ℝ) (r t : J → ℝ), D.UnmarkedSupport u → D.Single u →
  ∃ P : Plan J A, D.Donors P u ∧
    ∀ j, ∃ (p : D.Profile j) (e k : ℝ), D.Seed P j p e k (r j) (t j)

theorem single_of_seed (hh : D.Distinct) (g : D.Regular) (h : D.SeedTarget) :
    D.SingleDonors := by
  intro u r t m hu hs hm
  obtain ⟨P,hP,h₀⟩ := h u r t hu hs
  choose p e k hseed using h₀
  let goal := fun j => D.level j (p j).rates (e j) (m j) (r j) (t j)
  have eq (j) : goal j = D.level j (p j).rates (e j) (m j) (r j) (t j) := rfl
  have h₁ (j b) := ((hseed j).adjust (m j) (eq j) b).1
  refine ⟨_,D.enhance_ok hh hu hP h₁,fun j => ?_⟩
  exact D.paid_owner hh g (p j).calibrated (p j).checked (hseed j).allowance (hm j)
    ((hseed j).lifted hh (m j) (eq j))

theorem first_of_seed [Fintype I] (hh : D.Distinct) (g : D.Regular) (h : D.SeedTarget) :
    D.FirstTarget := D.first_of_single_donors hh g (D.single_of_seed hh g h)

end Reservations.Selection.System
#print axioms Reservations.Selection.System.first_of_seed
