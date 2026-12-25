import Reservations.SiteLowIncome

/-! # Pricing the actual low-site directions by assignment status (§12)

The reference prices exclude the fixed-credit upgrade and the head
bonuses. Those must be earned separately. The incoming mass of a mixed
partner of a needy member contributes γ/5 in addition to the ordinary
one-direction estimate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence Grid Laminar
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

def hasLow (s : Step n) (U : Piece n) : Bool :=
  decide (q.assignedLow s U).Nonempty

/-- Ordinary directional income on the selected contact, after the
chosen member's γt/2 shortfall. -/
def grossLow (s : Step n) (U : Piece n) (mixed : Bool) (p : ℝ) :=
  let g := (Column.gamma:ℝ)
  if q.hasLow s U then
    if cutSum x U - 2 ≤ (Column.y:ℝ) then 3*g*p/2 - g*(1-(s.trial x).z-p)/2
    else if mixed then 3*g*p/2 else g*p
  else 0

/-- The assigned-member prices from the two target rows. -/
def baseLow (s : Step n) (U : Piece n) (assigned mixed : Bool) :=
  let g := (Column.gamma:ℝ)
  let z := (s.trial x).z
  let e := cutSum x U-2
  if q.hasLow s U then
    if e ≤ (Column.y:ℝ) then 3*g*(1-z)/2 - contactCharge z g (Column.y:ℝ)
    else if mixed then
      if assigned then 3*g*(1-z)/2 - contactCharge z (3*g/4) e
      else g*(1-z) - contactCharge z (g/2) e + g/5
    else g*(1-z) - contactCharge z (g/2) e
  else 0

def LowDirection (s : Step n) (U : Piece n) (p : ℝ) : Prop :=
  (p = 0 ∧ q.assignedLow s U = ∅) ∨
    ∃ V ∈ q.assignedLow s U,
      p = 1-(s.trial x).z-q.time V s.live ∧
      (Sites.aStar:ℝ) < p ∧
      ∃ (A : Adjacency d) (portion : Label n → ℝ),
        A.parent = R ∧ A.U = U ∧ A.V = V ∧ ExactDirection A p portion

theorem low_direction (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hu : U ∈ s.ends) :
    ∃ p, q.LowDirection s U p ∧ ∀ assigned mixed,
      (Column.cQ:ℝ)*q.assignedInc s U + q.baseLow s U assigned mixed ≤
        q.grossLow s U mixed p + q.sideSurcharge s U := by
  by_cases h : (q.assignedLow s U).Nonempty
  · obtain ⟨V,hv,hA,hp,hsel,hord,hmix⟩ := q.low_three_prices hx hq hs hz hu h
    let p := 1-(s.trial x).z-q.time V s.live
    refine ⟨p,.inr ⟨V,hv,rfl,hp,hA⟩,fun a m => ?_⟩
    have ha : q.hasLow s U = true := decide_eq_true h
    dsimp only [grossLow,baseLow]
    rw [ite_eq_left ha,ite_eq_left ha]
    by_cases he : cutSum x U-2 ≤ (Column.y:ℝ)
    · rw [ite_eq_left he,ite_eq_left he]
      unfold p
      linarith only [hsel he]
    rw [ite_eq_right he,ite_eq_right he]
    by_cases hm : m = true
    · rw [ite_eq_left hm,ite_eq_left hm]
      by_cases hn : a = true
      · rw [ite_eq_left hn]
        unfold p
        linarith only [hmix]
      rw [ite_eq_right hn]
      have hf : (2:ℝ)/5 ≤ (Sites.aStar:ℝ) := by
        have hcast := Grid.sc_le (by decide +kernel : (2:ℚ)/5 ≤ Sites.aStar)
        push_cast at hcast
        exact hcast
      have hg : (0:ℝ) ≤ Column.gamma := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.gamma)
      have hl := mul_le_mul_of_nonneg_left (hf.trans hp.le) hg
      unfold p
      linarith only [hord,hl]
    · rw [ite_eq_right hm,ite_eq_right hm]
      unfold p
      linarith only [hord]
  have hn := not_nonempty_iff_eq_empty.mp h
  have ha : q.hasLow s U = false := decide_eq_false h
  refine ⟨0,.inl ⟨rfl,hn⟩,fun a m => ?_⟩
  simp [assignedInc,grossLow,baseLow,sideSurcharge,ha,hn]

theorem low_two_directions (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) :
    ∃ p : Piece n → ℝ, (∀ U ∈ s.ends, q.LowDirection s U (p U)) ∧
      (∀ U, U ∉ s.ends → p U = 0) ∧
      ∀ assigned mixed,
      (Column.cQ:ℝ)*(∑ B ∈ q.contributes, q.rise thresholdQ B s) +
        q.baseLow s s.U assigned mixed + q.baseLow s s.V assigned mixed ≤
      q.grossLow s s.U mixed (p s.U) + q.grossLow s s.V mixed (p s.V) +
        q.sideSurcharge s s.V := by
  have selectAt (U : Piece n) : ∃ p, (U ∉ s.ends → p = 0) ∧
      (U ∈ s.ends → q.LowDirection s U p ∧ ∀ assigned mixed,
        (Column.cQ:ℝ)*q.assignedInc s U + q.baseLow s U assigned mixed ≤
          q.grossLow s U mixed p + q.sideSurcharge s U) := by
    by_cases hu : U ∈ s.ends
    · obtain ⟨p,hp⟩ := q.low_direction hx hq hs hz hu
      exact ⟨p,fun hn => (hn hu).elim,fun _ => hp⟩
    exact ⟨0,fun _ => rfl,fun h => (hu h).elim⟩
  choose p hp using selectAt
  refine ⟨p,fun U hU => ((hp U).2 hU).1,fun U => (hp U).1,fun a m => ?_⟩
  have hU := ((hp s.U).2 (mem_insert_self ..)).2 a m
  have hV := ((hp s.V).2 (mem_insert_of_mem (mem_singleton_self _))).2 a m
  rw [q.left_no_surcharge hx hq hs hz] at hU
  rw [← q.low_partition hx hq hs hz]
  linarith only [hU,hV]

end Reservations.Bands.Region.Schedule
