import Reservations.SiteLowChosen

/-!
# Realizing the chosen low-site charge on a physical adjacency (§12)

The three inequalities use the very same chosen contact, with the
selected-member, mixed-partner and ordinary-partner multipliers. The
first one reserves the selected member's γt/2 target shortfall and does
not assume the fixed upgrade has already been proved.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence Grid Laminar
set_option maxHeartbeats 1700000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

def sideSurcharge (s : Step n) (U : Piece n) : ℝ :=
  if q.assignedLow s U ⊆ s.C then 0 else incrementCap (s.trial x).z

theorem left_no_surcharge (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) : q.sideSurcharge s s.U = 0 := by
  rw [sideSurcharge,ite_eq_left (q.low_left_principal hx hq hs hz)]

theorem low_chosen_income (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hu : U ∈ s.ends)
    (h : (q.assignedLow s U).Nonempty) :
    ∃ V ∈ q.assignedLow s U, let t := q.time V s.live
      let z := (s.trial x).z
      let p := 1-z-t
      (∃ (A : Adjacency d) (portion : Label n → ℝ),
        A.parent = R ∧ A.U = U ∧ A.V = V ∧ ExactDirection A p portion) ∧
      (Sites.aStar:ℝ) < p ∧
      (∀ l m : ℝ, 0 ≤ m → m ≤ 2*(Column.gamma:ℝ) →
        l*(1-z) - contactCharge z (m/2) (cutSum x U-2) - q.sideSurcharge s U ≤
          l*p - (m-l)*t - (Column.cQ:ℝ)*q.assignedInc s U) := by
  obtain ⟨V,hv,_,ht,h0,hl,h1⟩ := q.low_choose hx hq hs hz h
  obtain ⟨_,⟨hm,_,hadj,_⟩,_⟩ := q.low_assigned hx hq hs hz hv
  have hf := (mem_filter.mp hm).1
  have hp : (0:ℝ) ≤ Sites.aStar := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.aStar)
  have hh := (q.selected s hs).toAvailable
  let A : Adjacency d := ⟨R,U,V,hh.sub (Step.ends_sub hh hu),q.final_sub hf,hadj⟩
  obtain ⟨a,ha⟩ := exactDirection hx A (hp.trans h0.le) h1 hl
  refine ⟨V,hv,⟨A,a,rfl,rfl,rfl,ha⟩,h0,?_⟩
  intro l m hm hm'
  obtain ⟨h3,h2⟩ := q.low_count hx hq hs hz hu
  have hz0 := paperPolicy.nonneg.trans ((paperPolicy.threshold_min _).trans
    (q.selected s hs).eligible.2.2)
  exact chosen_charge l (q.assignedLow s U ⊆ s.C)
    (card_pos.mpr h) h3 h2 hz0 hz (q.low_excess_le hs hz hu) (q.time_nn hx hf hs) ht
    (q.low_assignment_cost hx hq hs hz U) (q.low_time_capacity hx hq hs hz hu) hm hm'

/-- Selected, ordinary and mixed estimates with one attachment in
common. The selected comparison is claimed only for excess at most y. -/
theorem low_three_prices (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (s.trial x).z < (Column.k0:ℝ)) (hu : U ∈ s.ends)
    (h : (q.assignedLow s U).Nonempty) :
    ∃ V ∈ q.assignedLow s U, let t := q.time V s.live
      let z := (s.trial x).z
      let p := 1-z-t
      let e := cutSum x U-2
      let m := (Column.cQ:ℝ)*q.assignedInc s U - q.sideSurcharge s U
      let g := (Column.gamma:ℝ)
      (∃ (A : Adjacency d) (portion : Label n → ℝ),
        A.parent = R ∧ A.U = U ∧ A.V = V ∧ ExactDirection A p portion) ∧
      (Sites.aStar:ℝ) < p ∧
      (e ≤ (Column.y:ℝ) → 3*g*(1-z)/2 - contactCharge z g (Column.y:ℝ) ≤ 3*g*p/2 - g*t/2 - m) ∧
      g*(1-z) - contactCharge z (g/2) e ≤ g*p - m ∧
      3*g*(1-z)/2 - contactCharge z (3*g/4) e ≤ 3*g*p/2 - m := by
  obtain ⟨V,hv,hA,hp,ht⟩ := q.low_chosen_income hx hq hs hz hu h
  let g : ℝ := Column.gamma
  have hg : 0 ≤ g := by unfold g; exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.gamma)
  have hQ : g ≤ (Column.cQ:ℝ) := by unfold g; exact_mod_cast (by decide +kernel : Column.gamma ≤ Column.cQ)
  have hh := ht (3*g/2) (2*g) (by linarith only [hg]) le_rfl
  have hu' := ht g g hg (by linarith only [hg])
  have hm := ht (3*g/2) (3*g/2) (by linarith only [hg]) (by linarith only [hg])
  rw [show (2*g)/2 = g by ring] at hh
  rw [show (3*g/2)/2 = 3*g/4 by ring] at hm
  refine ⟨V,hv,hA,hp,?_,?_,?_⟩
  · intro he
    have hle : contactCharge (s.trial x).z g (cutSum x U-2) ≤
        contactCharge (s.trial x).z g (Column.y:ℝ) := by
      refine max_le_max le_rfl (sub_le_sub_left ?_ _)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (sub_nonneg.mpr hQ)
    dsimp only [g] at hh hle ⊢
    linarith only [hh,hle]
  · dsimp only [g] at hu' ⊢
    linarith only [hu']
  · dsimp only [g] at hm ⊢
    linarith only [hm]

end Reservations.Bands.Region.Schedule
