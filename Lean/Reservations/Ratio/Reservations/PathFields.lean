import Reservations.PathIncrements

/-!
# Regional quantities in the two-tree comparison
Every sum is over actual remaining children or their graph blocks.
Strings are counted by components of the ordinary part of the core.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

namespace Paths.Global
open Column

abbrev τ : ℝ := Price.τ
abbrev T : ℝ := Price.T
abbrev wi : ℝ := Price.wi
abbrev qE : ℝ := Price.qE

def hiRate : ℝ := max (τ+wi) ((R:ℝ)/(2*theta))
def excessFee (e : ℝ) := (Price.w₀:ℝ)*e + (wi-Price.w₀)*max (e-Column.cT) 0 +
  if e ≤ (y:ℝ) then 1.25*max (e-0.20) 0 else 0

theorem high_nn : 0 ≤ hiRate :=
  le_trans (show 0 ≤ τ+wi by unfold τ wi; exact_mod_cast
    (by decide +kernel : (0:ℚ) ≤ Price.τ+Price.wi)) (le_max_left _ _)

end Paths.Global

namespace Bands.Region.Schedule
open Residual Paths.Global
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n}

def terminals (J : Finset (Piece n)) := J \ q.ordinary
def strings (J : Finset (Piece n)) := clusters (core R.graph J) (J ∩ q.ordinary)
def cyclic := q.blocks.blocks.filter (Biconnected R.graph)
def complex (J : Finset (Piece n)) :=
  3 ≤ (q.terminals J).card ∨ (q.terminals J).card = 2 ∧ 2 ≤ (q.strings J).card
def complexChildren := q.ordinary.filter fun V => ∃ J ∈ q.cyclic, q.complex J ∧ V ∈ J
def QC := ∑ V ∈ q.complexChildren, q.loss V
def terminalRank := ∑ J ∈ q.cyclic, (((q.terminals J).card-2:ℕ):ℝ)
def articulation (R : Region d) (V : Piece n) :=
  ¬ Residual.connectedOn R.graph (R.children.erase V)

def articulationFee (R : Region d) (V : Piece n) : ℝ :=
  if articulation R V then
    (Column.mu:ℝ)*Column.gamma/Column.R * min (R.outer V) (1/2) else 0

def reserveFee (R : Region d) (V : Piece n) :=
  if cutSum x V - 2 ≤ (Column.y:ℝ) then max (R.outer V-1-(cutSum x V-2)/2) 0 else 0

def allowance (R : Region d) (V : Piece n) : ℝ :=
  let e := cutSum x V - 2
  let b := R.outer V
  if e ≤ (Column.y:ℝ) then
    if b ≤ (Column.theta:ℝ) then e / (2*Column.theta) else if b ≤ 1/2 then e/2 else 0
  else if articulation R V then 1-min 1 b/2 else max (1-b) 0

def netArt (R : Region d) (V : Piece n) :=
  articulationFee R V + reserveFee R V - allowance R V

def childPrice (R : Region d) (V : Piece n) :=
  excessFee (cutSum x V - 2) - (Column.R:ℝ)*netArt R V +
    hiRate*(surcharge x V*(cutSum x V / floor x V))

theorem loss_nn (hx : x ∈ subtourLP n) (h : V ∈ q.final) : 0 ≤ q.loss V :=
  sub_nonneg.mpr (q.link_budget hx h)

theorem compare_Q (hx : x ∈ subtourLP n) :
    0 ≤ q.QO ∧ q.QC ≤ q.QO ∧ 0 ≤ q.QX := by
  have ho : q.ordinary ⊆ q.final := (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨sum_nonneg (fun _ h => q.loss_nn hx (ho h)),
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ h _ => q.loss_nn hx (ho h)),?_⟩
  refine sum_nonneg fun V h => ?_
  obtain ⟨hv,_,_,_,_,hl⟩ := mem_filter.mp (mem_sdiff.mp h).1
  exact le_min (q.loss_nn hx hv) (mul_nonneg
    (Incidence.odds_nonneg Incidence.paperPolicy.theta_nn Incidence.paperPolicy.theta_lt)
    (sub_nonneg.mpr hl.le))

theorem fee_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hv : V ∈ q.final) :
    excessFee (cutSum x V-2) - (Column.R:ℝ)*netArt R V +
      hiRate*(q.heavyInc V+q.directInc V)+hiRate*q.directExtra V ≤ childPrice R V := by
  rw [childPrice,add_assoc,← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (q.all_increments hx hq hv) high_nn)

end Bands.Region.Schedule
end Reservations
