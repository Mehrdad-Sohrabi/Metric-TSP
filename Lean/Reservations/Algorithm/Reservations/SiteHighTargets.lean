import Reservations.SiteHighExterior

/-! # Reading the four rows of (pair:highmargin) at an actual assignment count

The rational comparison bounds the minimum over all three counts. We
select the entry for the actual number of positive small remainders.
There is no table discretization of z, E, or the prior incidence.
-/
namespace Reservations.Sites.High
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500

def capacity (second : Bool) (z : ℚ) := 1 + z + if second then θ else 0
def common (lower second : Bool) (z : ℚ) :=
  let J := ω * min h (min θ (min (z - fH) (1-z)))
  let J₃ := min (0.48*(1-z)) (d*θ - 2*L*(1-z))
  if second then Bplus-fee + (if lower then 0 else J₃) else J
def zeroExtra (lower second : Bool) (z : ℚ) :=
  let hz := γ*(1-z)/2
  if second then (if lower then 0 else 2*L*(1-z))
  else if lower then 0.845*(1-z) else 3*hz + capped hz
def assignedExtra (lower second : Bool) (z : ℚ) :=
  let hz := γ*(1-z)/2
  if second then (if lower then 0 else (γ+σ)*θ)
  else if lower then hz + 0.12*(1-z) else hz
def middle (lower second : Bool) (z : ℚ) :=
  let M := capacity second z
  let Flo := min (c*U+Gstar) (T*y + (cQ-r/2)*(2*U-M-y))
  if second then Gstar else if lower then Flo else Fh T (U+1-z)

def zero (lower second : Bool) (z : ℚ) :=
  c*capacity second z + zeroExtra lower second z
def oneTwo (lower second : Bool) (z : ℚ) :=
  r*U + c*(capacity second z-2*U) + middle lower second z + Astar + assignedExtra lower second z
def three (lower second : Bool) (z : ℚ) :=
  r*U + (cQ-r/3-c)*(3*U-capacity second z-y) + (T-c)*y + Astar + assignedExtra lower second z

def actual (k : ℕ) (lower second : Bool) (z : ℚ) :=
  if k = 0 then zero lower second z
  else if k ≤ 2 then oneTwo lower second z
  else three lower second z

theorem use_count (k : ℕ) (lower second : Bool) (z : ℚ) :
    min (zero lower second z) (min (oneTwo lower second z) (three lower second z)) ≤
      actual k lower second z := by
  rw [actual]
  split_ifs
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem high_target (k : ℕ) (second : Bool) (z E : ℚ) (hz : fH ≤ z)
    (hu : z ≤ 1) (hE : 0 ≤ E) :
    let lower := decide (z ≤ 0.5)
    let M := capacity second z
    0.000000200 < D z E - cQ*χ*(E+min E 2) - cQ*α z*(M+E) - c*M +
      common lower second z + actual k lower second z + improvement lower z E := by
  intro lower M
  have hl : lower = true → z ≤ 0.5 := fun h => of_decide_eq_true h
  have hh : lower = false → 0.5 ≤ z := fun h => le_of_not_ge (of_decide_eq_false h)
  exact (Interpolation.highSite lower second z E hz hu hl hh hE).trans_le
    (add_le_add_left (add_le_add_right (use_count k lower second z) _) _)

end Reservations.Sites.High

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def highCount (i : Fin L.m) :=
  ((L.localPlan (L.site i)).highAssigned (L.step i) (largerEnd L i)).card
def highLower (i : Fin L.m) := decide (exactRate L rx i ≤ 0.5)
def highCommon (i : Fin L.m) : ℝ :=
  Sites.High.common (highLower L rx i) (highSecond L i) (exactRate L rx i)
def highActual (i : Fin L.m) : ℝ :=
  Sites.High.actual (highCount L i) (highLower L rx i) (highSecond L i) (exactRate L rx i)
def highImprovement (i : Fin L.m) : ℝ :=
  Sites.improvement (highLower L rx i) (exactRate L rx i) (exactSmall L rx i + exactLarge L rx i)

theorem high_target_at (i : Fin L.m) (h : highSingle L i) :
    0.000000200 < allowance L i - (cQ:ℝ)*chi*(L.excess i+min (L.excess i) 2) -
      highA L i*((highM L rx i:ℝ)+L.excess i) - (Sites.c:ℝ)*highM L rx i +
      highCommon L rx i + highActual L rx i + highImprovement L rx i := by
  have hz : Sites.fH ≤ exactRate L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast]
    exact h.1
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  have hE : 0 ≤ exactSmall L rx i + exactLarge L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero,exactTotal_cast]
    rw [← small_add_large]
    exact add_nonneg (high_small_nn L i) (high_large_nn L i)
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans h.1
  have ht := (Rat.cast_lt (K := ℝ)).mpr
    (Sites.High.high_target (highCount L i) (highSecond L i) _ _ hz hu hE)
  have hm : Sites.High.capacity (highSecond L i) (exactRate L rx i) = highM L rx i := rfl
  rw [hm,show ((0.000000200:ℚ):ℝ) = 0.000000200 by norm_num] at ht
  rw [allowance_eq_scAllow,sc_lowAllowance L i hk,add_zero]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,site_balance_cast,high_alpha_cast hu,
    Rat.cast_min] at ht
  have het := exactTotal_cast L rx i
  rw [Rat.cast_add] at het
  rw [het,exactRate_cast,show ((2:ℚ):ℝ) = 2 by norm_num] at ht
  exact ht

end Reservations.Assembly
