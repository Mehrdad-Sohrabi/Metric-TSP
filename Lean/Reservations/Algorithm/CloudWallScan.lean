import CloudWallReward
import Reservations.CloudWallRelief
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Numeric tests used in the proposal scan

A district records its price, set of cities, removal bit and enlarged
income. A profile consists of a pole pair, the eligibility bit for an
open discarded middle threshold and the list of normalized lesser shares
at their source cells. This scan does not inspect the final balance.
-/
namespace Reservations.Paper.Proposals
open Flex SmallCut TSPGap MetricTSP Exterior.Proposals
set_option maxHeartbeats 1300000
set_option maxRecDepth 6900

abbrev Graph := ℕ × List ℚ
abbrev Scene := Graph × ℕ × Cells
abbrev District := (ℚ × Cell) × Bool × ℚ
abbrev Profile := (Cell × Cell) × Bool × Shares
abbrev Panel := (Scene × District) × Profile
abbrev Bundle := District × Cells × List Profile

def terrain (G : Graph) (U : Cell) := crossing G.1 G.2 U (minus G.1 U) - 2
def omitted (a : ℚ) := max 0 (1 - a)

def toll (e r b : ℚ) :=
  if 0.0091 < r then r-0.0091/2 else if b < 0.91 then r/2
  else max ((0.122 + omitted b)*r) (b-1-e/2)

def relief (e : ℚ) :=
  (if 0.28299968382075 < e ∧ e < 0.4 then 0.009 + 0.05 * (e - 0.282) else 0) +
    (if 0.28299968382075 < e ∧ e < 0.312 then (0.06035:ℚ) else 0)

def penalty (G : Graph) (D U : Cell) :=
  let b := crossing G.1 G.2 U (minus G.1 D)
  omitted b + toll (terrain G D) (terrain G U) b

def gap (p : Panel) :=
  let G := p.1.1.1
  let D := p.1.2.1.2
  let m := mass G.1 p.2.2.2 (List.range G.1)
  let e := terrain G D
  let u := m - e/2
  (e,u,u - (penalty G D p.2.1.1 + penalty G D p.2.1.2) - e)

def qualifies (d : Bool × ℚ) (h : Bool) (a : ℚ × ℚ × ℚ) :=
  let e := a.1
  let u := a.2.1
  let g := a.2.2
  decide (e ≤ 0.4) && (decide (u ≤ 1/2) && (decide (-relief e < g) &&
    ((decide (e ≤ 0.24) && (decide (0 < g) && (!d.1 || decide (2*u+e ≤ d.2)))) ||
     (decide (0.28299968382075 < e) && h))))

def enabled (p : Panel) :=
  !(p.1.2.1.2.contains p.1.1.2.1) && qualifies p.1.2.2 p.2.2.1 (gap p)

def cuts (n : ℕ) (D I A : Cell) :=
  !(overlaps n A D) && (!(contained n A I) && !(contained n A (minus n (D ++ I))))

def respects (n : ℕ) (K : Cells) (D I : Cell) :=
  (K.filter (cuts n D I)).isEmpty

def opening (p : Panel) (I : Cell) :=
  let G := p.1.1.1
  let D := p.1.2.1.2
  let F := p.2.2.2
  let Y := minus G.1 (D ++ I)
  let v := crossing G.1 G.2 I Y
  decide (v < 1) && (decide (2 * mass G.1 F I < 1 - v) ||
    decide (2 * mass G.1 F Y < (terrain G D - terrain G I)/2))

def test (p : Panel) (I : Cell) :=
  let n := p.1.1.1.1
  let D := p.1.2.1.2
  overlaps n I I && (!(overlaps n I D) && (!(I.contains p.1.1.2.1) &&
    (respects n p.1.1.2.2 D I && opening p I)))

def issue (p : Panel) (K : Cells) : List Ticket :=
  if enabled p then (K.filter (test p)).map (fun I => ((gap p).2.2,I,p.2.1)) else []

def prepare (s : Scene) (b : Bundle) : Row :=
  (b.1.1,b.2.2.flatMap fun q => issue ((s,b.1),q) b.2.1)

def scan (s : Scene) (L : List Bundle) :=
  listing s.1.1 (L.map (prepare s))

section Proof
open Finset Laminar

theorem members_union (n : ℕ) (A B : Cell) :
    members n (A ++ B) = members n A ∪ members n B := by
  ext i
  simp [mem_members]

theorem terrain_eq (n : ℕ) (xs : List ℚ) (D : Cell) :
    (terrain (n,xs) D:ℝ) = cutSum (edgeVec n xs) (members n D) - 2 := by
  simp only [terrain,Rat.cast_sub,Rat.cast_ofNat,crossing_eq,minus_eq,cutSum_eq_pairSum]

theorem omitted_eq (a : ℚ) : (omitted a:ℝ) = HeadPole.unused a := by
  simp only [omitted,HeadPole.unused,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one]

theorem toll_eq (e r b : ℚ) : (toll e r b:ℝ) = HeadPole.extra e r b := by
  unfold toll HeadPole.extra
  have h₁ : (0.0091:ℝ) < r ↔ (0.0091:ℚ) < r := by
    have h := Rat.cast_lt (K:=ℝ) (p:=0.0091) (q:=r)
    norm_num at h ⊢
    exact h
  have h₂ : (b:ℝ) < 0.91 ↔ b < (0.91:ℚ) := by
    have h := Rat.cast_lt (K:=ℝ) (p:=b) (q:=0.91)
    norm_num at h ⊢
    exact h
  simp only [h₁,h₂]
  split_ifs <;> push_cast <;> try rw [omitted_eq]
  all_goals norm_num

theorem relief_eq (e : ℚ) :
    (relief e:ℝ) = HeadTripod.Cell.broadRelief e := by
  unfold relief HeadTripod.Cell.broadRelief HeadTripod.Cell.relief HeadTripod.Cell.extraRelief
  have h₁ : (0.28299968382075:ℝ) < e ↔ (0.28299968382075:ℚ) < e := by
    have h := Rat.cast_lt (K:=ℝ) (p:=0.28299968382075) (q:=e)
    norm_num at h ⊢
    exact h
  have h₂ : (e:ℝ) < 0.4 ↔ e < (0.4:ℚ) := by
    have h := Rat.cast_lt (K:=ℝ) (p:=e) (q:=0.4)
    norm_num at h ⊢
    exact h
  have h₃ : (e:ℝ) < 0.312 ↔ e < (0.312:ℚ) := by
    have h := Rat.cast_lt (K:=ℝ) (p:=e) (q:=0.312)
    norm_num at h ⊢
    exact h
  simp only [h₁,h₂,h₃]
  split_ifs <;> push_cast <;> norm_num

theorem qualifies_iff (d : Bool × ℚ) (h : Bool) (a : ℚ × ℚ × ℚ) :
    qualifies d h a = true ↔
      (a.1:ℝ) ≤ 0.4 ∧ (a.2.1:ℝ) ≤ 1/2 ∧
      -HeadTripod.Cell.broadRelief a.1 < (a.2.2:ℝ) ∧
      (((a.1:ℝ) ≤ 0.24 ∧ 0 < (a.2.2:ℝ) ∧
        (d.1 = true → 2*(a.2.1:ℝ)+a.1 ≤ (d.2:ℝ))) ∨
        ((0.28299968382075:ℝ) < a.1 ∧ h = true)) := by
  have lt (a b : ℚ) : decide (a < b) = true ↔ (a:ℝ) < (b:ℝ) := by
    rw [decide_eq_true_eq,Rat.cast_lt]
  have le (a b : ℚ) : decide (a ≤ b) = true ↔ (a:ℝ) ≤ (b:ℝ) := by
    rw [decide_eq_true_eq,Rat.cast_le]
  simp only [qualifies,Bool.and_eq_true,Bool.or_eq_true,lt,le,relief_eq,
    Rat.cast_neg,Rat.cast_ofNat,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_zero,
    Bool.not_eq_true',← Bool.not_eq_true,← imp_iff_not_or]
  norm_num

end Proof
end Reservations.Paper.Proposals
#print axioms Reservations.Paper.Proposals.qualifies_iff
