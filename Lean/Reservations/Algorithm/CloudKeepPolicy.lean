import CloudKeepCredit
import Reservations.SpokeAdvanceCheapPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Finite sign tests for the two wall flags

An endpoint supplies its set of cities, excess, missing mass,
assignment bit, qualifying final-contact bit and positive-pool bit.
The common site fields give the trial rate, mate difference, the
principal-and-positive-deficit bit and the second-branch bit. No
numerical ledger value is required by the wall algorithm.
-/
namespace Reservations.Paper.Flex.Sign
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule
open SmallCut
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500

abbrev EndData := Cell × (ℚ × ℚ) × Bool × Bool × Bool
abbrev Site := (EndData × EndData) × (ℚ × ℚ) × Bool × Bool

def datum (a : Site) (b : Bool) := if b then a.1.2 else a.1.1
def small (a : Site) : Bool := !(decide (a.1.1.2.1.1 ≤ a.1.2.2.1.1))
def bigger (a : Site) : ℚ := max a.1.1.2.1.1 a.1.2.2.1.1
def high (a : Site) := decide (fH ≤ a.2.1.1) && decide (y < bigger a)
def upper (a : Site) := high a && !(decide (a.2.1.1 ≤ 0.5)) &&
  !a.2.2.2 && a.2.2.1 && decide (a.2.1.2 ≤ a.2.1.1)
def low (a : Site) := decide (a.2.1.1 < k0) &&
  (!(datum a (small a)).2.2.1 || !(datum a (!(small a))).2.2.1)
def mixed (a : Site) := Sites.Low.isMixed (datum a (small a)).2.2.1 (bigger a)
def available (a : Site) (b : Bool) :=
  let e := datum a b
  low a && a.2.2.1 && !e.2.2.1 && decide (e.2.1.1 ≤ y) &&
    decide (e.2.1.2 ≤ Column.theta) && e.2.2.2.1
def openEnd (a : Site) (b : Bool) := !(datum a b).2.2.1 && !(available a b)
def spare (a : Site) := decide (0 < 1 - a.2.1.1 - a.1.1.2.1.2)
def mate (a : Site) (b : Bool) :=
  let e := datum a b
  low a && (openEnd a false || openEnd a true) &&
    (decide (e.2.1.1 ≤ y) || (mixed a && !e.2.2.1)) && spare a
def piece (a : Site) (b : Bool) :=
  let e := datum a b
  decide (e.2.1.1 ≤ Sites.yPlus) &&
    (decide (a.2.1.1 < k0) || (high a && b == small a)) && e.2.2.2.2
def enabled (a : Site) (b : Bool) :=
  (upper a && b == !(small a)) || mate a (!b)
def grant (a : Site) (b : Bool) :=
  (upper a && b == small a && spare a) || mate a b
def clear (r : ℕ) (a : Site) := a.1.1.1.contains r || a.1.2.1.contains r
def positive (r : ℕ) (a : Site) (b : Bool) :=
  !((datum a b).1.contains r) &&
    ((piece a b || available a b) || (!(clear r a) && grant a b))

def choose (a : Site) (u v : Bool) : Cells :=
  (if u then [a.1.1.1] else []) ++ (if v then [a.1.2.1] else [])

def sources (a : Site) := choose a (enabled a false) (enabled a true)
def targets (r : ℕ) (a : Site) := choose a (positive r a false) (positive r a true)
def flags (r : ℕ) (A : List Site) := (A.flatMap sources, A.flatMap (targets r))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {rx : RationalData x} {Z : SiteRequests L} {i : Fin L.m}
  {a : Site} {b : Bool}

def corner (L : d.Schedules hx) (i : Fin L.m) (b : Bool) := if b then L.V i else L.U i

structure DescribesEnd (rx : RationalData x) (Z : SiteRequests L) (i : Fin L.m)
    (U : Piece (n+1)) (e : EndData) : Prop where
  member : members (n+1) e.1 = U
  excess : e.2.1.1 = exactExcess rx U
  missing : (e.2.1.2:ℝ) = missingAt L i U
  assignment : e.2.2.1 = (L.localPlan (L.site i)).hasLow (L.step i) U
  offer : e.2.2.2.1 = true ↔ offersFinal L i U
  pool : e.2.2.2.2 = true ↔ 0 < Z.pool i U

structure Describes (rx : RationalData x) (Z : SiteRequests L) (i : Fin L.m)
    (a : Site) : Prop where
  left : DescribesEnd rx Z i (L.U i) a.1.1
  right : DescribesEnd rx Z i (L.V i) a.1.2
  rate : a.2.1.1 = exactRate L rx i
  difference : (a.2.1.2:ℝ) = mateDifference x (L.step i)
  principal : a.2.2.1 = true ↔ openPrimary L i
  branch : a.2.2.2 = highSecond L i

theorem corner_mem (L : d.Schedules hx) (i : Fin L.m) (b : Bool) :
    corner L i b ∈ (L.step i).ends := by
  cases b
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_singleton_self _)

theorem corner_inj (L : d.Schedules hx) (i : Fin L.m) : Function.Injective (corner L i) := by
  intro b b'
  cases b <;> cases b' <;> simp [corner,show L.U i ≠ L.V i from (L.avail i).adj.ne,
    show L.V i ≠ L.U i from (L.avail i).adj.ne.symm]

namespace Describes
variable (h : Describes rx Z i a)
include h

theorem side (b : Bool) : DescribesEnd rx Z i (corner L i b) (datum a b) := by
  cases b
  · exact h.left
  exact h.right

theorem small_eq :
    corner L i (small a) = smallerEnd L i ∧ corner L i (!(small a)) = largerEnd L i := by
  have he : a.1.1.2.1.1 ≤ a.1.2.2.1.1 ↔ (L.trial i).left ≤ (L.trial i).right := by
    rw [h.left.excess,h.right.excess,← Rat.cast_le (K:=ℝ),exactExcess_cast,exactExcess_cast]
    rfl
  by_cases lt : (L.trial i).left ≤ (L.trial i).right
  · simp only [small,he.mpr lt,decide_true,Bool.not_true,Bool.not_false,corner,
      Bool.false_eq_true,ite_false,ite_true,smallerEnd,largerEnd,lt]
    exact ⟨rfl,rfl⟩
  simp only [small,mt he.mp lt,decide_false,Bool.not_false,Bool.not_true,corner,
    Bool.false_eq_true,ite_false,ite_true,smallerEnd,largerEnd,lt]
  exact ⟨rfl,rfl⟩

theorem high_iff : high a = true ↔ highSingle L i := by
  rw [high,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,h.rate,
    bigger,h.left.excess,h.right.excess,← exactLarge,← Rat.cast_le (K:=ℝ),
    ← Rat.cast_lt (K:=ℝ),exactRate_cast,exactLarge_cast]
  rfl

theorem upper_iff : upper a = true ↔ upperPair L rx i := by
  have hr : a.2.1.2 ≤ a.2.1.1 ↔ mateDifference x (L.step i) ≤ (L.trial i).z := by
    rw [h.rate,← Rat.cast_le (K:=ℝ),h.difference,exactRate_cast]
  rw [h.rate] at hr
  simp only [upper,Bool.and_eq_true,h.high_iff,Bool.not_eq_true',h.branch,h.principal,
    decide_eq_true_eq,hr,h.rate,upperPair,highLower,needsPair,openPrimary,Bands.Schedules.Principal,
    and_assoc]

theorem low_iff : low a = true ↔ lowOpen L i := by
  have s := (h.side (small a)).assignment
  have t := (h.side (!(small a))).assignment
  rw [h.small_eq.1] at s
  rw [h.small_eq.2] at t
  rw [low,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.not_eq_true',
    decide_eq_true_eq,h.rate,← Rat.cast_lt (K:=ℝ),exactRate_cast,s,t]
  rfl

theorem mixed_eq : mixed a = lowMixed L rx i := by
  rw [mixed,(h.side (small a)).assignment,h.small_eq.1,bigger,h.left.excess,h.right.excess]
  rfl

end Describes
end
end Reservations.Paper.Flex.Sign
#print axioms Reservations.Paper.Flex.Sign.Describes.upper_iff
