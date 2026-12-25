import CloudExteriorCoordinates
import CloudExteriorSparseTime
import CloudExteriorRoots
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Numerical statistics needed by the layer prices. The two endpoint
sums identify a single inner edge on the branch where there is one.
The rounded premium uses a fixed unary bound on every input. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1650000
set_option maxRecDepth 8800

def tickRatio (s ρ y : ℚ) : ℚ :=
  min (s*ρ) (y-s) / (s*ρ/1000000)

def ticks (s ρ y : ℚ) : ℕ :=
  ((List.range 1000000).filter fun i => decide (((i+1:ℕ):ℚ) ≤ tickRatio s ρ y)).length

theorem ticks_bound (s ρ y : ℚ) : ticks s ρ y ≤ 1000000 := by
  unfold ticks
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

theorem ticks_eq (s ρ y : ℚ) (hs : 0 ≤ (s:ℝ)) (hr : 0 ≤ (ρ:ℝ)) (hy : (s:ℝ) ≤ (y:ℝ)) :
    ticks s ρ y = Exchange.units s ρ y := by
  let k := Exchange.units s ρ y
  have small : k ≤ 1000000 := (rounding hs hr hy).1
  have eq (i : ℕ) : ((i+1:ℕ):ℚ) ≤ tickRatio s ρ y ↔ i < k := by
    have cast : (tickRatio s ρ y:ℝ) = min ((s:ℝ)*ρ) ((y:ℝ)-s) / tick s ρ := by
      simp only [tickRatio,tick,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_min,Rat.cast_ofNat]
    change _ ↔ i+1 ≤ ⌊min ((s:ℝ)*ρ) ((y:ℝ)-s) / tick s ρ⌋₊
    rw [Nat.le_floor_iff' (by omega),←cast]
    norm_cast
  let J := (List.range 1000000).filter fun i => decide (((i+1:ℕ):ℚ) ≤ tickRatio s ρ y)
  have list : J.toFinset = Finset.range k := by
    ext i
    simp only [J,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,eq,Finset.mem_range]
    omega
  change J.length = k
  rw [← List.toFinset_card_of_nodup (show J.Nodup from List.nodup_range.filter _),list,card_range]

def rest (P U : Cell) := P.filter fun i => !U.contains i

theorem rest_eq (n : ℕ) (P U : Cell) : members n (rest P U) = members n P \ members n U := by
  ext i
  simp [rest,mem_members]

def coordinate (P U : Cell) (b : Bool) (e : Pair) :=
  if inward P U e then (if b then e.1 else e.2) else 0

def premium (n : ℕ) (costs : List ℚ) (s ρ : ℚ) (P U : Cell) (e : Pair) :=
  if inward P U e then ticks s ρ (entry n costs e) else 0

theorem coordinate_le {n : ℕ} (T : Sample n) (P U : Cell) (b : Bool) :
    stat (coordinate P U b) T ≤ n*n := by
  apply stat_le
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    cases b <;> by_cases h : inward P U (min i.val j.val,max i.val j.val) = true <;>
      simp [coordinate,h] <;> omega

theorem premium_le {n : ℕ} (T : Sample n) (costs : List ℚ) (s ρ : ℚ) (P U : Cell) :
    stat (premium n costs s ρ P U) T ≤ n*1000000 := by
  apply stat_le
  intro e
  rw [premium]
  split
  · exact ticks_bound .. 
  exact Nat.zero_le _

attribute [local irreducible] List.range encUnary encNat encRat encPair encList encBool
variable {α : Type} {src : α ↪ List Bool} {s ρ y : α → ℚ} {P U : α → Cell}
    {e : α → Pair} {n : α → ℕ} {costs : α → List ℚ}

theorem ticks_time (hs : ComputableInPolyTime s src encRat)
    (hr : ComputableInPolyTime ρ src encRat) (hy : ComputableInPolyTime y src encRat) :
    ComputableInPolyTime (fun z => ticks (s z) (ρ z) (y z)) src encUnary := by
  unfold ticks tickRatio
  have v := rat_mul' hs hr
  have t := rat_div' (ratMin_time v (rat_sub' hy hs)) (rat_div' v (const 1000000))
  have test := rat_le' (rat_natCast.comp (unary_to_binary.comp
    (unary_add' (snd encRat encUnary) (const 1)))) (fst encRat encUnary)
  exact (length_list encUnary).comp (filterWith test t (const (List.range 1000000)))

theorem rest_time (hp : ComputableInPolyTime P src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun z => rest (P z) (U z)) src nodeCode :=
  filterWith (bool_not.comp (contains (fst nodeCode encNat) (snd nodeCode encNat))) hu hp

theorem coordinate_time (hp : ComputableInPolyTime P src nodeCode)
    (hu : ComputableInPolyTime U src nodeCode) (he : ComputableInPolyTime e src pairEnc)
    (b : Bool) :
    ComputableInPolyTime (fun z => coordinate (P z) (U z) b (e z)) src encUnary := by
  cases b
  · exact (inward_time hp hu he).ite he.snd' (const 0)
  exact (inward_time hp hu he).ite he.fst' (const 0)

theorem premium_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat))
    (hs : ComputableInPolyTime s src encRat) (hr : ComputableInPolyTime ρ src encRat)
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode)
    (he : ComputableInPolyTime e src pairEnc) :
    ComputableInPolyTime (fun z => premium (n z) (costs z) (s z) (ρ z) (P z) (U z) (e z))
      src encUnary :=
  (inward_time hp hu he).ite (ticks_time hs hr (entry_time hn hc he)) (const 0)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.ticks_eq
#print axioms Reservations.Exterior.Code.premium_time
