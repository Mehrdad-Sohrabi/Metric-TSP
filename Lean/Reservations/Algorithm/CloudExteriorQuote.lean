import CloudExteriorIdentify
import CloudExteriorAlternates
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing Trees.RegionList
open MetricTSP (edgeVec)
set_option maxHeartbeats 1950000
set_option maxRecDepth 8700

def shortage (n : ℕ) (P U : Cell) (z : State) : ℕ :=
  size (n+1) (rest P U) - 1 - z.2.1

def excessValue (n : ℕ) (costs : List ℚ) (s ρ : ℚ) (z : State) : ℚ :=
  min (entry n costs z.2.2.2.2 - s) (s*ρ)

def premiumValue (s ρ : ℚ) (z : State) : ℚ :=
  (z.2.2.2.1:ℚ) * (s*ρ/1000000)

abbrev Prices := ℚ × ℚ × ℚ

def quote (n : ℕ) (xs costs : List ℚ) (P U : Cell) (s ρ lam : ℚ) (z : State) : Prices :=
  let w := childWeight n xs P U
  let k : ℚ := shortage n P U z
  let d := excessValue n costs s ρ z
  let q := alternative n xs costs P U s ρ lam
  let f := if z.2.2.1 = 1 then (s+d)*w + q (s*w + d)
    else max 0 (2*s*w - 4*s*ρ*k + 2*premiumValue s ρ z)
  let g := if z.2.2.1 = 1 then (s+d)*w else q (s*w - 4*s*ρ*k)
  (f,g,2 * max 0 (s * (w - 2*ρ*k)))

variable {n : ℕ} (xs costs : List ℚ) (P U : Cell) (s ρ lam : ℚ)
    (a b : RootLabel n) (T : Sample n)
local notation "M" => members (n+1)
local notation "Z" => snapshot costs s ρ a b P U T
local notation "C" => edgeVec (n+1) costs

theorem short_eq : shortage n P U (Z) = deficit (core T) (M P \ M U) := by
  simp only [shortage,size_eq,snapshot,deficit,core_count (inside_renders (n+1) (rest P U)),rest_eq]

theorem unique_excess (one : (Exchange.inner (M P) (M U) ∩ core T).card = 1) :
    (excessValue n costs s ρ (Z):ℝ) = min (∑ e ∈ (Exchange.inner (M P) (M U) ∩ core T), (C e - (s:ℝ))) ((s:ℝ)*ρ) := by
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have loc (v : Bool) : stat (coordinate P U v) T =
      if v then (code e).1 else (code e).2 := by
    unfold coordinate
    rw [core_sum (inward_renders (n+1) P U) T
      (fun g => if v then g.1 else g.2),he,sum_singleton]
  simp only [excessValue,snapshot,loc,ite_true,Bool.false_eq_true,ite_false,Prod.mk.eta,he,sum_singleton,
    Rat.cast_min,Rat.cast_sub,Rat.cast_mul,entry_real]

theorem total_premium (hs : 0 ≤ (s:ℝ)) (hr : 0 ≤ (ρ:ℝ))
    (low : ∀ e ∈ Exchange.inner (M P) (M U), (s:ℝ) ≤ C e) :
    (premiumValue s ρ (Z):ℝ) = ∑ e ∈ (Exchange.inner (M P) (M U) ∩ core T), (Exchange.units s ρ (C e):ℝ) * tick s ρ := by
  have total : stat (premium n costs s ρ P U) T = ∑ e ∈ (Exchange.inner (M P) (M U) ∩ core T), Exchange.units s ρ (C e) := by
    unfold premium
    rw [core_sum (inward_renders (n+1) P U) T (fun g => ticks s ρ (entry n costs g))]
    refine sum_congr rfl fun e he => ?_
    have le := low e (mem_inter.mp he).1
    rw [ticks_eq _ _ _ hs hr (by rwa [entry_real]),entry_real]
  rw [premiumValue,Rat.cast_mul,Rat.cast_natCast]
  simp only [snapshot,total,Rat.cast_mul,Rat.cast_div,
    Rat.cast_ofNat,Nat.cast_sum,sum_mul,tick]

theorem quote_eq (hx : edgeVec (n+1) xs ∈ subtourLP (n+1)) (hl : 0 ≤ (lam:ℝ))
    (hs : 0 ≤ (s:ℝ)) (hr : 0 ≤ (ρ:ℝ))
    (low : ∀ e ∈ Exchange.inner (M P) (M U), (s:ℝ) ≤ C e) :
    let r := quote n xs costs P U s ρ lam (Z)
    ((r.1:ℝ),(r.2.1:ℝ),(r.2.2:ℝ)) =
      (internalA hx hl (C) s ρ (M P) (M U) (core T),
       internalB hx hl (C) s ρ (M P) (M U) (core T),
       internal9 (edgeVec (n+1) xs) s ρ (M P) (M U) (core T)) := by
  have card : (Z).2.2.1 = (Exchange.inner (M P) (M U) ∩ core T).card := core_count (inward_renders (n+1) P U) T
  simp only [quote,internalA,internalB,internal9,card]
  by_cases one : (Exchange.inner (M P) (M U) ∩ core T).card = 1
  · simp only [one,ite_true,Law.avg_add,Law.avg_const,
      Rat.cast_add,alternative_eq _ _ _ _ _ _ _ _ _ hx hl,Rat.cast_mul,Rat.cast_sub,
      Rat.cast_max,Rat.cast_zero,Rat.cast_ofNat,childWeight_eq,Rat.cast_natCast,
      unique_excess costs P U s ρ a b T one,short_eq]
    simp only [Prod.mk.injEq,and_true,true_and,add_right_inj]
    apply congrArg (alternateLaw (intervalLabels (C) s ρ) hx hl (M P) (M U)).avg
    funext w
    cases w <;> rfl
  simp only [one,ite_false,Law.avg_const,alternative_eq _ _ _ _ _ _ _ _ _ hx hl,Rat.cast_mul,
    Rat.cast_add,Rat.cast_sub,Rat.cast_max,Rat.cast_zero,Rat.cast_ofNat,childWeight_eq,
    Rat.cast_natCast,short_eq,total_premium costs P U s ρ a b T hs hr low]
  simp only [Prod.mk.injEq,and_true,true_and,add_right_inj]
  apply congrArg (alternateLaw (intervalLabels (C) s ρ) hx hl (M P) (M U)).avg
  funext w
  cases w <;> rfl

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.quote_eq
