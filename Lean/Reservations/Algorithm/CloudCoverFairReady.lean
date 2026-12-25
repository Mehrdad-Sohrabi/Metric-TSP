import CloudCoverFairReserve
import CloudCoverFairTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The finite sampler followed by the signed join achieves the
first benchmark for the selective second-comparison rule. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 11000

variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] [Fintype Ω] {S : D.SelectiveScan Ω} {u : I → ℝ}

variable {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ}
    {B : Layout G n l} {L : Rows} (e : J ≃ Fin m)

theorem sampled_floor {solve : JoinSolver} (hs : Solves solve)
    (hg : Cographic G edge D.raw) (hh : D.Distinct) (g : D.Regular)
    (a : S.Allocation) (hl : ShiftBound D a.shifts adjustmentLimit)
    (hu : D.UnmarkedSupport u) (hsingle : D.Single u) (q : ListsQueries D e L)
    (r t w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d : Bits → I → ℚ) (M : Bits → List Item)
    (hM : ∀ v ∈ sample (D.n+m) L (2*errorLimit+3), Lists (M v) (B.item (fun a => d v (edge a))))
    (hd : ∀ v ∈ sample (D.n+m) L (2*errorLimit+3), ∀ i, let s := orientation D.n e v
      let x := mask D v
      (d v i:ℝ) = maskedWeight D.raw x (D.ordinary u r t) i +
        collect (D.pos s) (maskedWeight D.mark x w) i -
        collect (D.neg s) (maskedWeight D.mark x w) i) :
    ∃ v ∈ sample (D.n+m) L (2*errorLimit+3), ∃ y : Mask A,
      (∀ a, y (D.raw (edge a)) = 1 ↔ a ∈ B.picked (select solve (n,M v))) ∧
      (∀ i, (∀ a, edge a ≠ i) → (y (D.raw i) = 1 ↔ 0 < d v i)) ∧
      goalPrice a u r t w ≤
        (D.val u r t w y + D.val u r t w (mask D v+y))/2 := by
  obtain ⟨Q,hQ,hk,price⟩ := floor_target a hh g hl u r t w hu hsingle hw
  obtain ⟨v,hv,y,hy,hz,hp⟩ := sampled_join (B:=B) e hs hg hQ hh g hu hk q r t w hw d M hM hd
  exact ⟨v,hv,y,hy,hz,price.trans hp⟩

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.sampled_floor

namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {Ω : Type} [Fintype Ω] {S : D.SelectiveScan Ω}
    {u : I → ℝ} {t m₀ : J → ℝ}

theorem Reads.trials_floor {solve : JoinSolver} (h : Reads p D e B edge (D.ordinary u r t) m₀ row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw) (hh : D.Distinct) (g : D.Regular)
    (a : S.Allocation) (hl : ShiftBound D a.shifts adjustmentLimit)
    (hu : D.UnmarkedSupport u) (single : D.Single u) (hm : ∀ j, 0 ≤ m₀ j) :
    ∃ z ∈ trials solve (2*errorLimit+3) p, ∃ y : Mask A, Encoded D row z y ∧
      goalPrice a u r t m₀ ≤ D.val u r t m₀ y := by
  obtain ⟨v,hv,y,he,hf,hp⟩ := sampled_floor (B:=B) e hs hg hh g a hl hu single
    h.queries r t m₀ hm (fun v i => amount p v (row i)) (items p)
    (fun v _ => h.signed_items v) (fun v _ => h.amount_eq v)
  let L := select solve (n,items p v)
  have hz (b : Bool) : indicated p v L b ∈ trials solve (2*errorLimit+3) p := by
    refine List.mem_flatMap.mpr ⟨v,?_,?_⟩
    · rw [h.width]; exact hv
    cases b <;> simp only [pair,h.size,L,List.mem_cons,true_or,or_true]
  by_cases yes : goalPrice a u r t m₀ ≤ D.val u r t m₀ y
  · exact ⟨_,hz false,y,h.recorded v L y he hf false,yes⟩
  exact ⟨_,hz true,mask D v+y,h.recorded v L y he hf true,by linarith only [hp,yes]⟩

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.trials_floor
