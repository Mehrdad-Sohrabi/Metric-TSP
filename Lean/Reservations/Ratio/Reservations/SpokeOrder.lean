import Reservations.SwitchesSequential

/-!
# Parity with ordinary decisions interspersed among adaptive switches

A spoke from a higher level can cross an ordinary test in a descendant.
At each switch we can provisionally decide all ordinary pairs against
the current graph. Only the earlier decisions can affect this switch.
They persist because no later exchange touches their shores and the
ordinary choices on that suffix are unique. This proves existence
without assuming the order of the parity tests equals restoration order.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1900000
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

namespace Mixed
variable (P)

structure Choices (G : Edges n) where
  keep : Fin m → Label n
  spare : Fin m → Label n
  swap : P.swapped keep spare
  odd : ∀ j, Odd (crossings (P.U j) (G + copies univ keep))

def ordinary (G : Edges n) : Choices P G :=
  Classical.choice (by
    obtain ⟨K,R,sw,odd⟩ := choose_pairs G P.a P.b P.U P.across P.away P.earlier univ
    exact ⟨⟨K,R,fun j => sw j (mem_univ _),fun j => odd j (mem_univ _)⟩⟩)

theorem cross_sum (U : Finset (Fin n)) (K : Fin m → Label n) :
    crossings U (copies univ K) = ∑ j, if K j ∈ cutEdges U then 1 else 0 := by
  rw [crossings,copies,Multiset.filter_map,Multiset.card_map,sum_boole,card_def,filter_val]
  rfl

variable {P}

/-- Choices on a suffix depend only on the base counts on its own shores. -/
theorem unique_suffix {G G' : Edges n} (C : Choices P G) (C' : Choices P G')
    (q : ℕ) (same : ∀ j : Fin m, q ≤ j.val → crossings (P.U j) G = crossings (P.U j) G') :
    ∀ j : Fin m, q ≤ j.val → C.keep j = C'.keep j := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro hi
    have rest : (∑ j ∈ univ.erase i, if C.keep j ∈ cutEdges (P.U i) then 1 else 0 : ℕ) =
        ∑ j ∈ univ.erase i, if C'.keep j ∈ cutEdges (P.U i) then 1 else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with lt|lt
      · obtain ⟨ha,hb⟩ := P.earlier j i lt
        rcases C.swap j with ⟨h₁,-⟩|⟨h₁,-⟩ <;> rcases C'.swap j with ⟨h₂,-⟩|⟨h₂,-⟩ <;>
          simp [h₁,h₂,ha,hb]
      · rw [ih j lt (by omega)]
    have ho := C.odd i
    have ho' := C'.odd i
    rw [crossings_add,cross_sum,← add_sum_erase _ _ (mem_univ i), same i hi,rest,Nat.odd_iff] at ho
    rw [crossings_add,cross_sum,← add_sum_erase _ _ (mem_univ i),Nat.odd_iff] at ho'
    rcases C.swap i with ⟨h₁,-⟩|⟨h₁,-⟩ <;> rcases C'.swap i with ⟨h₂,-⟩|⟨h₂,-⟩
    · exact h₁.trans h₂.symm
    · rw [h₁,ite_eq_left (P.across i)] at ho
      rw [h₂,ite_eq_right (P.away i)] at ho'
      omega
    · rw [h₁,ite_eq_right (P.away i)] at ho
      rw [h₂,ite_eq_left (P.across i)] at ho'
      omega
    · exact h₁.trans h₂.symm

theorem cross_suffix {G G' : Edges n} (C : Choices P G) (C' : Choices P G')
    (q : ℕ) (same : ∀ j : Fin m, q ≤ j.val → crossings (P.U j) G = crossings (P.U j) G')
    (U : Finset (Fin n)) (later : ∀ j : Fin m, j.val < q →
      P.a j ∉ cutEdges U ∧ P.b j ∉ cutEdges U) :
    crossings U (copies univ C.keep) = crossings U (copies univ C'.keep) := by
  rw [cross_sum,cross_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j.val q with lt|le
  · obtain ⟨ha,hb⟩ := later j lt
    rcases C.swap j with ⟨h₁,-⟩|⟨h₁,-⟩ <;> rcases C'.swap j with ⟨h₂,-⟩|⟨h₂,-⟩ <;>
      simp [h₁,h₂,ha,hb]
  · rw [unique_suffix C C' q same j le]

end Mixed

/-- Index the steps by decision order. `atTest i` is the restoration
index of decision i. Ordinary indices below `remaining i` have not yet
been fixed and may be affected by decision i. -/
structure MixedOrder (E : Interleaved P k) where
  step : Edges n → Fin k → Label n × Label n × Label n
  atTest : Equiv.Perm (Fin k)
  remaining : Fin k → ℕ
  mem : ∀ F, seqLegal E step F → ∀ i, seqOld E step F i ∈ seqCur E step F i.val
  first : ∀ F i, seqNear E step F i ∈ cutEdges (E.U (atTest i))
  second : ∀ F i, seqFar E step F i ∉ cutEdges (E.U (atTest i))
  later : ∀ F (i j : Fin k), i < j → seqOld E step F j ∉ cutEdges (E.U (atTest i)) ∧
    seqNear E step F j ∉ cutEdges (E.U (atTest i)) ∧
    seqFar E step F j ∉ cutEdges (E.U (atTest i))
  after : ∀ i (j : Fin m), j.val < remaining i →
    P.a j ∉ cutEdges (E.U (atTest i)) ∧ P.b j ∉ cutEdges (E.U (atTest i))
  before : ∀ F (i j : Fin k), i ≤ j → ∀ v : Fin m, remaining i ≤ v.val →
    seqOld E step F j ∉ cutEdges (P.U v) ∧ seqNear E step F j ∉ cutEdges (P.U v) ∧
    seqFar E step F j ∉ cutEdges (P.U v)

namespace MixedOrder
variable (S : MixedOrder E)

def pick (M : Edges n) (i : Fin k) :=
  if Even (crossings (E.U (S.atTest i))
      (M.erase (S.step M i).1 + copies univ (Mixed.ordinary P M).keep))
    then (S.step M i).2.1 else (S.step M i).2.2

theorem build : ∃ F, ∀ i : Fin k, F i = S.pick (seqCur E S.step F i.val) i := by
  suffices aux : ∀ t : ℕ, t ≤ k →
      ∃ F, ∀ i : Fin k, i.val < t → F i = S.pick (seqCur E S.step F i.val) i by
    obtain ⟨F,hF⟩ := aux k le_rfl
    exact ⟨F, fun i => hF i i.isLt⟩
  intro t
  induction t with
  | zero => exact fun _ => ⟨fun i => (S.step E.core i).1,fun i hi => by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨F,hF⟩ := ih (by omega)
    let j : Fin k := ⟨t,by omega⟩
    let F' := Function.update F j (S.pick (seqCur E S.step F t) j)
    refine ⟨F',fun i hi => ?_⟩
    have eq : seqCur E S.step F' i.val = seqCur E S.step F i.val :=
      seqCur_congr _ _ fun a ha => Function.update_of_ne (by
        intro e
        rw [e] at ha
        change t < i.val at ha
        omega) _ _
    rw [eq]
    by_cases he : i = j
    · subst i
      exact Function.update_self _ _ _
    · rw [show F' i = F i from Function.update_of_ne he _ _]
      exact hF i (by have : i.val ≠ t := fun h => he (Fin.ext h); omega)

theorem stable_after {F : Fin k → Label n} (hF : seqLegal E S.step F) (U : Finset (Fin n))
    (b : ℕ) (avoid : ∀ j : Fin k, b ≤ j.val → seqOld E S.step F j ∉ cutEdges U ∧
      seqNear E S.step F j ∉ cutEdges U ∧ seqFar E S.step F j ∉ cutEdges U) :
    ∀ t, b ≤ t → t ≤ k → crossings U (seqCur E S.step F t) =
      crossings U (seqCur E S.step F b) := by
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ t ht ih =>
    intro hk
    let i : Fin k := ⟨t,by omega⟩
    have hi : i.val = t := rfl
    obtain ⟨ho,hn,hf⟩ := avoid i ht
    have miss : F i ∉ cutEdges U := by
      rcases hF i with e|e <;> rw [e]
      · exact hn
      · exact hf
    rw [← ih (by omega),← hi,seqCur_succ,crossings_cons',crossings_erase U (S.mem F hF i)]
    simp only [miss,ho,↓reduceIte]

/-- Every ordinary test and every scheduled test is odd in the same
final multiset. Ordinary suffix decisions are allowed to change before
their own turn. -/
theorem choose :
    ∃ F K R, seqLegal E S.step F ∧ P.swapped K R ∧
      (∀ j, Odd (crossings (P.U j) (seqCur E S.step F k + copies univ K))) ∧
      (∀ i, Odd (crossings (E.U i) (seqCur E S.step F k + copies univ K))) := by
  obtain ⟨F,pick⟩ := S.build
  have legal : seqLegal E S.step F := by
    intro i
    have hi := pick i
    unfold MixedOrder.pick at hi
    split at hi
    · exact .inl hi
    · exact .inr hi
  let C := Mixed.ordinary P (seqCur E S.step F k)
  refine ⟨F,C.keep,C.spare,legal,C.swap,C.odd,?_⟩
  intro u
  obtain ⟨i,rfl⟩ := S.atTest.surjective u
  let M := seqCur E S.step F i.val
  have same : ∀ j : Fin m, S.remaining i ≤ j.val →
      crossings (P.U j) (seqCur E S.step F k) = crossings (P.U j) M := by
    intro j hj
    exact S.stable_after legal _ i.val (fun v hv => S.before F i v hv j hj) k i.isLt.le le_rfl
  have eq := Mixed.cross_suffix C (Mixed.ordinary P M) (S.remaining i) same
    (E.U (S.atTest i)) (S.after i)
  have stable := S.stable_after legal (E.U (S.atTest i)) (i.val+1)
    (fun j hj => S.later F i j hj) k i.isLt le_rfl
  rw [crossings_add,stable,eq,← crossings_add,seqCur_succ,Multiset.cons_add,crossings_cons']
  have hp := pick i
  unfold MixedOrder.pick at hp
  change F i = if Even (crossings (E.U (S.atTest i))
      (M.erase (seqOld E S.step F i) + copies univ (Mixed.ordinary P M).keep))
    then seqNear E S.step F i else seqFar E S.step F i at hp
  rw [hp]
  split
  · rename_i even
    rw [ite_eq_left (S.first F i)]
    rcases even with ⟨r,hr⟩
    exact ⟨r,by unfold M at hr ⊢; rw [hr]; omega⟩
  · rename_i odd
    rw [ite_eq_right (S.second F i),zero_add]
    exact Nat.not_even_iff_odd.mp odd

end MixedOrder
end Reservations.Incidence.Plan.Interleaved
