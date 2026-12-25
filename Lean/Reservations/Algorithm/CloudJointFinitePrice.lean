import CloudJointInstructions
import JoinRepairLemma
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Pricing records indexed by an arbitrary finite type

The test table is compiled in its supplied order. All reindexing
preserves the multiset of copies, including repeated labels. -/
noncomputable section
namespace Reservations.Paper.Cable
open TSPGap RecursiveTSP.Pricing Finset
set_option maxHeartbeats 1110000
set_option maxRecDepth 8700

variable {ι : Type*} [DecidableEq ι] {n : ℕ} {D : Finset ι}
  {replacement : ι → Label n} {U : ι → Finset (Fin n)} {S : ι → Finset (Label n)}
  {F : RecursiveTSP.Pricing.Edges n} {es : Rows} {rows : List Source}
  {x : Vec n} {d : Reservations.Prices n}

theorem Copies.represents (hr : Copies F es) : Reservations.Represents es F := by
  induction hr with
  | nil => rfl
  | cons u v _ ih =>
    unfold Reservations.Represents at *
    rw [List.map_cons,Multiset.map_cons,←ih]
    rfl

theorem Instructions.numbered (hi : Instructions D replacement U S rows) :
    ∃ (z : List ι) (a : Reservations.Price.TestsAt n z.length),
      z.Nodup ∧ z.toFinset = D ∧ rows = a.raw ∧
      a.rules.label = replacement ∘ z.get ∧ a.U = U ∘ z.get ∧ a.S = S ∘ z.get := by
  obtain ⟨z,p,nd,all,table,test⟩ := hi
  have v (j : Fin z.length) := test (z.get j) (at_mem all j)
  have ends (j : Fin z.length) := (v j).1
  unfold Names at ends
  choose left right eq1 eq2 using ends
  let a : Reservations.Price.TestsAt n z.length :=
    ⟨left,right,fun j => (p (z.get j)).2.1,fun j => (p (z.get j)).2.2⟩
  refine ⟨z,a,nd,all,?_,funext (fun j => (eq1 j).symm),?_,?_⟩
  · have r (j : Fin z.length) : a.source j = p (z.get j) := by
      exact Prod.ext (eq2 j).symm rfl
    rw [table,Reservations.Price.TestsAt.raw,show a.source = p ∘ z.get from funext r,
      ← List.map_ofFn,List.ofFn_get]
  · funext j
    ext u
    simp only [Reservations.Price.TestsAt.U,Join.terminals,mem_filter,mem_univ,true_and]
    exact (v j).2.1 u
  funext j
  ext e
  rw [Reservations.Price.TestsAt.S,mem_filter,and_iff_right (mem_univ _)]
  exact Marks.image (v j).2.2 e

theorem finite_price (hn : 3 ≤ n) (hd : Reservations.Metric d)
    (hx : x ∈ TSPGap.subtourLP n)
    (hr : Copies F es) (hi : Instructions D replacement U S rows)
    (reserved : ι → Label n) (r : ι → ℝ)
    (hF : ∀ e ∈ F, ¬e.IsDiag) (hrep : ∀ i ∈ D, ¬(replacement i).IsDiag)
    (hcost : ∀ i ∈ D, realCost d (replacement i) ≤ r i)
    (odd : ∀ i ∈ D, Odd (crossings (U i) F))
    (restore : ∀ J : Finset (Label n), (∀ e ∈ J, ¬e.IsDiag) → TSPGap.IsJoin (oddSet F) J →
      (support (F + J.val + copies (Reservations.missed D S J) replacement)).Connected) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input d,es,rows)),
      cycleCost d ht ≤ cost (realCost d) (F + copies D reserved) + lpCost (realCost d) x / 2 -
        ∑ i ∈ D, (realCost d (reserved i) - r i * ∑ e ∈ cutEdges (U i) \ S i, x e) := by
  obtain ⟨z,a,nd,all,table,label,shore,allowed⟩ := hi.numbered
  have valid : Reservations.Price.Conditions a F := by
    refine ⟨hF,?_,?_,?_⟩
    · rw [label]
      exact fun j => hrep _ (Instructions.at_mem all j)
    · rw [shore]
      exact fun j => odd _ (Instructions.at_mem all j)
    intro J hj hit
    have miss : a.missed J = Reservations.missed univ (S ∘ z.get) J := by
      unfold Reservations.Price.TestsAt.missed
      rw [allowed]
      rfl
    rw [miss,label]
    change (support (F + J.val +
      copies (Reservations.missed univ (fun j => S (z.get j)) J)
        (fun j => replacement (z.get j)))).Connected
    rw [Instructions.at_missed nd all]
    exact restore J hj hit
  have price : ∀ j, realCost d (a.rules.label j) ≤ r (z.get j) := by
    rw [label]
    exact fun j => hcost _ (Instructions.at_mem all j)
  subst rows
  obtain ⟨ht,bound⟩ := Reservations.Price.reservation hn hd hx hr.represents valid
    (fun j => reserved (z.get j)) (fun j => r (z.get j)) price
  refine ⟨ht,?_⟩
  rw [Instructions.at_copies nd all,shore,allowed] at bound
  rw [←Instructions.at_sum nd all]
  exact bound

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.finite_price
#print axioms Reservations.Price.run_poly
