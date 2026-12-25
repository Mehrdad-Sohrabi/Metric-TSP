import Reservations.WallTable
import Reservations.HeadT1Mean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8 restoration. The heads may change with the retained family, but
the side of a direction and its positive portions do not. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 920000
set_option maxRecDepth 9400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

theorem fixed_side {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (hT : IsKruskal (-c) T) (root : Fin n)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) :
    (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root i).side b =
      paperSide C i b := by
  induction i using Fin.addCases with
  | left j =>
    rw [chainHeads_paid,chainPaid_side]
    unfold paperSide
    rw [Fin.addCases_left]
  | right k =>
    rw [chainHeads_free]
    unfold paperSide
    rw [Fin.addCases_right]
    obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    cases b
    · exact s0
    · exact s1

theorem fixed_tail {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
    (diagramWith hn root (fullLabels d C (T := T))
      (chainHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      hn2 hT hc).tail dd = paperTail C dd := by
  unfold Diagram.tail paperTail
  rw [← fixed_side hn C (keep := keep) (htop := htop) (hsingle := hsingle) por hT root]
  ext u
  rw [Set.mem_toFinset]
  exact Iff.rfl

theorem tail_set {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
      (chainHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      hn2 hT hc) = univ.image (paperTail C (T := T)) := by
  unfold PrimaryFlow.Program.tails
  congr 1
  funext dd
  exact fixed_tail hn C hc por hn2 hT root dd
theorem tail_price {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (U : Finset (Cities n)) :
    tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
      (chainHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C (portionAt (T := T) C L hc hK) hT root)
      hn2 hT hc) (chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U ≤
      (Column.J:ℝ) * sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U := by
  unfold tailUnitPos
  refine mul_le_mul_of_nonneg_left ?_ J_nonneg
  refine (Finset.fold_max_le _).mpr ⟨sigmaPos_nonneg C L hc hK root _ U,fun dd hd => ?_⟩
  obtain ⟨_,htail,h,t,hpos⟩ := Finset.mem_filter.mp hd
  rw [fixed_tail hn C hc (portionAt (T := T) C L hc hK) hn2 hT root] at htail
  have hpos' : 0 < poolFlow root
      (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C (portionAt (T := T) C L hc hK) hT root)
      (rootFree (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C (portionAt (T := T) C L hc hK) hT root)
        root (portionAt (T := T) C L hc hK)) dd h t := hpos
  obtain ⟨e,he⟩ := poolFlow_pos' hpos'
  obtain ⟨hp,h0,h1⟩ := rootFree_pos he
  rw [fixed_side hn C (portionAt (T := T) C L hc hK) hT root] at h0 h1
  exact (Finset.le_fold_max _).mpr
    (.inr ⟨dd,Finset.mem_filter.mpr ⟨mem_univ _,htail,h0,h1,e,hp⟩,le_rfl⟩)

variable (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) (rule : RetRule n)
  (charge : (Finset (Fin n) → Prop) → Finset (Finset (Fin n)) → ℝ)

local notation "sched" => HeadSite.everyEdge d hx
local notation "cost" => amount hn C L hc hK hn2 hT root rule charge
local notation "rate" => sigmaPos C (sched) hc hK root (portionAt (T:=T) C (sched) hc hK)

def running (z : ℝ) :=
  (procChainPool hn C (sched) hc hK hT root rule z).loss
    ((C.fullPrescription T).links L hc hK).ledger.m +
    charge (procKeep x root rule z) (procWalls x root rule z)

theorem tail_bound (z : ℝ) :
    cost z ≤ running hn C L hc hK hT root rule charge z +
      ∑ U ∈ univ.image (paperTail C (T:=T)), rate U *
        max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  unfold amount ordinary headNeedOf running
  simp only [bigWall,ite_self,zero_mul,sum_const_zero,add_zero]
  rw [add_right_comm _ (charge _ _)]
  refine add_le_add ?_ le_rfl
  unfold headDiag
  rw [tail_set hn C hc (portionAt (T:=T) C (sched) hc hK) hn2 hT root]
  exact need_le_of_unit root z (fun U => tailUnitPos_nonneg _ _ U)
    (fun U => tail_price hn C (sched) hc hK hn2 hT root U)

theorem mean_bound (pos : ∀ K S, 0 ≤ charge K S)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (dom : ∀ z ∈ Set.Ioo (0:ℝ) 1, running hn C L hc hK hT root rule charge z ≤ f z) :
    (∫ z in (0:ℝ)..1, cost z) ≤ (∫ z in (0:ℝ)..1, f z) +
      ∑ U ∈ univ.image (paperTail C (T:=T)), rate U *
        HeadT1.restore (cutSum (splitPoint x root) U - 2) := by
  obtain ⟨g,hg,h,b⟩ := needBound_core_tight x root (cost) f hf
    (univ.image (paperTail C (T:=T))) (rate) (sigmaPos_nonneg C (sched) hc hK root _)
    (fun z hz => (tail_bound hn C L hc hK hn2 hT root rule charge z).trans
      (add_le_add (dom z hz) le_rfl))
  exact (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (integrable hn C L hc hK hn2 hT root rule charge pos) hg h).trans b

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.mean_bound
