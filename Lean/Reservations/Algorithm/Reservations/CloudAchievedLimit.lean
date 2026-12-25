import Reservations.CloudAchievedFinite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Closed price tests at the left endpoints of a finite table.
The available records may depend on the threshold. Finiteness of
the list of outputs is enough for the limiting argument. -/
noncomputable section
namespace Reservations.Retention.Table
open TSPGap RecursiveTSP Column Analysis MeasureTheory Set Filter Topology Classical
set_option maxHeartbeats 1900000
variable (a : Table)

theorem closed_offer {offer : ℝ → Prop} {scale F gap fix : ℝ}
    (closed : IsClosed {r : ℝ | offer r})
    (valid : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ a.cuts →
      offer ((term (net F gap fix a.value) z + (debit:ℝ))*scale))
    (l : ℝ) (left : l ∈ a.starts) : offer (a.rightPrice F gap fix l * scale) := by
  have hl : l ∈ Ico (0:ℝ) 1 := by
    rcases Finset.mem_insert.mp left with rfl|h
    · exact ⟨le_rfl,zero_lt_one⟩
    exact ⟨(a.bounded l (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  let f := fun z : ℝ =>
    ((2-(p:ℝ) + 2*(p:ℝ)*retention (h0:ℝ) z + (t:ℝ)*net F gap fix a.rightValue l) +
      (debit:ℝ))*scale
  have cont : ContinuousAt f l :=
    (((continuousAt_const.add (continuousAt_const.mul
      (retention_cont (Ico_subset_Icc_self hl)))).add continuousAt_const).add
      continuousAt_const).mul continuousAt_const
  by_contra no
  have bad : ∀ᶠ z in 𝓝 l, ¬offer (f z) :=
    cont (closed.isOpen_compl.mem_nhds (show f l ∈ {r : ℝ | offer r}ᶜ from no))
  have safe : ∀ᶠ z in 𝓝 l, ∀ q ∈ a.cuts, l < q → z < q := by
    refine (Filter.eventually_all_finset a.cuts).mpr fun q _ => ?_
    by_cases h : l < q
    · filter_upwards [gt_mem_nhds h] with z hz using fun _ => hz
    exact Filter.Eventually.of_forall (fun _ h' => False.elim (h h'))
  obtain ⟨u,v,h,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (bad.and safe)
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (lt_min h.2 hl.2)
  obtain ⟨hv,ho⟩ := lt_min_iff.mp hz'
  obtain ⟨noz,skip⟩ := hsub (show (z:ℝ) ∈ Ioo u v from ⟨h.1.trans hz,hv⟩)
  have free : (z:ℝ) ∉ a.cuts := fun mem => (lt_irrefl _ (skip _ mem hz))
  have eq : a.rightValue l = a.value z := by
    unfold rightValue value
    refine congrArg (a.finalValue + ·) (Finset.sum_congr rfl fun q hq => ?_)
    by_cases hq' : l < q
    · rw [ite_eq_left hq',part,Set.indicator_of_mem (show (z:ℝ) ∈ Iic q from (skip q hq hq').le)]
    rw [ite_eq_right hq',part,Set.indicator_of_notMem
      (show (z:ℝ) ∉ Iic q from (lt_of_le_of_lt (le_of_not_gt hq') hz).not_ge)]
  apply noz
  have result := valid z ⟨hl.1.trans_lt hz,ho⟩ free
  unfold f net
  rw [eq]
  exact result

end Reservations.Retention.Table
#print axioms Reservations.Retention.Table.closed_offer

namespace Reservations.Retention.Table
open TSPGap RecursiveTSP Column Set Classical
variable (a : Table)

theorem deck_closed {α : Type*} (candidates : Finset α) (valid : α → Prop) (price : α → ℝ) :
    IsClosed {r : ℝ | ∃ x ∈ candidates, valid x ∧ price x ≤ r} := by
  let s : Set α := {x | x ∈ candidates ∧ valid x}
  have fin : s.Finite := candidates.finite_toSet.subset (fun _ h => h.1)
  have same : {r : ℝ | ∃ x ∈ candidates, valid x ∧ price x ≤ r} =
      ⋃ x ∈ s, Ici (price x) := by
    ext r
    simp only [s,mem_setOf_eq,mem_iUnion,mem_Ici]
    exact ⟨fun ⟨x,h,g,p⟩ => ⟨x,⟨h,g⟩,p⟩,fun ⟨x,⟨h,g⟩,p⟩ => ⟨x,h,g,p⟩⟩
  rw [same]
  exact fin.isClosed_biUnion (fun _ _ => isClosed_Ici)

theorem finite_candidates {α : Type*} (candidates : Finset α) (valid : α → Prop) (price : α → ℝ)
    {scale F gap fix : ℝ}
    (inside : ∀ z : ℚ, (z:ℝ) ∈ Ioo (0:ℝ) 1 → (z:ℝ) ∉ a.cuts →
      ∃ x ∈ candidates, valid x ∧ price x ≤ (term (net F gap fix a.value) z + (debit:ℝ))*scale) :
    ∀ l ∈ a.starts, ∃ x ∈ candidates, valid x ∧ price x ≤ a.rightPrice F gap fix l * scale :=
  a.closed_offer (offer := fun r => ∃ x ∈ candidates, valid x ∧ price x ≤ r)
    (deck_closed candidates valid price) inside

end Reservations.Retention.Table
#print axioms Reservations.Retention.Table.finite_candidates
