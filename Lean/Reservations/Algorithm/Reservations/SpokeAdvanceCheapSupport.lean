import Reservations.SpokeAdvanceCheapPlan
import Reservations.SpokeAdvanceEarlyWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Small balance forces at least one inexpensive label to a final
child, even when no individual final contact has large mass. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
namespace Cheap
variable {T : Finset (Label (n+1))} {far : Fin L.m → ℝ}
open Spokes RecursiveTSP.Pricing

theorem final_mass (hi : CheapestSpread L i) :
    1 ≤ ∑ V ∈ (L.localPlan (L.site i)).final, (L.site i).link (L.U i) V := by
  let Q := L.localPlan (L.site i)
  let s := L.step i
  have hp : s.increase (L.site i) = 0 := hi.primary.2.1.1
  have hV : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have hr := Q.primary_final_cap hx (L.in_plan i) hp hV
  change _ ≤ 1 + _ + (s.trial x).right at hr
  have hM : Q.deficit s = 2*(1+(s.trial x).z)+(s.trial x).left+(s.trial x).right -
      ((∑ V ∈ Q.final, (L.site i).link s.U V) + ∑ V ∈ Q.final, (L.site i).link s.V V) := by
    rw [deficit,ite_eq_left hp,finalMass,Incidence.Trial.H,mul_zero,add_zero]
    unfold Bands.Region.load
    rw [sum_add_distrib]
  have hu : 0 ≤ (s.trial x).left :=
    (L.site i).child_excess hx ((L.avail i).sub (L.avail i).left)
  have hf : 0.166 ≤ (s.trial x).z :=
    (show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]).trans (L.valid i).2.2.2
  have hδ : Q.deficit s < 0.039 := hi.small
  change 1 ≤ ∑ V ∈ Q.final, (L.site i).link s.U V
  linarith only [hM,hr,hu,hf,hδ]

theorem support_of_low (W : Realized L T) (hc : IsMetric c)
    (hT : Bands.Greedy L.priorityKey T) (hi : CheapestSpread L i)
    (high : 0.05 ≤ W.pairPrice i) (small : W.balance i < L.price i * 0.00319) :
    support L i := by
  let S := (L.localPlan (L.site i)).final
  let F := S.biUnion (L.contactEdges i (L.U i))
  have hp : L.Principal i := hi.primary.2.1.1
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have sub : S ⊆ (L.step i).rest := (L.localPlan _).after _ (L.in_plan i)
  have dis : (S : Set (Piece (n+1))).PairwiseDisjoint (L.contactEdges i (L.U i)) :=
    fun _ hv _ hw h => contact_apart hu (sub hv) (sub hw) h
  have mass : 1 ≤ ∑ e ∈ F, x e := by
    unfold F
    rw [sum_biUnion dis]
    exact (final_mass hi).trans_eq (sum_congr rfl fun V hv => (contact_mass hu (sub hv)).symm)
  have nonempty : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at mass
    exact (not_le.mpr zero_lt_one) mass
  have hs : F ⊆ betweenEdges (L.U i) (L.C i) := by
    intro e he
    obtain ⟨V,hv,he⟩ := mem_biUnion.mp he
    exact principal_bills hp hu (contact_billed hu (sub hv) he)
  obtain ⟨e,he,least⟩ := exists_min_image _ c nonempty
  obtain ⟨V,hv,hev⟩ := mem_biUnion.mp he
  have hup := (mem_filter.mp (mem_inter.mp hev).2).2
  have pay := W.principal_credit hT (L.layers hc) hp hu hs he least hup
  rw [W.margin_eq,min_eq_left mass,mul_one] at pay
  refine ⟨hi,V,hv,e,hev,?_⟩
  by_contra! h
  have ha : 0.004 ≤ Bands.surcharge (L.price i) (c e) := by
    rw [Bands.surcharge,le_div_iff₀ (by norm_num [Column.u])]
    refine le_trans ?_ (le_max_right ..)
    norm_num [Column.u]
    linarith only [h]
  have unit : L.price i ≤ L.adjustedUnit i := Windows.floor_ge _ _
  have low : L.price i * 0.004 ≤ W.balance i :=
    (mul_le_mul unit (le_min (by linarith only [high]) ha) (by norm_num)
      (L.adjustedUnit_pos i).le).trans pay
  linarith only [low,small,sitePrice_nonneg L i]

end Cheap
end Reservations.Assembly
#print axioms Reservations.Assembly.Cheap.support_of_low
