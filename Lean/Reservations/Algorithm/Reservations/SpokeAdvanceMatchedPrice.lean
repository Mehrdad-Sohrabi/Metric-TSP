import Reservations.SpokeAdvanceMatchedSelection
import Reservations.SpokeAdvanceMergedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Simultaneous payment of a matching on the split components. There is
no multiplicity bound on the number of these sites in a top component. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
variable {edge : Fin L.m → Label (n+1)} {pay : Fin L.m → ℝ}

namespace Physical
variable (P : Physical W S h a b edge)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
include hT

theorem cut : (P.selection.family full).CutPass := by
  let B := P.selection
  let D := B.family full
  intro K avoid hit
  have clean : ∀ f ∈ kept W S h, f ∉ cutEdges K :=
    fun _ he => avoid _ (P.retained_base full _ he)
  have chosen : ∃ i ∈ S, edge i ∈ cutEdges K := by
    obtain ⟨j,hj⟩ := hit
    exact ⟨_,B.mem j,hj⟩
  obtain ⟨i,hi,he,separated⟩ := P.pick.pass K clean (P.covers full avoid) chosen
  have mem : i ∈ univ.image B.pick := by rw [B.image]; exact hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  refine ⟨j,he,?_⟩
  by_contra! no
  let G := D.base + {D.pair j} + {D.keepOn j} + {D.reserveOn j}
  have miss : ∀ f ∈ G, f ∉ cutEdges K := by
    intro f hf
    simp only [G,Multiset.mem_add,Multiset.mem_singleton] at hf
    rcases hf with ((hf|rfl)|rfl)|rfl
    · exact avoid _ hf
    · exact no.1
    · exact no.2.1
    · exact no.2.2
  have base : ∀ f ∈ (kept W S h).val, f ∈ G :=
    fun _ hf => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl (P.retained_base full _ hf))))))
  have pair : W.plan.a (B.pick j) ∈ G := by
    simp only [G,Multiset.mem_add,Multiset.mem_singleton]
    exact .inl (.inl (.inr rfl))
  have keep : B.rightLink full j ∈ G :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))))
  have reserve : B.leftLink full j ∈ G :=
    Multiset.mem_add.mpr (.inr (Multiset.mem_singleton.mpr rfl))
  have hu := P.active.member_joined W hT hi
    (show L.U (B.pick j) ∈ (L.step (B.pick j)).ends from mem_insert_self ..)
  have hv := P.active.member_joined W hT hi
    (show L.V (B.pick j) ∈ (L.step (B.pick j)).ends from mem_insert_of_mem (mem_singleton_self _))
  have uv := W.plan.pair (B.pick j)
  rw [W.left,W.right] at uv
  have partners := joined_union_link (joined_mono hu base) (joined_mono hv base) pair uv
  have left := anchor_to (B.first full j)
    ((P.wire _ hi).main _)
  have right := anchor_to (B.second full j) ((P.wire _ hi).mate _)
  obtain ⟨p,hp,q,hq,l⟩ := left
  obtain ⟨r,hr,s,hs,t⟩ := right
  have joinA := joined_mono (Route.joined (kept W S h) (a (B.pick j))) base
  have joinB := joined_mono (Route.joined (kept W S h) (b (B.pick j))) base
  apply separated
  apply side miss
  exact (joinA _ (center _ _) q hq).trans ((reach_of_mem reserve l).symm.trans
    ((partners p (mem_union_left _ hp) r (mem_union_right _ hr)).trans
      ((reach_of_mem keep t).trans (joinB s hs _ (center _ _)))))

theorem financed (ready : ∀ i ∈ S, ∃ Z, Ready L i h Z) : increment (P.selection.family full) ≤ offerGain W :=
  P.selection.cut_financed full (P.cut full hT) (P.stable full hT ready)

end Physical

theorem paid (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (pr : ∀ i ∈ S, Bypass.Charge W pay i)
    (ready : ∀ i ∈ S, ∃ Z, Ready L i 0.025 Z)
    (separate : (S : Set (Fin L.m)).PairwiseDisjoint (sockets L 0.025)) :
    (∑ i ∈ S, pay i) ≤ 2.51 * offerGain W := by
  have R : Active L S 0.025 :=
    ⟨by constructor <;> norm_num,fun _ hi => (pr _ hi).far,fun _ hi => from_left (ready _ hi)⟩
  obtain ⟨a,b,edge,wires,d⟩ := R.supply W hT full separate
  let P : Physical W S 0.025 a b edge := ⟨R,wires,d⟩
  let B := P.selection
  have eq : (∑ i ∈ S, pay i) = ∑ j, pay (B.pick j) := by
    change (∑ i ∈ B.sites, pay i) = _
    conv_lhs => rw [← B.image]
    exact sum_image B.reverse.injective.injOn
  have gain : (∑ j, (prices (B.family full)).gain j) ≤ offerGain W :=
    le_trans (le_add_of_nonneg_left (sum_nonneg (fun j _ => saved_nonneg (D:=B.family full) j)))
      (P.financed full hT ready)
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left gain (by norm_num : (0:ℝ) ≤ 2.51))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hi : B.pick j ∈ S := B.mem j
  have cost := Bypass.ready_cost (R.good _ hi) (full _) (at_bin (ready _ hi))
  exact Bypass.physical hc hT (pr _ hi) cost (P.location hi).2 (B.first full j) (B.second full j)

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.paid
