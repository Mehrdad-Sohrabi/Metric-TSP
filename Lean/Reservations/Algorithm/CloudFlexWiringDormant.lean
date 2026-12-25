import CloudFlexWiringActual
import Reservations.SpokeAdvanceCheapCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The cheap dormant contact among the simultaneous attachment choices

The algorithm may use any eligible cheap edge at a dormant site.
The same 0.0205 payment bound holds for all such choices.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open Assembly.Cheap SmallCut Flex
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

def dormantEligible (j : Dormant L) (E : Adjacency D) : Prop :=
  E.parent = L.site j.val ∧ E.U = L.U j.val ∧
  E.V ∈ (L.localPlan (L.site j.val)).final ∧
  ∃ e ∈ L.contactEdges j.val (L.U j.val) E.V, c e / L.price j.val - 1 ≤ 0.0045

theorem dormant_available (j : Dormant L) : Available (dormantEligible j) 0 := by
  obtain ⟨hv,e,he,hc⟩ := target_spec j
  have hu : L.U j.val ∈ (L.step j.val).ends := mem_insert_self ..
  have hr := (L.localPlan _).after _ (L.in_plan j.val) hv
  have hm := (L.avail j.val).sub ((L.step j.val).rest_sub hr)
  exact ⟨⟨_,_,_,L.removal_parent _ hu,hm,⟨(end_separate hu hr).1,e,he⟩⟩,
    ⟨rfl,rfl,hv,e,he,hc⟩,le_min zero_le_one ((L.site _).link_nn hx _ _)⟩

structure Dormancy (L : D.Schedules hx) where
  dest : Dormant L → Piece (n+1)
  ok : ∀ j, dest j ∈ (L.localPlan (L.site j.val)).final ∧
    ∃ e ∈ L.contactEdges j.val (L.U j.val) (dest j), c e / L.price j.val - 1 ≤ 0.0045

theorem assign_dormant {V : Dormant L → Demand}
    (hv : ∀ j, Offered (dormantEligible j) 0 (V j)) :
    ∃ B : Dormancy L, ∀ j, members (n+1) (assign (V j)).1 = L.U j.val ∧
      members (n+1) (assign (V j)).2 = B.dest j := by
  choose E hE hs ht _ using fun j => (hv j).award (dormant_available j)
  exact ⟨⟨fun j => (E j).V,fun j => (hE j).2.2⟩,fun j => ⟨(hs j).trans (hE j).2.1,ht j⟩⟩

namespace Dormancy
section Insert
variable {I : Type} (B : Dormancy L) (P : ContactPlan L I) (no : Vacant P)

def expand (no : Vacant P) : ContactPlan L (I ⊕ Dormant L) where
  owner := Sum.elim P.owner Subtype.val
  source := Sum.elim P.source (fun j => L.U j.val)
  target := Sum.elim P.target B.dest
  extra := Sum.elim P.extra (fun _ => False)
  removed := by
    rintro (j|i)
    · exact P.removed j
    exact mem_insert_self ..
  remaining := by
    rintro (j|i)
    · exact P.remaining j
    exact (L.localPlan _).after _ (L.in_plan i.val) (B.ok i).1
  adj := by
    rintro (j|i)
    · exact P.adj j
    obtain ⟨hv,e,he,_⟩ := B.ok i
    have hu : L.U i.val ∈ (L.step i.val).ends := mem_insert_self ..
    exact ⟨(end_separate hu ((L.localPlan _).after _ (L.in_plan i.val) hv)).1,e,he⟩
  regular := by
    rintro (j|i) (k|l) hj hk he hu
    · exact congrArg Sum.inl (P.regular j k hj hk he hu)
    · exact (no j ((show P.owner j = l.val from he).symm ▸ l.property)).elim
    · exact (no k ((show i.val = P.owner k from he) ▸ i.property)).elim
    exact congrArg Sum.inr (Subtype.ext he)
  separate := by
    rintro (j|i) (k|l) hj he hu
    · exact congrArg Sum.inl (P.separate j k hj he hu)
    · exact (no j ((show P.owner j = l.val from he).symm ▸ l.property)).elim
    · exact False.elim hj
    exact False.elim hj

def restrict (G : (B.expand P no).Placed C) : P.Placed C where
  pick j := G.pick (.inl j)
  injective := fun i j h => Sum.inl.inj (G.injective (a₁:=.inl i) (a₂:=.inl j) h)
  realized j := G.realized (.inl j)

theorem preserves (k : Fin L.m) (h : P.onlyOne k) : (B.expand P no).onlyOne k := by
  rintro (j|i) (r|l) hj hr
  · exact congrArg Sum.inl (h j r hj hr)
  · have eq : P.owner j = l.val := hj.trans hr.symm
    exact (no j (eq.symm ▸ l.property)).elim
  · have eq : P.owner r = i.val := hr.trans hj.symm
    exact (no r (eq.symm ▸ i.property)).elim
  exact congrArg Sum.inr (Subtype.ext (hj.trans hr.symm))

end Insert

section Insert
variable {I : Type} {B : Dormancy L} {P : ContactPlan L I} {no : Vacant P}
theorem lower (G : (B.expand P no).Placed C) (j : Dormant L) :
    0.0205 ≤ assignedCredit C L (G.edge (.inr j)) := by
  obtain ⟨_,e,he,low⟩ := B.ok j
  let A := G.paidAdj (.inr j)
  have ends : s(A.U,A.V) = s(L.U j.val,B.dest j) := G.realized (.inr j)
  have eq : betweenEdges (L.U j.val) (B.dest j) = A.labels := by
    rw [Adjacency.labels]
    rcases Sym2.eq_iff.mp ends with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
    rw [h₁,h₂,Bands.Region.swap_between]
  have cheap : assignedPremium C (G.edge (.inr j)) ≤ 0.0045 := by
    have mem : e ∈ A.labels := eq ▸ (mem_inter.mp he).1
    exact (sub_le_sub (div_le_div_of_nonneg_right (A.cheapest.2 _ mem)
      (sitePrice_nonneg L j.val)) le_rfl).trans low
  have nn : 0 ≤ min 1 (lowAllMass A) := le_min zero_le_one (sum_nonneg fun e _ => hx.1 e)
  have hn := mul_nonneg nn (assigned_range C (G.edge (.inr j))).1
  have bound : (0.0205:ℝ) ≤ (Column.b:ℝ)/Column.t*((rho:ℝ)-0.0045) := by
    have h := Grid.sc_le (by decide +kernel : 205/10000 ≤ Column.b/Column.t*(rho-45/10000))
    push_cast at h
    linarith only [h]
  rw [assignedCredit]
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ path_b_nonneg)
  change _ ≤ (rho:ℝ) - (1 - min 1 (lowAllMass A)) * _
  linarith only [hn,cheap]

def bonusSet (G : (B.expand P no).Placed C) : Finset C.Edge :=
  univ.image (fun j : Dormant L => G.edge (.inr j))

theorem valid_bonusSet (G : (B.expand P no).Placed C) :
    ∀ e ∈ bonusSet G, CreditEdge C L e := by
  intro e he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact G.credit_edge (.inr j)

theorem extra_charge (G : (B.expand P no).Placed C) :
    (∑ i, take L i) ≤ chargedAmount C L (bonusSet G) := by
  have hinj : Function.Injective (fun j : Dormant L => G.edge (.inr j)) :=
    fun _ _ he => Sum.inr.inj (G.edge_injective he)
  have hs : (∑ i, take L i) = ∑ j : Dormant L, L.price j.val * 0.0205 := by
    rw [← sum_subtype (univ.filter (support L)) (fun i => by simp)
      (fun i => L.price i * 0.0205),sum_filter]
    rfl
  rw [hs,chargedAmount,bonusSet,sum_image hinj.injOn]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (lower G j) (sitePrice_nonneg L j.val)


end Insert
end Dormancy
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.assign_dormant
#print axioms Reservations.Paper.Attach.Dormancy.extra_charge
