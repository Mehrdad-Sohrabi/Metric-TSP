import Reservations.SpokeAdvanceCheapContacts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The extra contact has small raw premium, so its fixed credit alone
covers the exceptional charge 0.0205. Its edge is distinct from every
original request and uses the same covering and path blocks. -/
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

section Insert
variable {I : Type} {P : ContactPlan L I} {no : Vacant P}

theorem floor (G : (extend P no).Placed C) (j : Dormant L) :
    0.0205 ≤ assignedCredit C L (G.edge (.inr j)) := by
  obtain ⟨_,e,he,low⟩ := target_spec j
  let A := G.paidAdj (.inr j)
  have ends : s(A.U,A.V) = s(L.U j.val,target j) := G.realized (.inr j)
  have eq : betweenEdges (L.U j.val) (target j) = A.labels := by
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

def links (G : (extend P no).Placed C) : Finset C.Edge :=
  univ.image (fun j : Dormant L => G.edge (.inr j))

theorem valid_links (G : (extend P no).Placed C) :
    ∀ e ∈ links G, CreditEdge C L e := by
  intro e he
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  exact G.credit_edge (.inr j)

theorem charge (G : (extend P no).Placed C) :
    (∑ i, take L i) ≤ chargedAmount C L (links G) := by
  have hinj : Function.Injective (fun j : Dormant L => G.edge (.inr j)) :=
    fun _ _ he => Sum.inr.inj (G.edge_injective he)
  have hs : (∑ i, take L i) = ∑ j : Dormant L, L.price j.val * 0.0205 := by
    rw [← sum_subtype (univ.filter (support L)) (fun i => by simp)
      (fun i => L.price i * 0.0205),sum_filter]
    rfl
  rw [hs,chargedAmount,links,sum_image hinj.injOn]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (floor G j) (sitePrice_nonneg L j.val)

end Insert

theorem cover (H : (𝒵).Selection) (ha : FarDirections L far)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (hq : LowDirections L rx q) (F : Grid.Blocks L) :
    let A := plan L rx
    ∃ (C : ChildTrees D), H.LowAdditional C (A.far far) A.inc (A.en rx) (A.pair rx) ∧
      pairFound L C (A.en rx) (A.pair rx) ∧
      ReverseCover L C ∧ (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      (∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j)) ∧
      ∃ X : Finset C.Edge, Disjoint X E.credited ∧ (∀ e ∈ X, CreditEdge C L e) ∧
        (∑ i, take L i) ≤ chargedAmount C L X := by
  intro A
  have hh := far_compatible H ht hw ha
  have hA : A.Valid H := valid H hq hw
  let P := hA.extended hh
  have no : Vacant P := vacant H hh hq hw
  obtain ⟨C,hr,hc,hm,⟨G⟩⟩ := (extend P no).reverse_mates F.optimized
  let E₀ := old P no G
  let E := originalPlacement hh (hA.restrict hh E₀)
  refine ⟨C,hA.additional hh rx E₀,hA.covered hh hl hw (fun k h => hm k (unique P no k h)),
    hr,hc,E,E.credited_valid,H.actual_portion E,links G,?_,valid_links G,charge G⟩
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  obtain ⟨k,_,hk⟩ := mem_image.mp hf
  have heq : G.edge (.inl (.inl (.inl k))) = G.edge (.inr j) := hk
  exact Sum.inl_ne_inr (G.edge_injective heq)

end Cheap
end Reservations.Assembly
#print axioms Reservations.Assembly.Cheap.cover
