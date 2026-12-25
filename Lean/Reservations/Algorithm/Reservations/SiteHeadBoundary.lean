import Reservations.SiteHeadIncoming
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Arrivals at a removed cell
A live chain that reaches a removed member must start at that
member. Thus the relevant incoming bound is the volume of the
incident site links, even if the parent has a long skipped interval.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1
set_option maxHeartbeats 4200000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Piece n → ℝ) (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "D" => cellOf hn C W

def atChild (side : Adjacency d → Piece n → Prop) (U : Piece n) :=
  ∑ j : 𝕀, edgeCredit U (adjOf C j) (side (adjOf C j))

theorem at_child {U : Piece n} (side : Adjacency d → Piece n → Prop) {R : d.Region}
    (hu : U ∈ R.children) :
    atChild C side U = ∑ e : ↥(C.tree R), edgeCredit U (C.adj R e) (side (C.adj R e)) := by
  unfold atChild
  rw [paid_sum C (fun A => edgeCredit U A (side A))]
  refine sum_eq_single_of_mem R (mem_univ _) fun P _ hp => ?_
  refine sum_eq_zero fun e _ => ?_
  have h1 : (C.adj P e).U ≠ U :=
    fun h => hp (Grid.child_unique (show U ∈ P.children from h ▸ (C.adj P e).left) hu)
  have h2 : (C.adj P e).V ≠ U :=
    fun h => hp (Grid.child_unique (show U ∈ P.children from h ▸ (C.adj P e).right) hu)
  simp [edgeCredit,h1,h2]

def inbound := atChild C (fun _ _ => True)
def outbound := atChild C (fun A V => V ∈ (L.localPlan A.parent).final)

theorem inbound_nn (hx : x ∈ subtourLP n) (U : Piece n) : 0 ≤ inbound C U :=
  by
    unfold inbound atChild
    exact sum_nonneg fun j _ => edge_nn U hx (adjOf C j) (fun _ => True)

theorem inbound_at {U : Piece n} {R : d.Region} (hu : U ∈ R.children) :
    inbound C U = incomingCredit C R U := at_child C _ hu

theorem outbound_at {U : Piece n} {R : d.Region} (hu : U ∈ R.children) :
    outbound C L U = outgoingCredit C L R U := at_child C _ hu

theorem attachment_members :
    attachmentTotal C L hc hK (T := T) =
    ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * (inbound C U + outbound C L U) := by
  rw [total_members]
  let f (U : Piece n) := if U ∈ L.removals then inbound C U + outbound C L U else 0
  calc
    _ = ∑ P : d.Region, ∑ U ∈ P.children, P.price * f U := by
      refine sum_congr rfl fun P _ => ?_
      rw [mul_sum,show P.children ∩ L.removals = P.children.filter (· ∈ L.removals) by
        ext; simp,sum_filter]
      refine sum_congr rfl fun U hu => ?_
      simp only [f,inbound_at C hu,outbound_at C L hu,mul_ite,mul_zero]
    _ = _ := by
      rw [Grid.sum_children hc d f,
        show members c ∩ L.removals = (members c).filter (· ∈ L.removals) by ext; simp,sum_filter]
      exact sum_congr rfl fun U _ => by simp only [f,mul_ite,mul_zero]

theorem removed_starts (hw : PrefersRemaining C L W) (j : 𝕀) (b : Bool)
    (i : ℕ) (h : (D j b i).val ∈ L.removals) :
    sideOf (adjOf C j) b = (D j b i).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hnext : D j b (i+1) = (𝔽).freeNext (W j b) (D j b i) := Family.freeSeq_succ _ _
    by_cases he : ((𝔽).children (D j b i)).Nonempty
    · have hv : D j b (i+1) ∈ (𝔽).children (D j b i) := by
        rw [hnext]
        exact Family.freeNext_child he
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
      have hc' := L.removal_parent k hk
      obtain ⟨B,hB,heB⟩ := region_node_child hn (L.site k) hc'
      have hB' : D j b (i+1) ∈ (𝔽).children (regionNode hn (L.site k)) :=
        (Subtype.ext heB : B = D j b (i+1)) ▸ hB
      have hP := same_parent hv hB'
      have hf := stays_final hn C L W j b (L.site k) hw (i := i) (congrArg Subtype.val hP)
      exact ((L.final_iff_not_removed hc').mp hf h).elim
    rw [hnext,Family.freeNext,dite_eq_right he] at h ⊢
    exact ih h

theorem enters_volume (j : 𝕀) (U : Piece n) :
    linkOut C 𝔼 hc hK (T := T) j U U ≤ volume (adjOf C j) := by
  have h := paid_volume C 𝔼 hc hK (T := T) j
  rw [ite_eq_left (every_accept _)] at h
  refine le_trans ?_ h.le
  change _ ≤ ∑ e, ((C.fullPrescription T).links 𝔼 hc hK).portion (Fin.castAdd _ j) e
  refine sum_le_sum fun e _ => ?_
  split
  · exact le_rfl
  exact ((C.fullPrescription T).links 𝔼 hc hK).nn _ e

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.attachment_members
