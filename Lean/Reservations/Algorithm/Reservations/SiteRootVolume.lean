import Reservations.SiteHeadTraffic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Exact clearing volume at a root child
A paid edge touches at most one child containing the root. The
incident volume is the actual sum on this edge set and is bounded
by the whole cut without a degree assumption.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1
set_option maxHeartbeats 4100000
set_option maxRecDepth 5300
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝕀" => Fin (Fintype.card C.Edge)

include hx in
theorem incident_out (j : 𝕀) (U : Piece n) :
    edgeCredit U (adjOf C j) (fun _ => True) ≤
      linkOut C 𝔼 hc hK (T := T) j U U := by
  let A := adjOf C j
  have heq : edgeCredit U A (fun _ => True) =
      if U = A.U ∨ U = A.V then volume A else 0 := by
    have hne := A.adjacent.ne
    by_cases h : U = A.U
    · subst U
      simp [edgeCredit,hne.symm]
    by_cases h' : U = A.V
    · subst U
      simp [edgeCredit,hne]
    simp [edgeCredit,h,h',Ne.symm h,Ne.symm h']
  rw [heq]
  split
  · rename_i hu
    have hm := paid_volume C 𝔼 hc hK (T := T) j
    rw [ite_eq_left (every_accept _)] at hm
    refine hm.symm.trans_le ?_
    change (∑ e, portionAt (T := T) C 𝔼 hc hK (Fin.castAdd _ j) e) ≤ _
    refine sum_le_sum fun e _ => ?_
    split
    · exact le_rfl
    rename_i h
    apply not_lt.mp
    intro he
    obtain ⟨a,ha,b,hb,rfl⟩ := paid_between C 𝔼 hc hK j he
    rcases hu with rfl|rfl
    · exact h ⟨a,ha,b,fun h' => disjoint_left.mp A.sep h' hb,rfl⟩
    exact h ⟨b,hb,a,fun h' => disjoint_left.mp A.sep ha h',Sym2.eq_swap⟩
  exact linkOut_nonneg C 𝔼 hc hK _ _ _

include hx hc hK T in
theorem inbound_cut (U : Piece n) : inbound C U ≤ cutSum x U := by
  have h := sum_linkOut_le C 𝔼 hc hK (T := T) U U
  rw [outMass_self] at h
  exact (sum_le_sum fun j _ => incident_out C (hx := hx) hc hK (T := T) j U).trans h

theorem edge_sum (side : Adjacency d → Piece n → Prop) (w : Piece n → ℝ) :
    (∑ U ∈ members c, arrival hc d.u U * (w U * atChild C side U)) =
    ∑ j : 𝕀, (adjOf C j).parent.price *
      (w (adjOf C j).U * (if side (adjOf C j) (adjOf C j).V then volume (adjOf C j) else 0) +
       w (adjOf C j).V * (if side (adjOf C j) (adjOf C j).U then volume (adjOf C j) else 0)) := by
  let f (A : Adjacency d) :=
    A.parent.price * (w A.U * (if side A A.V then volume A else 0) +
                      w A.V * (if side A A.U then volume A else 0))
  rw [← Grid.sum_children hc d (fun U => w U * atChild C side U),paid_sum C f]
  refine sum_congr rfl fun P _ => ?_
  have he : (∑ U ∈ P.children, P.price * (w U * atChild C side U)) =
      ∑ U ∈ P.children, ∑ e : ↥(C.tree P), P.price * (w U * edgeCredit U (C.adj P e) (side (C.adj P e))) := by
    refine sum_congr rfl fun U hU => ?_
    rw [at_child C side hU,mul_sum,mul_sum]
  rw [he,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  let A := C.adj P e
  have hu : A.U ∈ P.children := A.left
  have hv : A.V ∈ P.children := A.right
  change (∑ U ∈ P.children, P.price * (w U * edgeCredit U A (side A))) = f A
  simp only [edgeCredit,mul_add,ite_and,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,
    hu,hv,↓reduceIte]
  unfold f
  change _ = P.price * _
  simp only [mul_add,mul_ite,mul_zero]

include hx in
theorem clearing_identity :
    clearedTotal C 𝔼 hc hK (T := T) root =
    ∑ U ∈ members c, arrival hc d.u U * (if root ∈ U then 2 * inbound C U else 0) := by
  let w (U : Piece n) : ℝ := if root ∈ U then 2 else 0
  have h := edge_sum C hc (fun _ _ => True) w
  simp only [w,ite_mul,zero_mul,ite_true] at h
  unfold inbound
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [paid_volume C 𝔼 hc hK (T := T) j,ite_eq_left (every_accept _),
      paid_price C 𝔼 hc hK (T := T) j]
  by_cases hu : root ∈ (adjOf C j).U
  · have hv : root ∉ (adjOf C j).V := disjoint_left.mp (adjOf C j).sep hu
    simp only [Cleared,hu,hv,or_false,↓reduceIte]
    ring
  by_cases hv : root ∈ (adjOf C j).V <;> simp [Cleared,hu,hv] <;> ring

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.clearing_identity
