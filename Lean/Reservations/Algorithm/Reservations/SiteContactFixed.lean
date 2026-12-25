import Reservations.SiteContactPlan
import Reservations.JointAssigned
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Physical edge indexing for the fixed assignment credit (§12) -/
noncomputable section
namespace Reservations.Assembly.ContactPlan.Placed
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {I : Type} {P : ContactPlan L I} {C : ChildTrees D}
  (E : P.Placed C)

def edge (i : I) : C.Edge := ⟨L.site (P.owner i),E.pick i⟩

theorem edge_injective : Function.Injective E.edge := E.injective

def paidAdj (i : I) := C.adj (E.edge i).1 (E.edge i).2

theorem endpoints (i : I) : (E.paidAdj i).endpoints = {P.source i,P.target i} := by
  have h : s((E.paidAdj i).U,(E.paidAdj i).V) = s(P.source i,P.target i) := E.realized i
  rw [Adjacency.endpoints,← Sym2.toFinset_mk_eq,h,Sym2.toFinset_mk_eq]

theorem credit_edge (i : I) : CreditEdge C L (E.edge i) := by
  have hsrc : P.source i ∈ (E.paidAdj i).endpoints := by rw [endpoints]; exact mem_insert_self .. 
  constructor
  · intro ha
    exact disjoint_left.mp ha hsrc (L.removed_of_step (L.in_plan _) (P.removed i))
  · intro k he
    change (E.paidAdj i).endpoints = (L.step k).ends at he
    have hs := L.no_repeat (P.removed i) (he ▸ hsrc : P.source i ∈ (L.step k).ends)
    rw [← hs,endpoints] at he
    have ht : P.target i ∈ (L.step (P.owner i)).ends := by
      rw [← he]
      exact mem_insert_of_mem (mem_singleton_self _)
    exact disjoint_left.mp (L.step (P.owner i)).disjoint_ends ht (P.remaining i)

theorem link_eq (i : I) : lowAllMass (E.paidAdj i) =
    (L.site (P.owner i)).link (P.source i) (P.target i) := by
  have h : s((E.paidAdj i).U,(E.paidAdj i).V) = s(P.source i,P.target i) := E.realized i
  rw [allMass_link]
  rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2]
    rfl
  · rw [h1,h2,Bands.Region.link_symm]
    rfl

theorem fixed_floor (i : I) {m : ℝ} (hm : m ≤ 1)
    (hl : m ≤ (L.site (P.owner i)).link (P.source i) (P.target i)) :
    (Sites.σ:ℝ)*m ≤ assignedCredit C L (E.edge i) := by
  have hs : (Sites.σ:ℝ) = (Column.b:ℝ)/Column.t*Column.rho := by
    exact_mod_cast (by decide +kernel : Sites.σ = Column.b/Column.t*Column.rho)
  have hn : (0:ℝ) ≤ Sites.σ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.σ)
  refine le_trans ?_ (assigned_floor C L (E.edge i))
  rw [← hs]
  exact mul_le_mul_of_nonneg_left (le_min hm (hl.trans_eq (E.link_eq i).symm)) hn

variable [Fintype I]

def credited := univ.image E.edge

theorem credited_valid : ∀ e ∈ E.credited, CreditEdge C L e := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact E.credit_edge i

theorem credited_eq : chargedAmount C L E.credited =
    ∑ i, L.price (P.owner i) * assignedCredit C L (E.edge i) := by
  unfold chargedAmount credited
  rw [sum_image E.edge_injective.injOn]
  rfl

end Reservations.Assembly.ContactPlan.Placed
