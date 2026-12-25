import CloudCoverFairRoute
import CloudCoverFairReachLive
import Reservations.PaperZeroPath
import Reservations.TransferPathFacts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! An edge with a positive payment either carries positive flow in
the type-zero route or joins represented type-one owners. The latter
set has size at most two, by the path geometry and uniqueness of slots. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer Transfer.ZeroData
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8900

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {T : ZeroData Z} {j k i : J} {b : Bool} {x : Mask A} {s : J → Bool}

def sharedEdges (Z : D.Family) (j : J) :=
  univ.filter fun r : J × J × Bool => siteEdge D j r.1 r.2 ∧ FixedShares.Adj Z j r.1

theorem shared_card (hh : D.Distinct) (geo : FixedShares.PathFacts Z) (j : J) :
    (sharedEdges Z j).card ≤ 2 := by
  let N := univ.filter (FixedShares.Adj Z j)
  have sz : N.card ≤ 2 := by
    by_contra! bad
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp bad
    exact geo.degree_two (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 ab bc ac
  refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans sz
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.2⟩
  intro r hr t ht e
  have a := (mem_filter.mp (show r ∈ sharedEdges Z j from hr)).2.1.2
  have d := (mem_filter.mp (show t ∈ sharedEdges Z j from ht)).2.1.2
  rw [e] at a
  have h := D.slot_unique hh (add_left_cancel (a.symm.trans d))
  exact Prod.ext e (Prod.ext h.1 h.2)

theorem edge_pos (reg : D.Regular) (Z : D.Family) (T : ZeroData Z)
    (a : live Z j k i b x s) (z : zeroOwner D j ∨ zeroOwner D k) :
    0 < T.edge j k (i,b) := by
  have site : siteEdge D j k (i,b) := ⟨a.1,a.2.1.2.2.1⟩
  rw [ZeroData.edge,ite_eq_left site]
  split
  · exact lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (mass_pos reg a)) (T.pos j))
      (le_max_left _ _)
  norm_num

variable (R : T.routeData.Route) (c : PathHall.Room J)
    (p : ((T.fixed R).schedule c).scheme.Route)

def tableOf := ((T.fixed R).schedule c).table p

theorem initial_off (a : live Z j k i b x s)
    (z : zeroOwner D j ∨ zeroOwner D k) (off : R.part j k (i,b) = 0)
    (C B : Bool) : (tableOf R c p).fee j k i b C B = 0 := by
  have site : siteEdge D j k (i,b) := ⟨a.1,a.2.1.2.2.1⟩
  have rev : ¬boundary D k j (i,b) := by
    intro h
    linarith only [T.part_small R h,R.complement j k (i,b),off]
  have nf : ¬StateTable.forced D k := by
    intro forced
    have nk : ¬zeroOwner D k := fun h => h.1 (forced_repr forced)
    exact rev ⟨nk,z.resolve_right nk,(siteEdge_symm _ _ _ _).mp site⟩
  have ns : ¬FixedShares.shared Z j k := by
    intro h
    exact z.elim (fun h₁ => h₁.1 (represented_one h.1)) (fun h₂ => h₂.1 (represented_one h.2))
  have ns' := mt (FixedShares.shared_symm Z k j).mp ns
  have fix : (T.fixed R).val j k i b C B = 0 := by
    change T.initial R j k (i,b) C B = 0
    unfold ZeroData.initial
    simp [rev,off]
  simp only [StateTable.fee,ite_eq_right nf,tableOf,Schedule.table,Schedule.portion,
    Schedule.width,FixedShares.schedule,FixedShares.portion,ite_eq_right ns,ite_eq_right ns',
    (T.fixed R).complement,sub_self,zero_mul,add_zero,fix]
  <;> have h := (T.fixed R).complement j k i b C B
  <;> rw [fix,zero_add] at h
  <;> simp [h]

theorem payment_support (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (mj : ¬Transfer.unmarked D j)
    (h : 0 < (tableOf R c p).payment j (k,i,b) x s) :
    (k,i,b) ∈ Grid.Support R j ∪ sharedEdges Z j := by
  have a : live Z j k i b x s := by
    by_contra no
    simp [StateTable.payment,ind,no] at h
  have site : siteEdge D j k (i,b) := ⟨a.1,a.2.1.2.2.1⟩
  by_cases z : zeroOwner D j ∨ zeroOwner D k
  · have pos : 0 < R.part j k (i,b) := by
      by_contra! low
      have off := low.antisymm (R.bounds j k (i,b)).1
      simp only [StateTable.payment] at h
      rw [initial_off R c p a z off,mul_zero] at h
      exact h.false
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mul_pos (edge_pos reg Z T a z) pos⟩)
  have mk : ¬Transfer.unmarked D k := fun u => mj (fun m hm => u m (hm.trans a.1.symm))
  have left : D.Represented (D.mark j) := by
    by_contra no
    exact z (.inl ⟨no,mj⟩)
  have right : D.Represented (D.mark k) := by
    by_contra no
    exact z (.inr ⟨no,mk⟩)
  have sh : FixedShares.shared Z j k :=
    ⟨peer_one reg hh ex Z right left ((siteEdge_symm _ _ _ _).mp site),
     peer_one reg hh ex Z left right site⟩
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,site,(i,b),?_⟩)
  rw [FixedShares.demand,ite_eq_left sh]
  exact mul_pos (by norm_num) (mass_pos reg a)

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.payment_support
