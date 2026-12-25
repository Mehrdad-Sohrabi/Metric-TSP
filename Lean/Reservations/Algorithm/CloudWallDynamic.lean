import CloudWallCore
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A physical choice of each triple is enough. Every later state is
charged using the triple actually printed for that state. -/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved.MultilevelSchedule
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 10300
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

structure Rule (D : MultilevelSchedule E) where
  step : RecursiveTSP.Pricing.Edges n → Fin k → Triple n
  shape : ∀ M i, D.Shape i (step M i)
  live : ∀ {M : RecursiveTSP.Pricing.Edges n} {i : Fin k}, D.Live i.val M → D.Move M i (step M i)

namespace Rule
variable {D : MultilevelSchedule E} (S : D.Rule)
theorem move {M : RecursiveTSP.Pricing.Edges n} {i : Fin k} (live : D.Live i.val M) :
    D.Move M i (S.step M i) := S.live live

theorem live_seq {F : Fin k → Label n} (hF : seqLegal E S.step F) :
    ∀ t, t ≤ k → D.Live t (seqCur E S.step F t) := by
  intro t
  induction t with
  | zero => exact fun _ => D.initial
  | succ t ih =>
    intro ht
    let i : Fin k := ⟨t, by omega⟩
    have h : D.Live i.val (seqCur E S.step F i.val) := ih (by omega)
    change D.Live (i.val+1) (seqCur E S.step F (i.val+1))
    rw [seqCur_succ]
    exact D.next_live h (S.move h) (hF i)

theorem live_at {F : Fin k → Label n} (hF : seqLegal E S.step F) (i : Fin k) :
    D.Live i.val (seqCur E S.step F i.val) := S.live_seq hF _ i.isLt.le

/-- Every legal exchange sequence yields the dynamic witnesses for
`MixedSwitches` without assuming a distinguished good contact in a
branch view of *each* future core. -/
def switches : MixedSwitches E where
  step := S.step
  atTest := D.atTest
  remaining := D.remaining
  mem := fun F hF i => (S.move (S.live_at hF i)).mem
  reconnect := by
    intro F hF i u v he
    let M := seqCur E S.step F i.val
    have live := S.live_at hF i
    have move := S.move live
    obtain ⟨a,b,hab,hu,hv⟩ := move.reconnect (F i) (hF i) u v he
    have le : support (D.subgraph M i (S.step M i).1) ≤
        support (M.erase (S.step M i).1 + fixedLinks E) := by
      apply supp_le
      intro f hf
      rcases Multiset.mem_add.mp hf with h|h
      · exact D.fixed_erase live move.toShape.old _ h
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mp h).1)
    exact ⟨a,b,hab,hu.mono le,hv.mono le⟩
  first := by
    intro F i
    have h := S.shape (seqCur E S.step F i.val) i
    exact (D.test i _ h.near_mem).mpr (congrArg (D.row i).contact h.near)
  second := by
    intro F i
    have h := S.shape (seqCur E S.step F i.val) i
    exact fun h' => h.different ((D.test i _ h.far).mp h')
  nondiag := fun F i => (D.row i).nondiagonal (S.shape (seqCur E S.step F i.val) i).far
  later := by
    intro F j i hj
    have h := S.shape (seqCur E S.step F i.val) i
    exact ⟨D.earlier i j hj _ h.old,D.earlier i j hj _ h.near_mem,D.earlier i j hj _ h.far⟩
  after := D.after
  before := by
    intro F i j le v hv
    have h := S.shape (seqCur E S.step F j.val) j
    have off := D.before i j le v hv
    exact ⟨off _ h.old,off _ h.near_mem,off _ h.far⟩

/-- The switch reward hypotheses only require a static price window on
the available spokes, even though the branch is chosen dynamically. -/
theorem scheduled {x d : Vec n} {i : Fin k} {u h s : ℝ}
    (test : E.U (D.atTest i) = E.A (D.atTest i)) (sep : Disjoint (E.A (D.atTest i)) (E.B (D.atTest i)))
    (allow : E.S (D.atTest i) = betweenEdges (E.A (D.atTest i)) (E.B (D.atTest i)))
    (bad : E.forbidden x (D.atTest i) ≤ 0.790) (excess : cutSum x (E.A (D.atTest i)) ≤ 2.283)
    (width : h ≤ 0.07204) (lower : 0 ≤ s) (upper : s ≤ h) (price : 0 < u)
    (repair : d (E.edge (D.atTest i)) ∈ Set.Icc u (u*(1+h)))
    (window : ∀ e ∈ (D.row i).spokes, d e ∈ Set.Icc u (u*(1+s))) :
    S.switches.SeqScheduled i x d u h s where
  test := test
  separate := sep
  allowed := allow
  bad := bad
  excess := excess
  width := width
  lower := lower
  upper := upper
  price := price
  low := repair.1
  repair := repair.2
  old_price := fun F _ => (window _ (S.shape (seqCur E S.step F i.val) i).old).1
  near_price := fun F => (window _ (S.shape (seqCur E S.step F i.val) i).near_mem).2
  far_price := fun F => (window _ (S.shape (seqCur E S.step F i.val) i).far).2

theorem kept_auxiliary {F : Fin k → Label n}
    {i : Fin k} {e : Label n} (he : e ∈ D.N i) (hc : e ∈ E.core) :
    ∀ t : ℕ, t ≤ i.val → e ∈ seqCur E S.step F t := by
  intro t
  induction t with
  | zero => exact fun _ => hc
  | succ t ih =>
    intro ht
    let j : Fin k := ⟨t,by omega⟩
    have lt : j < i := ht
    have ne : e ≠ seqOld E S.step F j := by
      intro h
      exact D.future j i lt _ (S.shape _ j).old (h ▸ he)
    change e ∈ seqCur E S.step F (j.val+1)
    rw [seqCur_succ]
    exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne ne).mpr (ih (by omega)))

theorem ready_join {F : Fin k → Label n} (hF : seqLegal E S.step F)
    {X : RecursiveTSP.Pricing.Edges n} {U : Finset (Fin n)} (ready : D.Ready X U) :
    Joined (seqCur E S.step F k + X) U := by
  obtain ⟨p,join,visible⟩ := ready
  have step (i : Fin k) :
      Preserves (project p (seqCur E S.step F i.val) + X)
        (project p (seqCur E S.step F (i.val+1)) + X) := by
    let M := seqCur E S.step F i.val
    let o := seqOld E S.step F i
    have move := S.move (S.live_at hF i)
    have ho : o ∈ M := move.mem
    have hin : o ∈ (D.row i).spokes := move.toShape.old
    have hnext : F i ∈ (D.row i).spokes := move.toShape.candidate (hF i)
    rw [seqCur_succ]
    change Preserves (project p M + X) (project p (F i ::ₘ M.erase o) + X)
    conv_lhs => rw [← Multiset.cons_erase ho]
    rcases visible i with off|⟨on,fixed⟩
    · unfold project
      rw [Multiset.filter_cons_of_neg _ (off _ hin),Multiset.filter_cons_of_neg _ (off _ hnext)]
      exact preserves_of_sub fun _ h => h
    have old : p o := on o (D.low i _ hin)
    have new : p (F i) := on _ (D.low i _ hnext)
    let B := project p (M.erase o) + X
    have cut : support (D.subgraph M i o) ≤ support B := by
      apply supp_le
      intro e he
      rcases Multiset.mem_add.mp he with hn|ht
      · rcases fixed e hn with h|⟨h,hp⟩
        · exact Multiset.mem_add.mpr (.inr h)
        have ne : e ≠ o := fun heq => D.internal i _ hn (heq.symm ▸ (D.row i).crosses hin)
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr
          ⟨(Multiset.mem_erase_of_ne ne).mpr (S.kept_auxiliary (F := F) hn h _ le_rfl),hp⟩))
      · obtain ⟨he',hl⟩ := Multiset.mem_filter.mp ht
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr ⟨he',on _ hl⟩))
    unfold project
    rw [Multiset.filter_cons_of_pos _ old,Multiset.filter_cons_of_pos _ new,
      Multiset.cons_add,Multiset.cons_add]
    have hm : o ∈ o ::ₘ B := Multiset.mem_cons_self _ _
    suffices h : Preserves (o ::ₘ B) (F i ::ₘ (o ::ₘ B).erase o) by
      rw [Multiset.erase_cons_head] at h
      exact h
    apply exchange_preserves hm
    intro u v hv
    obtain ⟨a,b,hab,hu,hv'⟩ := move.reconnect (F i) (hF i) u v hv
    rw [Multiset.erase_cons_head]
    exact ⟨a,b,hab,hu.mono cut,hv'.mono cut⟩
  have inv : ∀ t, t ≤ k → Joined (project p (seqCur E S.step F t) + X) U := by
    intro t
    induction t with
    | zero => exact fun _ => join
    | succ t ih =>
      intro ht
      exact (step ⟨t,ht⟩).joined (ih (by omega))
  refine (preserves_of_sub ?_).joined (inv k le_rfl)
  intro e he
  rcases Multiset.mem_add.mp he with h|h
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mp h).1)
  · exact Multiset.mem_add.mpr (.inr h)

variable {q : Reservations.Prices n} {es : Paper.Cable.Rows} {rows : List Paper.Cable.Source}
theorem core_charged {x : Vec n} (hn : 3 ≤ n) (hc : Reservations.Metric q) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, realCost q e ≤ d e)
    (u h s : Fin k → ℝ) (b : ∀ i, D.Budget x d i (u i) (h i) (s i)) (r : D.Restoration)
    (w : S.switches.Printed (realCost q) es rows) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ (cost d (beforeRepairs E) - ordinarySavings P x d -
      treeCorrection E x D.atTest u h + lpCost (realCost q) x / 2 - switchBonus u h s) := by
    have valid (i) := S.scheduled (b i).test (b i).sep (b i).allow (b i).bad (b i).excess
      (b i).width (b i).lower (b i).upper (b i).price (b i).repair (b i).window
    exact S.switches.core_charged hn hc hx d hd u h s valid w
      (fun _ hF i => by
        simpa only [SpokeSchedule.pieceFrame,add_assoc,switches] using
          And.intro (S.ready_join hF (r.piece i).1) (S.ready_join hF (r.piece i).2))
      (fun _ hF j => by
        simpa only [SpokeSchedule.ordinaryFrame,add_assoc,switches] using
          And.intro (S.ready_join hF (r.ordinary j).1) (And.intro
            (S.ready_join hF (r.ordinary j).2.1) (S.ready_join hF (r.ordinary j).2.2)))

end Rule

/-- Extend a trajectory of physical exchanges to a rule on all states.
Values at unreachable states never enter the price. -/
def recorded (D : MultilevelSchedule E) (t : Fin k → Triple n) : D.Rule where
  step M i := if D.Move M i (t i) then t i else D.step M i
  shape M i := by
    split
    · rename_i h
      exact h.toShape
    · exact D.shape M i
  live live := by
    split
    · assumption
    · exact D.move live

theorem recorded_eq {D : MultilevelSchedule E} {t : Fin k → Triple n}
    {i : Fin k} {M : RecursiveTSP.Pricing.Edges n} (valid : D.Move M i (t i)) :
    (D.recorded t).step M i = t i := by
  change (if D.Move M i (t i) then t i else D.step M i) = _
  exact ite_eq_left valid

end Reservations.Incidence.Plan.Interleaved.MultilevelSchedule
#print axioms Reservations.Incidence.Plan.Interleaved.MultilevelSchedule.Rule.core_charged
#print axioms Reservations.Incidence.Plan.Interleaved.MultilevelSchedule.recorded_eq
