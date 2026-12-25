import Reservations.SpokeMultilevel
import Reservations.SpokeFrame
import Reservations.SpokeCert

/-!
# Static restoration for adaptive switches at several levels

To restore one test, choose a projection of the initial core that already
joins it together with the previous fixed restoration links. An entire
exchange may be hidden. For a visible exchange, require all links in its
reconnection graph to remain visible or to belong to the fixed frame.
This handles descendant frames before any ancestor links are restored.
-/

noncomputable section
namespace Reservations.Incidence.Plan.Interleaved.MultilevelSchedule
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1800000
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k} (D : MultilevelSchedule E)
open scoped Classical

def project (p : Label n → Prop) (M : Edges n) := M.filter p

def Ready (X : Edges n) (U : Finset (Fin n)) : Prop :=
  ∃ p : Label n → Prop, Joined (project p E.core + X) U ∧
    ∀ i, (∀ e ∈ (D.row i).spokes, ¬ p e) ∨
      ((∀ e, D.π i e ≤ D.price i → p e) ∧
        (∀ e ∈ D.N i, e ∈ X ∨ (e ∈ E.core ∧ p e)))

theorem kept_auxiliary {F : Fin k → Label n}
    {i : Fin k} {e : Label n} (he : e ∈ D.N i) (hc : e ∈ E.core) :
    ∀ t : ℕ, t ≤ i.val → e ∈ seqCur E D.step F t := by
  intro t
  induction t with
  | zero => exact fun _ => hc
  | succ t ih =>
    intro ht
    let j : Fin k := ⟨t,by omega⟩
    have lt : j < i := ht
    have ne : e ≠ seqOld E D.step F j := by
      intro h
      exact D.future j i lt _ (D.shape _ j).old (h ▸ he)
    change e ∈ seqCur E D.step F (j.val+1)
    rw [seqCur_succ]
    exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne ne).mpr (ih (by omega)))

theorem ready_join {F : Fin k → Label n} (hF : seqLegal E D.step F)
    {X : Edges n} {U : Finset (Fin n)} (ready : D.Ready X U) :
    Joined (seqCur E D.step F k + X) U := by
  obtain ⟨p,join,visible⟩ := ready
  have step (i : Fin k) :
      Preserves (project p (seqCur E D.step F i.val) + X)
        (project p (seqCur E D.step F (i.val+1)) + X) := by
    let M := seqCur E D.step F i.val
    let o := seqOld E D.step F i
    have move := D.move (D.live_at hF i)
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
          ⟨(Multiset.mem_erase_of_ne ne).mpr (D.kept_auxiliary (F := F) hn h _ le_rfl),hp⟩))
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
  have inv : ∀ t, t ≤ k → Joined (project p (seqCur E D.step F t) + X) U := by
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

open SpokeSchedule in
structure Restoration : Prop where
  piece : ∀ i, D.Ready (pieceFrame E i) (E.A i) ∧ D.Ready (pieceFrame E i) (E.B i)
  ordinary : ∀ j, D.Ready (ordinaryFrame E j) (P.U j) ∧
    D.Ready (ordinaryFrame E j) (P.W j) ∧ D.Ready (ordinaryFrame E j) (P.C j)

structure Budget (x d : Vec n) (i : Fin k) (u h s : ℝ) : Prop where
  test : E.U (D.atTest i) = E.A (D.atTest i)
  sep : Disjoint (E.A (D.atTest i)) (E.B (D.atTest i))
  allow : E.S (D.atTest i) = betweenEdges (E.A (D.atTest i)) (E.B (D.atTest i))
  bad : E.forbidden x (D.atTest i) ≤ 0.790
  excess : cutSum x (E.A (D.atTest i)) ≤ 2.283
  width : h ≤ 0.07204
  lower : 0 ≤ s
  upper : s ≤ h
  price : 0 < u
  repair : d (E.edge (D.atTest i)) ∈ Set.Icc u (u*(1+h))
  window : ∀ e ∈ (D.row i).spokes, d e ∈ Set.Icc u (u*(1+s))

/-- A single certificate for multilevel adaptive decisions and mixed
ordinary parity. All supplied hypotheses are on the initial data. -/
def cert {x d : Vec n} (u h s : Fin k → ℝ)
    (b : ∀ i, D.Budget x d i (u i) (h i) (s i)) (r : D.Restoration) :
    Grid.SpokeCert x d m k where
  template := P
  unit := u
  h := h
  s := s
  rise := fun i => SwitchesSeq.seqRise (E := E) (D.atTest i) x
  tour := by
    intro c hn hc hx unit hd
    have valid (i) := D.scheduled (b i).test (b i).sep (b i).allow (b i).bad (b i).excess
      (b i).width (b i).lower (b i).upper (b i).price (b i).repair (b i).window
    have ht := D.switches.seq_scheduled_tour hn hc hx d hd u h s valid
      (fun _ hF i => by
        simpa only [SpokeSchedule.pieceFrame,add_assoc,switches] using
          And.intro (D.ready_join hF (r.piece i).1) (D.ready_join hF (r.piece i).2))
      (fun _ hF j => by
        simpa only [SpokeSchedule.ordinaryFrame,add_assoc,switches] using
          And.intro (D.ready_join hF (r.ordinary j).1) (And.intro
            (D.ready_join hF (r.ordinary j).2.1) (D.ready_join hF (r.ordinary j).2.2)))
    rw [unit] at ht
    apply ht.mono
    unfold Grid.spokeNet
    rw [show D.switches.atTest = D.atTest from rfl]
    exact le_of_eq (by ring)

end Reservations.Incidence.Plan.Interleaved.MultilevelSchedule
