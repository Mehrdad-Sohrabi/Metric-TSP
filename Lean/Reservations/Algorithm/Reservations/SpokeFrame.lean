import Reservations.AnchoredSpokes

/-!
# Restoration using static data for the scheduled exchanges

A restoration stage has a fixed multiset of previously restored labels,
called its frame here. The proof gives two sufficient initial conditions
for each joined set. Either the set has a path system using only stable
labels and its frame, or this frame together with the stable labels joins
all endpoints of the auxiliary graph used for the exchange invariant.
The latter condition is convenient after the piece repairs, and the
former condition applies to the endpoints of those repairs themselves.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved.SpokeSchedule
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1900000
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k} (D : SpokeSchedule E)

open Classical in
def stable := E.core.filter fun e => ∀ i, e ∉ (D.row i).spokes

theorem stable_kept (F : Fin k → Label n) :
    ∀ t, t ≤ k → ∀ e ∈ D.stable, e ∈ seqCur E D.step F t := by
  intro t
  induction t with
  | zero =>
    intro _ e he
    exact (Multiset.mem_filter.mp he).1
  | succ t ih =>
    intro ht e he
    let i : Fin k := ⟨t,by omega⟩
    have hne : e ≠ seqOld E D.step F i := by
      rintro rfl
      exact (Multiset.mem_filter.mp he).2 i (D.shape _ _).old
    change e ∈ seqCur E D.step F (i.val+1)
    rw [seqCur_succ]
    exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hne).mpr (ih (by omega) _ he))

/-- Each replacement reconnects through the scheduled price, so it also
preserves all cut tests after adding just the auxiliary labels `N`. -/
theorem preserves_aux {F : Fin k → Label n} (hF : seqLegal E D.step F) :
    ∀ t, t ≤ k → Preserves (E.core + D.N) (seqCur E D.step F t + D.N) := by
  intro t
  induction t with
  | zero => exact fun _ _ hn => hn
  | succ t ih =>
    intro ht
    let i : Fin k := ⟨t,by omega⟩
    let M := seqCur E D.step F i.val
    let o := seqOld E D.step F i
    have move := D.move (D.live_at hF i)
    have ho : o ∈ M := move.mem
    have eq : seqCur E D.step F (i.val+1) + D.N = F i ::ₘ ((M+D.N).erase o) := by
      rw [seqCur_succ,Multiset.erase_add_left_pos _ ho,Multiset.cons_add]
    change Preserves _ (seqCur E D.step F (i.val+1) + D.N)
    rw [eq]
    refine (ih (by omega)).trans ?_
    apply exchange_preserves (Multiset.mem_add.mpr (.inl ho))
    intro u v huv
    obtain ⟨a,b,hab,hu,hv⟩ := move.reconnect (F i) (hF i) u v huv
    have le : support (D.subgraph M i o) ≤ support ((M + D.N).erase o) := by
      rw [Multiset.erase_add_left_pos _ ho]
      apply supp_le
      intro e he
      rcases Multiset.mem_add.mp he with h|h
      · exact Multiset.mem_add.mpr (.inr h)
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mp h).1)
    exact ⟨a,b,hab,hu.mono le,hv.mono le⟩

def Ready (X : Edges n) (U : Finset (Fin n)) : Prop :=
  Joined (D.stable + X) U ∨ Preserves D.N (D.stable + X)

/-- In both cases the test set is joined after any legal sequence of exchanges. -/
theorem ready_join {F : Fin k → Label n} (hF : seqLegal E D.step F)
    {X : Edges n} {U : Finset (Fin n)} (h : D.Ready X U) (hU : Joined (E.core + X) U) :
    Joined (seqCur E D.step F k + X) U := by
  have kept : Preserves (D.stable + X) (seqCur E D.step F k + X) :=
    (preserves_of_sub (D.stable_kept F k le_rfl)).add X
  rcases h with h|h
  · exact kept.joined h
  have aux := h.trans kept
  have all : Preserves (E.core + X) (seqCur E D.step F k + X) := by
    intro A hA e he
    rcases Multiset.mem_add.mp he with hc|hx
    · apply D.preserves_aux hF k le_rfl A _ _ (Multiset.mem_add.mpr (.inl hc))
      intro f hf
      rcases Multiset.mem_add.mp hf with hm|hn
      · exact hA _ (Multiset.mem_add.mpr (.inl hm))
      · exact aux A hA f hn
    · exact hA _ (Multiset.mem_add.mpr (.inr hx))
  exact all.joined hU

def pieceFrame (E : Interleaved P k) (i : Fin k) :=
  copies (Iio i) E.edge +
    copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
    copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b

def ordinaryFrame (E : Interleaved P k) (j : Fin m) :=
  copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
    copies (Iio j) P.a + copies (Iio j) P.b

structure Restoration : Prop where
  piece : ∀ i, D.Ready (pieceFrame E i) (E.A i) ∧ D.Ready (pieceFrame E i) (E.B i)
  ordinary : ∀ j, D.Ready (ordinaryFrame E j) (P.U j) ∧
    D.Ready (ordinaryFrame E j) (P.W j) ∧ D.Ready (ordinaryFrame E j) (P.C j)

structure Budget (x d : Vec n) (i : Fin k) (u h s : ℝ) : Prop where
  test : E.U i = E.A i
  sep : Disjoint (E.A i) (E.B i)
  allow : E.S i = betweenEdges (E.A i) (E.B i)
  bad : E.forbidden x i ≤ 0.790
  excess : cutSum x (E.A i) ≤ 2.283
  width : h ≤ 0.07204
  lower : 0 ≤ s
  upper : s ≤ h
  price : 0 < u
  repair : d (E.edge i) ∈ Set.Icc u (u*(1+h))
  window : ∀ e ∈ (D.row i).spokes, d e ∈ Set.Icc u (u*(1+s))

/-- The scheduled-tour conclusion from purely static hypotheses. No input
quantifies over a choice vector or over intermediate forests. -/
theorem tour {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (u h s : Fin k → ℝ)
    (b : ∀ i, D.Budget x d i (u i) (h i) (s i)) (r : D.Restoration) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
      ∑ i, u i*(h i/2*SwitchesSeq.seqRise (E := E) i x + (2-0.734)*(h i-s i)/0.734)) := by
  apply D.switches.seq_scheduled_tour hn hc hx d hd u h s
  · intro i
    exact D.scheduled (b i).test (b i).sep (b i).allow (b i).bad (b i).excess
      (b i).width (b i).lower (b i).upper (b i).price (b i).repair (b i).window
  · intro F hF i
    have h0 : Joined (E.core + pieceFrame E i) (E.A i) ∧
        Joined (E.core + pieceFrame E i) (E.B i) := by
      simpa only [pieceFrame, add_assoc] using E.joined i
    have p := D.ready_join hF (r.piece i).1 h0.1
    have q := D.ready_join hF (r.piece i).2 h0.2
    simpa only [pieceFrame, switches, add_assoc] using And.intro p q
  · intro F hF j
    have h0 : Joined (E.core + ordinaryFrame E j) (P.U j) ∧
        Joined (E.core + ordinaryFrame E j) (P.W j) ∧
        Joined (E.core + ordinaryFrame E j) (P.C j) := by
      simpa only [ordinaryFrame, add_assoc] using E.parts j
    have p := D.ready_join hF (r.ordinary j).1 h0.1
    have q := D.ready_join hF (r.ordinary j).2.1 h0.2.1
    have r' := D.ready_join hF (r.ordinary j).2.2 h0.2.2
    simpa only [ordinaryFrame, switches, add_assoc] using And.intro p (And.intro q r')

end Reservations.Incidence.Plan.Interleaved.SpokeSchedule
