import Reservations.CloudWallKeys
import Reservations.FixedSpokeContact
import Reservations.ExchangeExists

/-!
# A fixed contact and an adaptive branch for the exchanges of Section 11.3

The contact-order example considered in `ExchangeExists` has no schedule or
weights. With the actual numerical hypotheses, `Spokes.fixed_contact` lets us
choose the contact before making any exchanges. The tree spoke to replace
may still depend on earlier choices.

The inputs below describe the *initial* forest and how the scheduled pieces
sit in a fixed interleaving of ordinary decisions. The proof keeps track of
both reachability and the actual tree spokes crossing each future piece. It
establishes a `SwitchesSeq` without assuming the existence of exchanges in
the evolving graph. Labels may have endpoints in nonsingleton children.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1500000

/-- The available spokes at one scheduled price. The index `contact` identifies
a child, which can contain more than one underlying vertex. -/
structure SpokeRow (n : ℕ) where
  piece : Finset (Fin n)
  spokes : Finset (Label n)
  foot : Label n → Fin n
  tip : Label n → Fin n
  contact : Label n → Fin n
  ends : ∀ e ∈ spokes, e = s(foot e, tip e)
  inside : ∀ e ∈ spokes, foot e ∈ piece
  outside : ∀ e ∈ spokes, tip e ∉ piece
  d : ℕ
  pos : 0 < d
  tree : Fin d → Label n
  anchor : ∀ j, tree j ∈ spokes
  good : Fin n → Prop
  w : Label n → ℝ
  L : ℝ
  nonneg : 0 ≤ L
  weights : ∀ e ∈ spokes, 0 ≤ w e
  cap : ∀ v, ∑ e ∈ spokes.filter (fun e => contact e = v), w e ≤ 0.367
  bad : ∀ T ⊆ spokes, (∀ e ∈ T, ¬ good (contact e)) → ∑ e ∈ T, w e ≤ 0.734 + L
  schedule : 0.734 * d + L < ∑ e ∈ spokes, w e

variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

namespace SpokeRow
variable (R : SpokeRow n)

theorem pin_exists :
    ∃ e ∈ R.spokes, R.good (R.contact e) ∧
      ((∀ j, R.contact e ≠ R.contact (R.tree j)) ∨
        (R.d = 1 ∧ ∃ f ∈ R.spokes, R.contact f ≠ R.contact e)) :=
  Reservations.Spokes.fixed_contact R.spokes (fun j => R.contact (R.tree j))
    R.contact R.w R.good R.pos R.nonneg R.weights R.cap R.bad R.schedule

open scoped Classical
/-- Select the least admissible actual contact. -/
def pinCandidates : Finset (Label n) :=
  R.spokes.filter fun e => R.good (R.contact e) ∧
      ((∀ j, R.contact e ≠ R.contact (R.tree j)) ∨
        (R.d = 1 ∧ ∃ f ∈ R.spokes, R.contact f ≠ R.contact e))

theorem pin_present : R.pinCandidates.Nonempty := by
  obtain ⟨e,h,g,t⟩ := R.pin_exists
  exact ⟨e,mem_filter.mpr ⟨h,g,t⟩⟩

def pin := (exists_min_image _ Incidence.edgeCode R.pin_present).choose

theorem pin_record : R.pin ∈ R.pinCandidates ∧
    ∀ e ∈ R.pinCandidates, Incidence.edgeCode R.pin ≤ Incidence.edgeCode e :=
  (exists_min_image _ Incidence.edgeCode R.pin_present).choose_spec

theorem pin_mem : R.pin ∈ R.spokes := (mem_filter.mp R.pin_record.1).1

theorem pin_good : R.good (R.contact R.pin) := (mem_filter.mp R.pin_record.1).2.1

theorem pin_cases :
    (∀ j, R.contact R.pin ≠ R.contact (R.tree j)) ∨
      (R.d = 1 ∧ ∃ f ∈ R.spokes, R.contact f ≠ R.contact R.pin) :=
  (mem_filter.mp R.pin_record.1).2.2

theorem pin_eq {e : Label n} (he : e ∈ R.pinCandidates)
    (least : ∀ z ∈ R.pinCandidates, Incidence.edgeCode e ≤ Incidence.edgeCode z) :
    R.pin = e :=
  Incidence.edgeCode_inj (le_antisymm (R.pin_record.2 _ he) (least _ R.pin_record.1))

theorem crosses {e : Label n} (he : e ∈ R.spokes) : e ∈ cutEdges R.piece := by
  rw [R.ends e he]
  exact mem_cutEdges_pair.mpr (.inl ⟨R.inside e he, R.outside e he⟩)

theorem nondiagonal {e : Label n} (he : e ∈ R.spokes) : ¬ e.IsDiag :=
  (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (R.crosses he))).2

end SpokeRow

/-- Static data. `N` consists of fixed labels used to join the pieces, and
`π` orders the adjustable labels. All reachability and cut hypotheses here
refer to the initial core only. The other conditions express the separation
from future pieces and the tests required in the given interleaving. -/
structure SpokeSchedule (E : Interleaved P k) where
  row : Fin k → SpokeRow n
  price : Fin k → ℝ
  mono : Monotone price
  π : Label n → ℝ
  N : Edges n
  fixed : ∀ e ∈ N, e ∈ E.core + fixedLinks E
  joined : ∀ i, Joined N (row i).piece
  internal : ∀ i, ∀ e ∈ N, e ∉ cutEdges (row i).piece
  low : ∀ i, ∀ e ∈ (row i).spokes, π e ≤ price i
  incident : ∀ i, ∀ e ∈ cutEdges (row i).piece, e ∈ through π (price i) E.core ↔
    ∃ j, e = (row i).tree j
  spans : ∀ i, ∀ e ∈ (row i).spokes,
    (support (N + through π (price i) E.core)).Reachable ((row i).foot e) ((row i).tip e)
  untouched : ∀ i j, i < j → ∀ e ∈ (row i).spokes, e ∉ cutEdges (row j).piece
  test : ∀ i, ∀ e ∈ (row i).spokes,
    e ∈ cutEdges (E.U i) ↔ (row i).contact e = (row i).contact (row i).pin
  earlier : ∀ i j, j < i → ∀ e ∈ (row i).spokes, e ∉ cutEdges (E.U j)
  ordinary : ∀ i j, ∀ e ∈ (row i).spokes, e ∉ cutEdges (P.U j)

namespace SpokeSchedule
variable (D : SpokeSchedule E)

/-- The same tree spokes still leave every future piece, and the same pairs
of endpoints remain connected through its scheduled price. -/
structure Live (t : ℕ) (M : Edges n) : Prop where
  fixed : ∀ e ∈ D.N, e ∈ M + fixedLinks E
  incident : ∀ i : Fin k, t ≤ i.val → ∀ e ∈ cutEdges (D.row i).piece,
    e ∈ through D.π (D.price i) M ↔ ∃ j, e = (D.row i).tree j
  reach : ∀ i : Fin k, t ≤ i.val →
    (support (D.N + through D.π (D.price i) M)).Reachable =
    (support (D.N + through D.π (D.price i) E.core)).Reachable

theorem initial : D.Live 0 E.core :=
  ⟨D.fixed, fun i _ => D.incident i, fun _ _ => rfl⟩

def subgraph (M : Edges n) (i : Fin k) (o : Label n) :=
  D.N + through D.π (D.price i) (M.erase o)

/-- Excluding the crossing tree spoke still leaves all labels avoiding the piece. -/
theorem after_erase {M : Edges n} {i : Fin k} {o : Label n}
    (ho : o ∈ cutEdges (D.row i).piece) :
    ∀ f ∈ avoiding (D.row i).piece (D.N + through D.π (D.price i) M),
      f ∈ D.subgraph M i o := by
  intro f hf
  obtain ⟨hf, ha⟩ := Multiset.mem_filter.mp hf
  rcases Multiset.mem_add.mp hf with h|h
  · exact Multiset.mem_add.mpr (.inl h)
  have hne : f ≠ o := by
    rintro rfl
    obtain ⟨p, hp, q, -, he⟩ := mem_cutEdges_iff''.mp ho
    exact ha p (by rw [he]; simp) hp
  obtain ⟨hm, hl⟩ := Multiset.mem_filter.mp h
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_filter.mpr
    ⟨(Multiset.mem_erase_of_ne hne).mpr hm, hl⟩))

/-- The last exit from the piece along a path through the scheduled price gives
a current anchor whose far end reaches the available spoke after deletion. -/
theorem branch {M : Edges n} {i : Fin k} {e : Label n}
    (live : D.Live i.val M) (he : e ∈ (D.row i).spokes) :
    ∃ b, (support (D.subgraph M i ((D.row i).tree b))).Reachable
      ((D.row i).tip ((D.row i).tree b)) ((D.row i).tip e) := by
  let R := D.row i
  have he' : (support (D.N + through D.π (D.price i) M)).Reachable
      (R.foot e) (R.tip e) := by
    rw [live.reach i le_rfl]
    exact D.spans i e he
  obtain ⟨p, hp, q, hq, hpq, path⟩ := last_exit he' (R.inside e he) (R.outside e he)
  have hc : s(p,q) ∈ cutEdges R.piece := mem_cutEdges_pair.mpr (.inl ⟨hp,hq⟩)
  have ha : s(p,q) ∈ through D.π (D.price i) M := by
    rcases Multiset.mem_add.mp hpq with h|h
    · exact (D.internal i _ h hc).elim
    · exact h
  obtain ⟨b, hb⟩ := (live.incident i le_rfl _ hc).mp ha
  have hat := R.anchor b
  have hq' : q = R.tip (R.tree b) := by
    rcases Sym2.eq_iff.mp (hb.trans (R.ends _ hat)) with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact (hq (h.symm ▸ R.inside _ hat)).elim
  refine ⟨b, ?_⟩
  rw [← hq']
  exact path.mono (supp_le (D.after_erase (R.crosses hat)))

abbrev Triple (n : ℕ) := Label n × Label n × Label n

structure Shape (i : Fin k) (t : Triple n) : Prop where
  old : t.1 ∈ (D.row i).spokes
  near : t.2.1 = (D.row i).pin
  far : t.2.2 ∈ (D.row i).spokes
  different : (D.row i).contact t.2.2 ≠ (D.row i).contact (D.row i).pin

theorem Shape.near_mem {D : SpokeSchedule E} {i : Fin k} {t : Triple n}
    (h : D.Shape i t) : t.2.1 ∈ (D.row i).spokes := h.near.symm ▸ (D.row i).pin_mem

theorem Shape.candidate {D : SpokeSchedule E} {i : Fin k} {t : Triple n} {e : Label n}
    (h : D.Shape i t) (hc : e = t.2.1 ∨ e = t.2.2) : e ∈ (D.row i).spokes :=
  hc.elim (fun h' => h'.symm ▸ h.near_mem) (fun h' => h'.symm ▸ h.far)

structure Move (M : Edges n) (i : Fin k) (t : Triple n) : Prop extends Shape D i t where
  mem : t.1 ∈ M
  reconnect : ∀ e, e = t.2.1 ∨ e = t.2.2 → ∀ u v, t.1 = s(u,v) →
    ∃ a b, e = s(a,b) ∧ (support (D.subgraph M i t.1)).Reachable u a ∧
      (support (D.subgraph M i t.1)).Reachable v b

/-- A choice on the required branch always exists, even though the testing
contact is fixed. For degree at least two the far candidate may just keep
the old tree spoke. In the one-branch case both candidates lie in this branch. -/
theorem exists_move {M : Edges n} {i : Fin k} (live : D.Live i.val M) :
    ∃ t, D.Move M i t := by
  let R := D.row i
  obtain ⟨b, branch1⟩ := D.branch live R.pin_mem
  let o := R.tree b
  have ho : o ∈ R.spokes := R.anchor b
  have hold : o ∈ M := (Multiset.mem_filter.mp
    ((live.incident i le_rfl o (R.crosses ho)).mpr ⟨b, rfl⟩)).1
  obtain ⟨far, hf, hdiff, branch2⟩ : ∃ f ∈ R.spokes, R.contact f ≠ R.contact R.pin ∧
      (support (D.subgraph M i o)).Reachable (R.tip o) (R.tip f) := by
    rcases R.pin_cases with h|⟨one, f, hf, hne⟩
    · exact ⟨o, ho, (h b).symm, .refl _⟩
    · obtain ⟨b', hb'⟩ := D.branch live hf
      have heq : b' = b := by
        have u : b'.val < 1 := b'.isLt.trans_le one.le
        have v : b.val < 1 := b.isLt.trans_le one.le
        exact Fin.ext (by omega)
      subst b'
      exact ⟨f, hf, hne, hb'⟩
  have joined : Joined (D.subgraph M i o) R.piece :=
    fun p hp q hq => (D.joined i p hp q hq).mono
      (supp_le (fun _ h => Multiset.mem_add.mpr (.inl h)))
  refine ⟨(o, R.pin, far), ⟨⟨ho,rfl,hf,hdiff⟩,hold,?_⟩⟩
  intro e h
  rcases h with rfl|rfl
  · exact reconnect_of_piece joined (R.ends _ ho) (R.inside _ ho)
      (R.ends _ R.pin_mem) (R.inside _ R.pin_mem) branch1
  · exact reconnect_of_piece joined (R.ends _ ho) (R.inside _ ho)
      (R.ends _ hf) (R.inside _ hf) branch2

/-- All static labels survive the removal of a spoke. -/
theorem fixed_erase {M : Edges n} {i : Fin k} {o : Label n}
    (live : D.Live i.val M) (ho : o ∈ (D.row i).spokes) :
    ∀ f ∈ D.N, f ∈ M.erase o + fixedLinks E := by
  intro f hf
  have hne : f ≠ o := fun h => D.internal i f hf (h.symm ▸ (D.row i).crosses ho)
  rcases Multiset.mem_add.mp (live.fixed f hf) with h|h
  · exact Multiset.mem_add.mpr (.inl ((Multiset.mem_erase_of_ne hne).mpr h))
  · exact Multiset.mem_add.mpr (.inr h)

/-- The exchange preserves every future cut inventory and the partition
at every future scheduled price. -/
theorem next_live {M : Edges n} {i : Fin k} {t : Triple n} {e : Label n}
    (live : D.Live i.val M) (move : D.Move M i t)
    (he : e = t.2.1 ∨ e = t.2.2) :
    D.Live (i.val+1) (e ::ₘ M.erase t.1) := by
  have ho := move.toShape.old
  have hn := move.toShape.candidate he
  constructor
  · intro f hf
    rcases Multiset.mem_add.mp (D.fixed_erase live ho _ hf) with h|h
    · exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem h))
    · exact Multiset.mem_add.mpr (.inr h)
  · intro j hj f hf
    have lt : i < j := hj
    have h := through_cut_exchange (π := D.π) (s := D.price j) move.mem
      (D.untouched i j lt _ ho) (D.untouched i j lt _ hn)
    have h' := congrArg (fun S : Edges n => f ∈ S) h
    simp only [Multiset.mem_filter, hf, and_true] at h'
    rw [← live.incident j lt.le _ hf]
    exact Iff.of_eq h'
  · intro j hj
    have lt : i < j := hj
    exact (exchange_through move.mem (D.low i _ ho) (D.low i _ hn)
      (D.mono lt.le) (move.reconnect e he)).trans (live.reach j lt.le)

/-- Totality even on inputs never reached. The fallback is only used to
supply endpoint information outside the legal trajectories. -/
theorem step_spec (M : Edges n) (i : Fin k) :
    ∃ t, D.Shape i t ∧ (D.Live i.val M → D.Move M i t) := by
  classical
  by_cases live : D.Live i.val M
  · obtain ⟨t,h⟩ := D.exists_move live
    exact ⟨t,h.toShape,fun _ => h⟩
  · have init : D.Live i.val E.core :=
      ⟨D.fixed, fun j _ => D.incident j, fun _ _ => rfl⟩
    obtain ⟨t,h⟩ := D.exists_move init
    exact ⟨t,h.toShape,fun h' => (live h').elim⟩

def step (M : Edges n) (i : Fin k) := (D.step_spec M i).choose

theorem shape (M : Edges n) (i : Fin k) : D.Shape i (D.step M i) :=
  (D.step_spec M i).choose_spec.1

theorem move {M : Edges n} {i : Fin k} (live : D.Live i.val M) :
    D.Move M i (D.step M i) :=
  (D.step_spec M i).choose_spec.2 live

theorem live_seq {F : Fin k → Label n} (hF : seqLegal E D.step F) :
    ∀ t, t ≤ k → D.Live t (seqCur E D.step F t) := by
  intro t
  induction t with
  | zero => exact fun _ => D.initial
  | succ t ih =>
    intro ht
    let i : Fin k := ⟨t, by omega⟩
    have h : D.Live i.val (seqCur E D.step F i.val) := ih (by omega)
    change D.Live (i.val+1) (seqCur E D.step F (i.val+1))
    rw [seqCur_succ]
    exact D.next_live h (D.move h) (hF i)

theorem live_at {F : Fin k → Label n} (hF : seqLegal E D.step F) (i : Fin k) :
    D.Live i.val (seqCur E D.step F i.val) := D.live_seq hF _ i.isLt.le

/-- Every legal exchange sequence yields the dynamic witnesses for
`SwitchesSeq` without assuming a distinguished good contact in a
branch view of *each* future core. -/
def switches : SwitchesSeq E where
  step := D.step
  mem := fun F hF i => (D.move (D.live_at hF i)).mem
  reconnect := by
    intro F hF i u v he
    let M := seqCur E D.step F i.val
    have live := D.live_at hF i
    have move := D.move live
    obtain ⟨a,b,hab,hu,hv⟩ := move.reconnect (F i) (hF i) u v he
    have le : support (D.subgraph M i (D.step M i).1) ≤
        support (M.erase (D.step M i).1 + fixedLinks E) := by
      apply supp_le
      intro f hf
      rcases Multiset.mem_add.mp hf with h|h
      · exact D.fixed_erase live move.toShape.old _ h
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mp h).1)
    exact ⟨a,b,hab,hu.mono le,hv.mono le⟩
  first := by
    intro F i
    have h := D.shape (seqCur E D.step F i.val) i
    exact (D.test i _ h.near_mem).mpr (congrArg (D.row i).contact h.near)
  second := by
    intro F i
    have h := D.shape (seqCur E D.step F i.val) i
    exact fun h' => h.different ((D.test i _ h.far).mp h')
  nondiag := fun F i => (D.row i).nondiagonal (D.shape (seqCur E D.step F i.val) i).far
  later := by
    intro F i j hj
    have h := D.shape (seqCur E D.step F i.val) i
    exact ⟨D.earlier i j hj _ h.old,D.earlier i j hj _ h.near_mem,D.earlier i j hj _ h.far⟩
  ordinary := by
    intro F i j
    have h := D.shape (seqCur E D.step F i.val) i
    exact ⟨D.ordinary i j _ h.old,D.ordinary i j _ h.near_mem,D.ordinary i j _ h.far⟩

/-- The switch reward hypotheses only require a static price window on
the available spokes, even though the branch is chosen dynamically. -/
theorem scheduled {x d : Vec n} {i : Fin k} {u h s : ℝ}
    (test : E.U i = E.A i) (sep : Disjoint (E.A i) (E.B i))
    (allow : E.S i = betweenEdges (E.A i) (E.B i))
    (bad : E.forbidden x i ≤ 0.790) (excess : cutSum x (E.A i) ≤ 2.283)
    (width : h ≤ 0.07204) (lower : 0 ≤ s) (upper : s ≤ h) (price : 0 < u)
    (repair : d (E.edge i) ∈ Set.Icc u (u*(1+h)))
    (window : ∀ e ∈ (D.row i).spokes, d e ∈ Set.Icc u (u*(1+s))) :
    D.switches.SeqScheduled i x d u h s where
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
  old_price := fun F _ => (window _ (D.shape (seqCur E D.step F i.val) i).old).1
  near_price := fun F => (window _ (D.shape (seqCur E D.step F i.val) i).near_mem).2
  far_price := fun F => (window _ (D.shape (seqCur E D.step F i.val) i).far).2

end SpokeSchedule
end Reservations.Incidence.Plan.Interleaved

#print axioms Reservations.Incidence.Plan.Interleaved.SpokeRow.pin_eq
