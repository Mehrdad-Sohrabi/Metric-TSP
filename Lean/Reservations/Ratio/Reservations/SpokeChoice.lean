import Reservations.SpokeStepEnds

/-!
# The sequential spoke step chosen from the current forest

Draft lines 4299–4316 ("An exchange always exists"): at the turn of a scheduled piece `K`,
deleting `K` from the current tree gives its branches, and some branch offers two
different contacts, one good; "either can replace the same unique tree spoke from `K` to
that branch".

Here the step at piece `i` in the current core `M` is **chosen** among the valid
exchanges (`ValidAt`): the replaced spoke `s(p,q)` is in `M`, leaves the piece at `p` and
ends at `q` in the far part; the piece stays joined in `M` without it (plus the fixed
links); the near candidate leaves the good contact, the far candidate another vertex of the
piece, and both end in the far part at a vertex reached from `q` without the replaced spoke,
i.e. in its branch. `ForestData.step` picks a valid exchange when one exists, and a default
of the right shape otherwise, so the endpoint facts of `StepEnds` hold for every core
(`ForestData.ends`).

* `ForestData.mem_of_exists`, `ForestData.reconnect_of_exists`: if a valid exchange exists
  at every turn of the procedure ("an exchange always exists"), the replaced spoke is in the
  current core and either candidate reconnects it: the two remaining fields of `SwitchesSeq`.
* `ForestData.exists_of_invariant`: the existence at every turn follows from an invariant
  of the current core that holds initially, gives a valid exchange at each turn, and is
  kept by each exchange with either candidate (the paper's invariant: the current forest
  through each price spans the components of all spokes through that price).
* `ForestData.toSeq`: the resulting `SwitchesSeq`.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

variable (E) in
/-- **A valid exchange** at piece `i` in the core `M`, as a triple (replaced spoke, near
candidate, far candidate). -/
def ValidAt (piece far : Fin k → Finset (Fin n)) (contact : Fin k → Fin n)
    (M : Edges n) (i : Fin k) (t : Label n × Label n × Label n) : Prop :=
  t.1 ∈ M ∧ Joined (M.erase t.1 + fixedLinks E) (piece i) ∧
  ∃ p ∈ piece i, ∃ q ∈ far i, t.1 = s(p,q) ∧
    (∃ b ∈ far i, t.2.1 = s(contact i, b) ∧
      (support (M.erase t.1 + fixedLinks E)).Reachable q b) ∧
    (∃ a ∈ piece i, a ≠ contact i ∧ ∃ b ∈ far i, t.2.2 = s(a,b) ∧
      (support (M.erase t.1 + fixedLinks E)).Reachable q b)

/-- The forest data of the scheduled pieces: each piece, its far part (the large members
the spokes reach), its good contact (the test), and where they lie relative to the other
tests. -/
structure ForestData (E : Interleaved P k) where
  piece : Fin k → Finset (Fin n)
  far : Fin k → Finset (Fin n)
  contact : Fin k → Fin n
  test : ∀ i, E.U i = {contact i}
  contact_mem : ∀ i, contact i ∈ piece i
  second : ∀ i, ∃ a ∈ piece i, a ≠ contact i
  farNonempty : ∀ i, (far i).Nonempty
  apart : ∀ i, Disjoint (piece i) (far i)
  laterAway : ∀ i j : Fin k, j < i → contact j ∉ piece i ∧ contact j ∉ far i
  ordinaryAway : ∀ (i : Fin k) (j : Fin m), ∀ a ∈ piece i, ∀ b ∈ far i, (a ∈ P.U j ↔ b ∈ P.U j)

namespace ForestData
variable (D : ForestData E)

/-- A default triple of the right shape. -/
def dflt (i : Fin k) : Label n × Label n × Label n :=
  (s(D.contact i, Classical.choose (D.farNonempty i)),
    s(D.contact i, Classical.choose (D.farNonempty i)),
    s(Classical.choose (D.second i), Classical.choose (D.farNonempty i)))

open Classical in
/-- **The step chosen from the current core**: a valid exchange when one exists. -/
def step (M : Edges n) (i : Fin k) : Label n × Label n × Label n :=
  if h : ∃ t, ValidAt E D.piece D.far D.contact M i t then Classical.choose h else D.dflt i

theorem step_valid {M : Edges n} {i : Fin k} (h : ∃ t, ValidAt E D.piece D.far D.contact M i t) :
    ValidAt E D.piece D.far D.contact M i (D.step M i) := by
  unfold step
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **The endpoint data of the chosen step.** -/
def ends : StepEnds E D.step where
  piece := D.piece
  far := D.far
  contact := D.contact
  test := D.test
  contact_mem := D.contact_mem
  apart := D.apart
  oldEnds := fun M i => by
    by_cases h : ∃ t, ValidAt E D.piece D.far D.contact M i t
    · obtain ⟨-,-,p,hp,q,hq,he,-⟩ := D.step_valid h
      exact ⟨p,hp,q,hq,he⟩
    · unfold step
      rw [dite_eq_right h]
      exact ⟨D.contact i, D.contact_mem i, _, Classical.choose_spec (D.farNonempty i), rfl⟩
  nearEnds := fun M i => by
    by_cases h : ∃ t, ValidAt E D.piece D.far D.contact M i t
    · obtain ⟨-,-,-,-,-,-,-,⟨b,hb,he,-⟩,-⟩ := D.step_valid h
      exact ⟨b,hb,he⟩
    · unfold step
      rw [dite_eq_right h]
      exact ⟨_, Classical.choose_spec (D.farNonempty i), rfl⟩
  farEnds := fun M i => by
    by_cases h : ∃ t, ValidAt E D.piece D.far D.contact M i t
    · obtain ⟨-,-,-,-,-,-,-,-,⟨a,ha,hac,b,hb,he,-⟩⟩ := D.step_valid h
      exact ⟨a,ha,hac,b,hb,he⟩
    · unfold step
      rw [dite_eq_right h]
      obtain ⟨ha,hac⟩ := Classical.choose_spec (D.second i)
      exact ⟨_, ha, hac, _, Classical.choose_spec (D.farNonempty i), rfl⟩
  laterAway := D.laterAway
  ordinaryAway := D.ordinaryAway

/-- "An exchange always exists": at every turn of the procedure there is a valid exchange. -/
def AlwaysExists : Prop :=
  ∀ F, seqLegal E D.step F → ∀ i : Fin k,
    ∃ t, ValidAt E D.piece D.far D.contact (seqCur E D.step F i.val) i t

/-- **The replaced spoke is in the current core.** -/
theorem mem_of_exists (hex : D.AlwaysExists) :
    ∀ F, seqLegal E D.step F → ∀ i, seqOld E D.step F i ∈ seqCur E D.step F i.val :=
  fun F hF i => (D.step_valid (hex F hF i)).1

/-- **Either candidate reconnects the replaced spoke.** -/
theorem reconnect_of_exists (hex : D.AlwaysExists) :
    ∀ F, seqLegal E D.step F → ∀ i u v, seqOld E D.step F i = s(u,v) →
      ∃ a b, F i = s(a,b) ∧
        (support ((seqCur E D.step F i.val).erase (seqOld E D.step F i) +
          fixedLinks E)).Reachable u a ∧
        (support ((seqCur E D.step F i.val).erase (seqOld E D.step F i) +
          fixedLinks E)).Reachable v b := by
  intro F hF i u v huv
  obtain ⟨-,hJ,p,hp,q,-,ho,⟨b,-,hn,hb⟩,⟨a',ha',-,b',-,hf,hb'⟩⟩ := D.step_valid (hex F hF i)
  rcases hF i with h|h
  · exact reconnect_of_piece hJ ho hp (h.trans hn) (D.contact_mem i) hb u v huv
  · exact reconnect_of_piece hJ ho hp (h.trans hf) ha' hb' u v huv

/-- **An exchange always exists, from an invariant.** If an invariant of the current core
holds initially, yields a valid exchange at each turn, and is kept by each valid exchange
with either candidate, then a valid exchange exists at every turn of the procedure. -/
theorem exists_of_invariant (Inv : ℕ → Edges n → Prop) (h0 : Inv 0 E.core)
    (hex : ∀ (i : Fin k) (M : Edges n), Inv i.val M →
      ∃ t, ValidAt E D.piece D.far D.contact M i t)
    (hpres : ∀ (i : Fin k) (M : Edges n) (t : Label n × Label n × Label n) (e : Label n),
      Inv i.val M → ValidAt E D.piece D.far D.contact M i t → (e = t.2.1 ∨ e = t.2.2) →
        Inv (i.val+1) (e ::ₘ M.erase t.1)) :
    D.AlwaysExists := by
  intro F hF
  have key : ∀ t, t ≤ k → Inv t (seqCur E D.step F t) := by
    intro t
    induction t with
    | zero => exact fun _ => h0
    | succ t ih =>
      intro ht
      let i : Fin k := ⟨t, by omega⟩
      have hI : Inv i.val (seqCur E D.step F i.val) := ih (by omega)
      have hval := D.step_valid (hex i _ hI)
      have hs := seqCur_succ (E := E) D.step F i
      change seqCur E D.step F (t+1) = _ at hs
      rw [hs]
      exact hpres i _ _ (F i) hI hval (hF i)
  exact fun i => hex i _ (key i.val i.isLt.le)

/-- **The sequential spoke step of §11 from the forest data**, when an exchange always
exists. -/
def toSeq (hex : D.AlwaysExists) : SwitchesSeq E :=
  D.ends.toSeq (D.mem_of_exists hex) (D.reconnect_of_exists hex)

theorem toSeq_step (hex : D.AlwaysExists) : (D.toSeq hex).step = D.step := rfl

end ForestData
end Reservations.Incidence.Plan.Interleaved
