import Reservations.DonorAdvanceCatalogue
import Reservations.QDoubleJoint

/-! # §13. The primary and Q charges on the two dependent double panels

For 0101 the owner's lower mark equals C + H + F. The fresh pivot is
the lower slot itself. For 1111 its partner equals H + F. Here the
fresh coordinate is the lower mark. Both assertions follow from the
two representations, distinctness and the strict order of the slots.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {q : D.SinglePair j} {Z : D.Family}
    {q' : D.SinglePair k}
    (P : ResidualPair D (row q)) (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht P.k) (no : ¬ paired q) (hz : Z j = .single q)

def Related (P : ResidualPair D (row q)) : Witness.Form → Prop
  | .d0101 => D.mark q.i = M P .chf
  | .d1111 => D.value q.i (!q.b) = X P .hf

theorem both_below {a c d : J} {v w : Bool}
    (ne : c ≠ d) (h : D.mark a = D.value c v + D.value d w) :
    D.ht c < D.ht a ∧ D.ht d < D.ht a := by
  rcases lt_or_gt_of_ne (show D.ht c ≠ D.ht d from fun z => ne (D.inj z)) with t|t
  · have u := donor_below t (h.trans (add_comm _ _))
    exact ⟨t.trans u,u⟩
  have u := donor_below t h
  exact ⟨u,t.trans u⟩

include hh in
theorem fresh_d0101 (h : Related P .d0101) :
    D.Fresh (adjoin (D.value q.i q.b) (base P)) := by
  change D.mark q.i = D.value P.t P.e + D.mark P.t + D.value P.z P.f at h
  rw [D.mark_partner] at h
  obtain ⟨u,v⟩ := both_below (P.distinct hh) h
  exact D.adjoin_fresh (fresh_base P hh) (D.top _ _) (D.bound _)
    (D.pair_lower P.e P.f u v)

include hh lt no in
theorem fresh_d1111 (h : Related P .d1111) :
    D.Fresh (adjoin (D.mark q.i) (base P)) := by
  change D.value q.i (!q.b) = D.mark P.t + D.value P.z P.f at h
  have ne := (sndLow P lt no).distinct hh
  obtain ⟨u,v⟩ := both_below ne.symm (cancel_right h).symm
  rcases span_or_fresh (fresh_base P hh) (D.mark_below q.i) with ⟨w,e⟩|fr
  swap
  · exact fr
  obtain ⟨m,g⟩ := mark_span P hh lt no w e
  have lo := D.mark_lower q.i _ u.le
  rw [g] at lo
  cases m
  · change D.mark q.i = D.mark P.t + D.mark P.z at g
    have eq := D.mark_partner q.i (!q.b)
    rw [Bool.not_not,h,g,add_add_add_comm,double_zero,zero_add,D.mark_partner] at eq
    exact (ne (value_inj hh eq).1).elim
  · exact (hh.sep _ _ _ (g.trans h.symm)).elim
  · change D.mark q.i = D.mark P.t + (D.value P.z P.f + D.mark P.z) at g
    have eq := D.mark_partner q.i (!q.b)
    rw [Bool.not_not,h,g,add_add_add_comm,double_zero,zero_add,←add_assoc,double_zero,zero_add] at eq
    exact (hh.sep _ _ _ eq).elim
  all_goals
    simp [M,Mark.eval,map_add,(D.top P.t P.e).2,D.mark_lower P.t _ le_rfl,
      (D.top P.z P.f).1 _ v,D.mark_lower P.z _ v.le] at lo

theorem count_d0101 : marked .chf = 1536 ∧ QDouble.addMark .chf = 64 := by decide +kernel
theorem count_d1111 : one .hf true = 1664 ∧ QDouble.addOne .hf true = 72 := by decide +kernel

include reg hh lt no hz

theorem related_cap {r : Witness.Form} (h : Related P r) :
    remainingCount Z q ≤ (r.cap : ℝ) := by
  cases r
  · have u := bound_marked P reg hh lt no hz .chf h (fresh_d0101 P hh h)
    rw [count_d0101.1] at u
    exact u
  have u := bound_one P reg hh lt no hz .hf true h (fresh_d1111 P hh lt no h)
  rw [count_d1111.1] at u
  exact u

theorem related_excess {r : Witness.Form} (h : Related P r)
    (adj : Adj Z j k) (hk : Z k = .single q')
    (qi : q'.i = i) (edge : D.mark j = D.mark k + D.value i b)
    (lo : D.ht q.i < D.height (D.mark q.k)) :
    ticks D (QSingle.excessEvent Z q k i b) ≤ (r.excess : ℝ) := by
  cases r
  · change _ ≤ ((64 : ℕ) : ℝ)
    rw [←count_d0101.2]
    have e : D.mark q.i = M P .chf := h
    exact QDouble.bound P reg hh adj hz hk qi edge lo (fresh_d0101 P hh h) (by
      rintro (_|i)
      · exact value_below_of_lt _ lt
      exact below_base P i)
      (fun z => z ∘ some) (fun z => z none) (fun z => Mark.chf.read (z ∘ some))
      (fun _ => rfl) (fun _ => rfl) (fun x => by rw [e,read_M]; rfl) 4 (by norm_num)
  change _ ≤ ((72 : ℕ) : ℝ)
  rw [←count_d1111.2]
  have e : D.value q.i (!q.b) = X P .hf := h
  exact QDouble.bound P reg hh adj hz hk qi edge lo (fresh_d1111 P hh lt no h) (mark_low P lt)
    (fun z => z ∘ some)
    (fun z => Slot.hf.read (z ∘ some) + if true then z none else 0) (fun z => z none)
    (fun _ => rfl) (fun x => by
      change Slot.hf.read (observe (base P) x) + x (D.mark q.i) = _
      rw [←read_X,←e]
      simp only [ite_true,←map_add,D.mark_partner,Bool.not_not]) (fun _ => rfl) 4 (by norm_num)

end Reservations.Selection.System.Transfer.LowerPanel
#print axioms Reservations.Selection.System.Transfer.LowerPanel.related_cap
#print axioms Reservations.Selection.System.Transfer.LowerPanel.related_excess
