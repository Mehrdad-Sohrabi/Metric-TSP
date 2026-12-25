import PaperPoles
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Activation and precedence of the three special-wall rules

Use the actual cut excess, the original supplementary mass and the number
of large remaining children. A return code of 1, 2 or 3 means retention
under that rule. Zero means that no special-wall rule applies. Initial
retention has already been tested. The bounds are those of §8.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 1000000

abbrev Flags := Bool × Bool × Bool
abbrev flagsEnc := encPair encBool (encPair encBool encBool)
abbrev GateData := (Bool × ℚ × ℕ) × Bool × ℚ × ℚ
abbrev gateLeft := encPair encBool (encPair encRat encNat)
abbrev gateRight := encPair encBool (encPair encRat encRat)
abbrev gateDataEnc := encPair gateLeft gateRight
abbrev WallInput := ChildInput × (ℕ × Bool × ℚ × ℚ) × Flags
abbrev wallEnc := encPair childInputEnc (encPair (encPair encNat gateRight) flagsEnc)

/-- (off-root, e, k), followed by (remaining, original incoming mass, z). -/
def checks (p : GateData) : Flags :=
  let e := p.1.2.1
  let k := p.1.2.2
  let rem := p.2.1
  let eligible := p.1.1 && decide (p.2.2.2 / 154 < e)
  let small := decide (e < 2/5)
  let medium := decide (2/5 ≤ e)
  let two := decide (2 ≤ k)
  let high := decide (Column.y < e) && small
  let regular := rem && ((small && two) || (medium && decide (e ≤ 2)))
  let activated := !rem && (decide (e < 6/25) && (two && decide (3*e ≤ p.2.2.1)))
  let first := eligible && (regular || activated)
  let second := first && (rem && ((medium && decide (e < 2)) || (high && (k == 3))))
  let third := first && ((k == 2) && (!rem || (decide (e < 93/1000) || high)))
  (first,second,third)

def priority (a b : Flags) : ℕ :=
  if a.1 && b.1 then 1 else
  if a.2.1 && b.2.1 then 2 else
  if a.2.2 && b.2.2 then 3 else 0

def dataFor (q : WallInput) : GateData :=
  let D := q.1.1.2
  ((!(D.contains q.2.1.1),border q.1.1.1 D - 2,largeCount q.1),q.2.1.2)

def dispatch (q : WallInput) : Nodes × ℕ :=
  (largeList q.1,priority (checks (dataFor q)) q.2.2)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair largeList largeCount border Column.y

theorem checks_poly : ComputableInPolyTime checks gateDataEnc flagsEnc := by
  have hp := fst gateLeft gateRight
  have hq := snd gateLeft gateRight
  have he := hp.snd'.fst'
  have hk := hp.snd'.snd'
  have hr := hq.fst'
  have han := bool_not.comp hr
  have hel := bool_and' hp.fst' (rat_lt' (rat_div' hq.snd'.snd' (const 154)) he)
  have hs := rat_lt' he (const (2/5))
  have hm := rat_le' (const (2/5)) he
  have ht := binary_le' (const 2) hk
  have hh := bool_and' (rat_lt' (const Column.y) he) hs
  have hg := bool_and' hr (bool_or' (bool_and' hs ht) (bool_and' hm (rat_le' he (const 2))))
  have hi := rat_le' (rat_mul' (const 3) he) hq.snd'.fst'
  have ha := bool_and' han (bool_and' (rat_lt' he (const (6/25))) (bool_and' ht hi))
  have h1 := bool_and' hel (bool_or' hg ha)
  have h2a := bool_or' (bool_and' hm (rat_lt' he (const 2))) (bool_and' hh (hk.beq (const 3)))
  have h2 := bool_and' h1 (bool_and' hr h2a)
  have h3a := bool_or' han (bool_or' (rat_lt' he (const (93/1000))) hh)
  have h3 := bool_and' h1 (bool_and' (hk.beq (const 2)) h3a)
  exact h1.prod (h2.prod h3)

theorem priority_poly :
    ComputableInPolyTime (fun q : Flags × Flags => priority q.1 q.2)
      (encPair flagsEnc flagsEnc) encNat := by
  have ha := fst flagsEnc flagsEnc
  have hb := snd flagsEnc flagsEnc
  have h1 := bool_and' ha.fst' hb.fst'
  have h2 := bool_and' ha.snd'.fst' hb.snd'.fst'
  have h3 := bool_and' ha.snd'.snd' hb.snd'.snd'
  exact ComputableInPolyTime.ite h1 (const 1) (ComputableInPolyTime.ite h2 (const 2)
    (ComputableInPolyTime.ite h3 (const 3) (const 0)))

theorem dataFor_poly : ComputableInPolyTime dataFor wallEnc gateDataEnc := by
  let e := encPair (encPair encNat gateRight) flagsEnc
  have hp := fst childInputEnc e
  have hq := (snd childInputEnc e).fst'
  have ho := bool_not.comp (contains hp.fst'.snd' hq.fst')
  have he := rat_sub' (border_poly.comp hp.fst') (const 2)
  exact (ho.prod (he.prod (largeCount_poly.comp hp))).prod hq.snd'

attribute [local irreducible] checks dataFor priority

theorem dispatch_poly :
    ComputableInPolyTime dispatch wallEnc (encPair toursEncoding encNat) := by
  let e := encPair (encPair encNat gateRight) flagsEnc
  have hv := largeList_poly.comp (fst childInputEnc e)
  have ht := checks_poly.comp dataFor_poly
  have hb := (snd childInputEnc e).snd'
  exact hv.prod (priority_poly.comp (ht.prod hb))
end

theorem dispatch_machine : Machine wallEnc (encPair toursEncoding encNat) dispatch :=
  compile dispatch_poly

def truth (a : Flags) := (a.1 = true,a.2.1 = true,a.2.2 = true)

/-- The exact tests, as predicates on real LP quantities. -/
def enabled (off : Prop) (e : ℝ) (k : ℕ) (rem : Bool) (incoming z : ℝ) : Prop × Prop × Prop :=
  let regular := rem = true ∧ ((e < 2/5 ∧ 2 ≤ k) ∨ (2/5 ≤ e ∧ e ≤ 2))
  let activated := (¬ rem = true) ∧ e < 6/25 ∧ 2 ≤ k ∧ 3*e ≤ incoming
  let first := (off ∧ Retention.eta z < e) ∧ (regular ∨ activated)
  let high := (Column.y:ℝ) < e ∧ e < 2/5
  let second := first ∧ rem = true ∧ ((2/5 ≤ e ∧ e < 2) ∨ (high ∧ k = 3))
  let third := first ∧ k = 2 ∧ ((¬ rem = true) ∨ (e < 93/1000 ∨ high))
  (first,second,third)

theorem checks_correct (off : Bool) (e : ℚ) (k : ℕ) (rem : Bool) (incoming z : ℚ) :
    truth (checks ((off,e,k),rem,incoming,z)) = enabled (off = true) e k rem incoming z := by
  simp only [truth,checks,enabled,Retention.threshold,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq,beq_iff_eq]
  norm_cast
  rw [show (2/5:ℝ) = ((2/5:ℚ):ℝ) by norm_num,
      show (6/25:ℝ) = ((6/25:ℚ):ℝ) by norm_num,
      show (93/1000:ℝ) = ((93/1000:ℚ):ℝ) by norm_num]
  simp only [Rat.cast_lt,Rat.cast_le]

theorem priority_spec (a b : Flags) :
    let i := (truth a).1 ∧ (truth b).1
    let j := (truth a).2.1 ∧ (truth b).2.1
    let k := (truth a).2.2 ∧ (truth b).2.2
    (priority a b = 1 ↔ i) ∧
    (priority a b = 2 ↔ ¬ i ∧ j) ∧
    (priority a b = 3 ↔ ¬ i ∧ ¬ j ∧ k) ∧
    (priority a b = 0 ↔ ¬ i ∧ ¬ j ∧ ¬ k) := by
  simp only [priority,truth,Bool.and_eq_true]
  split_ifs <;> simp_all

open Finset TSPGap

theorem dispatch_spec {n : ℕ} (hn : 0 < n) (c : Prices n) {xs : List ℚ}
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (D : Node) (V : Nodes) (r : Fin n) (rem : Bool) (incoming z : ℚ) (b : Flags) :
    let p := (((input c,xs),D),V)
    let a := enabled (r ∉ decode n D) (cutSum (edgeVec n xs) (decode n D) - 2)
      (largeCount p) rem incoming z
    let v := dispatch (p,(r.val,rem,incoming,z),b)
    let i := a.1 ∧ (truth b).1
    let j := a.2.1 ∧ (truth b).2.1
    let k := a.2.2 ∧ (truth b).2.2
    v.1 = largeList p ∧
    (v.2 = 1 ↔ i) ∧
    (v.2 = 2 ↔ ¬i ∧ j) ∧
    (v.2 = 3 ↔ ¬i ∧ ¬j ∧ k) ∧
    (v.2 = 0 ↔ ¬i ∧ ¬j ∧ ¬k) := by
  refine ⟨rfl,?_⟩
  have h := priority_spec (checks (dataFor ((((input c,xs),D),V),(r.val,rem,incoming,z),b))) b
  dsimp only [dataFor] at h
  rw [checks_correct,Rat.cast_sub,Rat.cast_ofNat,border_eq hn c hl hx] at h
  simp only [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,
    ← mem_decode (n := n) (v := r)] at h
  exact h

end Reservations.Paper
#print axioms Reservations.Paper.dispatch_machine
#print axioms Reservations.Paper.dispatch_spec
