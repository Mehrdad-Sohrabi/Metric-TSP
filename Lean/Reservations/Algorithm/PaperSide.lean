import PaperChoices
import Shift.RefreshTime
import Reservations.AdmissibleInners

/-!
# Testing a proposed side of a wall (§8)

Work in the original vertex set. The test uses the supplied rational LP
entries to evaluate the mass from I to the complement of D ∪ I.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 2400000

abbrev npEnc := encPair encUnary pairEnc
abbrev wallData := Raw × ℕ
abbrev wallDataEnc := encPair suppliedEncoding encNat

def other (n : ℕ) (D I : Node) :=
  (List.range n).filter (fun v => !(D.contains v || I.contains v))

def within (n : ℕ) (A B : Node) := subset (citySet n A) B

def apart (n : ℕ) (A B : Node) := within n A (other n B [])

def across (p : Raw) (D I : Node) :=
  together p I (other (Prim.cities (normalize p.1)) D I)

def side (p : Raw) (r : ℕ) (D I : Node) :=
  let n := Prim.cities (normalize p.1)
  !(within n I []) && (apart n I D && (!(I.contains r) && decide (across p D I < 1)))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair citySet subset together

theorem other_poly :
    ComputableInPolyTime (fun p : ℕ × Node × Node => other p.1 p.2.1 p.2.2) npEnc natEncoding := by
  have hp := fst pairEnc encNat
  have hi := snd pairEnc encNat
  have ht := bool_not.comp (bool_or' (contains hp.fst' hi) (contains hp.snd' hi))
  exact filterWith ht (snd encUnary pairEnc) (Join.range_poly.comp (fst encUnary pairEnc))

theorem within_poly :
    ComputableInPolyTime (fun p : ℕ × Node × Node => within p.1 p.2.1 p.2.2) npEnc encBool := by
  have hn := fst encUnary pairEnc
  have hs := snd encUnary pairEnc
  exact subset_poly.comp ((citySet_poly.comp (hn.prod hs.fst')).prod hs.snd')

attribute [local irreducible] other within

theorem apart_poly :
    ComputableInPolyTime (fun p : ℕ × Node × Node => apart p.1 p.2.1 p.2.2) npEnc encBool := by
  have hn := fst encUnary pairEnc
  have hs := snd encUnary pairEnc
  exact within_poly.comp (hn.prod (hs.fst'.prod (other_poly.comp (hn.prod (hs.snd'.prod (const []))))))

theorem across_poly :
    ComputableInPolyTime (fun p : Raw × Node × Node => across p.1 p.2.1 p.2.2)
      (encPair suppliedEncoding pairEnc) encRat := by
  have hp := fst suppliedEncoding pairEnc
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp.fst')
  have hs := snd suppliedEncoding pairEnc
  exact together_poly.comp (hp.prod (hs.snd'.prod (other_poly.comp (hn.prod hs))))

attribute [local irreducible] across apart

theorem side_poly :
    ComputableInPolyTime (fun q : wallData × Node × Node => side q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair wallDataEnc pairEnc) encBool := by
  have hp := fst wallDataEnc pairEnc
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp.fst'.fst')
  have hs := snd wallDataEnc pairEnc
  have ht := bool_not.comp (within_poly.comp (hn.prod (hs.snd'.prod (const []))))
  have hu := apart_poly.comp (hn.prod (hs.snd'.prod hs.fst'))
  have hv := bool_not.comp (contains hs.snd' hp.snd')
  have hw := rat_lt' (across_poly.comp (hp.fst'.prod hs)) (const 1)
  exact bool_and' ht (bool_and' hu (bool_and' hv hw))
end

open Finset TSPGap
variable {n : ℕ} {xs : List ℚ}

@[simp] theorem decode_nil (n : ℕ) : decode n [] = ∅ := by
  ext v
  simp [mem_decode]

theorem decode_other (n : ℕ) (D I : Node) :
    decode n (other n D I) = (decode n D ∪ decode n I)ᶜ := by
  ext v
  simp [mem_decode,other,v.isLt]

theorem within_iff (n : ℕ) (A B : Node) :
    within n A B = true ↔ decode n A ⊆ decode n B := by
  rw [within,subset_iff (city_valid ..),city_eq]

theorem apart_iff (n : ℕ) (A B : Node) :
    apart n A B = true ↔ Disjoint (decode n A) (decode n B) := by
  rw [apart,within_iff,decode_other,decode_nil,union_empty]
  exact ⟨fun h => disjoint_left.mpr fun _ hv => mem_compl.mp (h hv),
    fun h _ hv => mem_compl.mpr (disjoint_left.mp h hv)⟩

theorem across_eq (c : Prices n) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (D I : Node) :
    (across (input c,xs) D I : ℝ) =
      pairSum (edgeVec n xs) (decode n I) (decode n D ∪ decode n I)ᶜ := by
  have h : Disjoint (decode n I) (decode n (other n D I)) := by
    rw [decode_other]
    exact disjoint_left.mpr fun _ hv hw => mem_compl.mp hw (mem_union_right _ hv)
  simp only [across,normalize_input,Prim.cities_correct,together_eq c hl hx h,decode_other]

theorem side_iff (c : Prices n) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (r : Fin n) (D I : Node) :
    side (input c,xs) r.val D I = true ↔ Admissible.Side (edgeVec n xs) (decode n D) r (decode n I) := by
  simp only [side,normalize_input,Prim.cities_correct,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,within_iff,decode_nil,subset_empty,← nonempty_iff_ne_empty,apart_iff,
    List.contains_iff_mem,← mem_decode (n := n) (v := r),decide_eq_true_eq]
  rw [← Rat.cast_lt (K := ℝ),across_eq c hl hx,Rat.cast_one]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.ne,h.off,h.root,h.small⟩⟩

end Reservations.Paper
