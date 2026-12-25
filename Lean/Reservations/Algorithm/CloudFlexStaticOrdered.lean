import CloudFlexStaticOrderTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Retrieving the evaluation attached to a global site number -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex Flex.Measure SmallCut Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1100000
set_option maxRecDepth 9800

def matchesRank (a : List Source) (k : ℕ) (r : Source) := decide (position a r = k)
def reading (a : List Source) (k : ℕ) := ((a.filter (matchesRank a k)).getD 0 default).1
def arranged (a : List Source) := (List.range a.length).map (reading a)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {a : List Source}

theorem Table.reading (t : Table W a) (i : Fin L.m) : Snapshot L i (OldRows.reading a i.val) := by
  obtain ⟨s,hs,ok⟩ := t.complete i
  have seen : s ∈ a.filter (matchesRank a i.val) :=
    List.mem_filter.mpr ⟨hs,decide_eq_true (t.position ok)⟩
  obtain ⟨member,test⟩ := List.mem_filter.mp (Receipt.head_mem default _ seen)
  obtain ⟨j,u⟩ := t.sound member
  rw [matchesRank,decide_eq_true_eq,t.position u] at test
  have same : j = i := Fin.ext test
  subst j
  exact u.data

theorem Table.arranged (t : Table W a) :
    ∃ m : Fin L.m → Evaluation, OldRows.arranged a = (List.finRange L.m).map m ∧
      ∀ i, Snapshot L i (m i) := by
  refine ⟨fun i => OldRows.reading a i.val,?_,t.reading⟩
  rw [OldRows.arranged,t.size]
  apply List.ext_getElem
  · simp
  intro j hj hk
  simp

end

abbrev numberedCode := encPair sourcesCode encNat
section
attribute [local irreducible] encPair encList encNat encRat encBool encUnary position

theorem matchesRank_poly : ComputableInPolyTime
    (fun p : (List Source × ℕ) × Source => matchesRank p.1.1 p.1.2 p.2)
    (encPair numberedCode sourceCode) encBool := by
  have h := fst numberedCode sourceCode
  exact decide_eq' (position_poly.comp (h.fst'.prod (snd numberedCode sourceCode))) h.snd'

theorem reading_poly : ComputableInPolyTime
    (fun p : List Source × ℕ => reading p.1 p.2) numberedCode evaluationCode := by
  have all := filterWith matchesRank_poly id' (fst sourcesCode encNat)
  exact (listGetD_binary (encA:=sourceCode) default all (const 0)).fst'

theorem arranged_poly : ComputableInPolyTime arranged sourcesCode (encList evaluationCode) :=
  mapWith reading_poly id' (binary_range.comp (length_list sourceCode))

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Table.arranged
#print axioms Reservations.Paper.Cable.OldRows.arranged_poly

