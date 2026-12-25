import CloudExteriorDecode
import CloudExteriorRates
import CloudExteriorPaint
import CloudFlexPole
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Convert the positive realized proposals into bids. A bid records
one sampled label, its region, its active pole, the witness cell and
the parent cap. Only the exposure and rational data enter this list. -/
namespace Reservations.Exterior.Code
open Finset TSPGap RecursiveTSP.Pricing Trees Exchange Paper.Flex Paper.SmallCut
  Paper.Proposals Proposals Paint
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300

abbrev Bid := Pair × Cell × Cell × Cell × Cell

def occurs (n : ℕ) (L : List Pair) (P I U V : Cell) :=
  decide ((L.filter (inside P)).length = size n P - 1) &&
  decide ((L.filter (inside I)).length = size n I - 1) &&
  decide ((L.filter (bridge V I)).length = 1) &&
  decide ((L.filter (inward P U)).length = 1) &&
  decide ((L.filter (outward P U)).length = 1)

def selectPole (n : ℕ) (L : List Pair) (z : Scored) :=
  if occurs n L z.2.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 then z.2.2.2.2.1 else z.2.2.2.2.2

def positive (n : ℕ) (L : List Pair) (xs : List ℚ) (z : Scored) :=
  (occurs n L z.2.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 ||
    occurs n L z.2.1 z.2.2.1 z.2.2.2.2.2 z.2.2.2.2.1) &&
  decide (0 < prize n xs z (selectPole n L z))

def offer (n : ℕ) (L : List Pair) (z : Scored) : Bid :=
  let U := selectPole n L z
  ((L.filter (inward z.2.1 U)).headD (0,0),z.2.1,U,z.2.2.1,z.2.2.2.1)

def bids (n : ℕ) (L : List Pair) (xs : List ℚ) (K : List Scored) :=
  (K.filter (positive n L xs)).map (offer n L)

def conflict (n : ℕ) (a b : Bid) :=
  proper n a.2.1 b.2.1 &&
  (equalCity n b.2.1 a.2.2.2.2 || outward a.2.1 a.2.2.1 b.1)

def eligible (n : ℕ) (W : List Bid) :=
  groups (paint (conflict n) W (n+1))

structure Interprets {n : ℕ} (z : Bid) (e : Label n) (P U I C : Shore n) : Prop where
  edge : z.1 = code e
  region : members n z.2.1 = P
  selected : members n z.2.2.1 = U
  inner : members n z.2.2.2.1 = I
  cap : members n z.2.2.2.2 = C

variable {n : ℕ} {L : List Pair} {o : Outcome n}
local notation "M" => members (n+1)
local notation "G" => sampled (Prod.fst o) (Prod.fst (Prod.snd o)) (Prod.snd (Prod.snd o))

theorem occurs_iff (h : Ordered G L) {P I U V : Cell}
    (hp : Fin.last n ∉ M P) (hi : Fin.last n ∉ M I)
    (sep : Disjoint (M I) (M P)) (hv : M V ⊆ M P) :
    occurs (n+1) L P I U V = true ↔ Occurs G (M P) (M I) (M U) (M V) := by
  simp only [occurs,Bool.and_eq_true,decide_eq_true_eq,h.count_eq (inside_renders _ P),
    h.count_eq (inside_renders _ I),h.count_eq (bridge_renders _ V I),
    h.count_eq (inward_renders _ P U),h.count_eq (outward_renders _ P U),
    size_eq,occurs_link hp hi sep hv,spans_count hp,spans_count hi,and_assoc]

theorem selected_eq (h : Ordered G L) (z : Scored) (ok : GoodRow n (unpack (n+1) z)) :
    M (selectPole (n+1) L z) = pole G (M z.2.1) (M z.2.2.1) (M z.2.2.2.2.1) (M z.2.2.2.2.2) := by
  obtain ⟨hp,hi,sep,_,hv,_⟩ := ok
  unfold selectPole pole
  by_cases t : occurs (n+1) L z.2.1 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 = true
  · rw [ite_eq_left t,ite_eq_left ((occurs_iff h hp hi sep hv).mp t)]
  rw [ite_eq_right t,ite_eq_right (mt (occurs_iff h hp hi sep hv).mpr t)]

theorem positive_iff (h : Ordered G L) (xs : List ℚ) (z : Scored)
    (ok : GoodRow n (unpack (n+1) z)) :
    positive (n+1) L xs z = true ↔ 0 < rowValue (edgeVec (n+1) xs) G (unpack (n+1) z) := by
  have eq := selected_eq h z ok
  obtain ⟨hp,hi,sep,hu,hv,_⟩ := ok
  rw [positive,Bool.and_eq_true,Bool.or_eq_true,occurs_iff h hp hi sep hv,occurs_iff h hp hi sep hu,
    decide_eq_true_eq,←Rat.cast_lt (K:=ℝ),Rat.cast_zero,prize_eq,eq]
  simp only [rowValue,unpack,realizedScore]
  have lift (q : Prop) [Decidable q] (a b : ℝ) :
      q ∧ 0 < a * b ↔ 0 < a * (if q then b else 0) := by
    by_cases yes : q <;> simp [yes]
  exact lift (proposed G (M z.2.1) (M z.2.2.1) (M z.2.2.2.2.1) (M z.2.2.2.2.2)) _ _

theorem reserved (h : Ordered G L) {test : Pair → Bool} {D : Finset (Label (n+1))}
    (render : Renders test D) {e : Label (n+1)} (he : e ∈ G)
    (hd : e ∈ D) (one : Exchange.count G D = 1) :
    (L.filter test).headD (0,0) = code e := by
  have mem : code e ∈ L.filter test :=
    List.mem_filter.mpr ⟨(h.member _).mpr ⟨e,he,rfl⟩,(render e).mpr hd⟩
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp ((h.count_eq render).trans one)
  rw [hu] at mem ⊢
  exact (List.mem_singleton.mp mem).symm

theorem conflict_iff {n : ℕ} {a b : Bid} {e f : Label n} {P U I C Q V J A : Shore n}
    (ha : Interprets a e P U I C) (hb : Interprets b f Q V J A) :
    conflict n a b = true ↔ P ⊂ Q ∧ (Q = C ∨ f ∈ outer P U) := by
  rw [conflict,Bool.and_eq_true,Bool.or_eq_true,proper_iff,equalCity_iff,hb.edge,
    outward_renders n,ha.region,hb.region,ha.cap,ha.selected]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.positive_iff
#print axioms Reservations.Exterior.Code.conflict_iff
