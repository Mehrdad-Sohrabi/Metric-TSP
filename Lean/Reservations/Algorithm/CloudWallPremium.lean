import CloudWallProbes
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial list of common thresholds. It includes representatives for
all strict and weak physical tests, even when the priced threshold is a
logarithmic mean and therefore unavailable in the rational machine. -/
namespace Reservations.Paper.Due
open MetricTSP Turing Turing.MultiTapeTM ComputableInPolyTime
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Bands.Schedules Spokes
open Flex Flex.Measure
set_option maxHeartbeats 1700000
set_option maxRecDepth 9400

def premium (p z : ℚ) : ℚ := z / ((1+Column.u)*p) - 1

def events (cs ps : List ℚ) :=
  ps.flatMap fun p => (0::cs).map (premium p)

def thresholds (cs ps : List ℚ) := probes (events cs ps)

def limit (p r : ℚ) : ℚ := ((1+Column.u)*p)*(1+r)

abbrev eventsCode := encPair SmallCut.ratListEnc SmallCut.ratListEnc
section
attribute [local irreducible] encList encPair encRat

theorem premium_poly : ComputableInPolyTime (fun q : ℚ × ℚ => premium q.1 q.2)
    (encPair encRat encRat) encRat := by
  have g := rat_mul' (const (1+Column.u)) (fst encRat encRat)
  exact rat_sub' (rat_div' (snd encRat encRat) g) (const 1)

theorem limit_poly : ComputableInPolyTime (fun q : ℚ × ℚ => limit q.1 q.2)
    (encPair encRat encRat) encRat := by
  have g := rat_mul' (const (1+Column.u)) (fst encRat encRat)
  exact rat_mul' g (rat_add' (const 1) (snd encRat encRat))

attribute [local irreducible] premium

theorem events_poly : ComputableInPolyTime (fun q : List ℚ × List ℚ => events q.1 q.2)
    eventsCode SmallCut.ratListEnc := by
  have cs := fst SmallCut.ratListEnc SmallCut.ratListEnc
  have ps := snd SmallCut.ratListEnc SmallCut.ratListEnc
  have p := snd SmallCut.ratListEnc encRat
  have zs := (listAppend encRat).comp ((const [0]).prod (fst SmallCut.ratListEnc encRat))
  exact flatMapWith (mapWith premium_poly p zs) cs ps

theorem thresholds_poly :
    ComputableInPolyTime (fun q : List ℚ × List ℚ => thresholds q.1 q.2)
      eventsCode SmallCut.ratListEnc :=
  probes_poly.comp events_poly
end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {h : ℝ} {r : ℚ} {cs ps : List ℚ}

def Simulates (d : Bands c x) (J : Finset ℤ) (h : ℝ) (r : ℚ) : Prop :=
  ∀ j ∈ J, ∀ p : ℚ, (p:ℝ) = d.s j → ∀ e,
    (c e < ceiling d j h ↔ c e < (limit p r:ℝ)) ∧
    (c e ≤ ceiling d j h ↔ c e ≤ (limit p r:ℝ))

theorem edge_collected (cost : edgeVec n cs = c) (e : Label n) :
    ∃ z ∈ 0::cs, (z:ℝ) = c e := by
  induction e using Sym2.ind with
  | _ u v =>
    refine ⟨edgeEntry n cs u.val v.val,?_,by rw [← cost,edgeVec_mk]⟩
    unfold edgeEntry
    split
    · exact List.mem_cons_self
    by_cases lt : (edgePairs n).idxOf (min u.val v.val,max u.val v.val) < cs.length
    · rw [List.getD_eq_getElem _ _ lt]
      exact List.mem_cons_of_mem _ (List.getElem_mem lt)
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt lt)]
    exact List.mem_cons_self

theorem thresholds_spec (cost : edgeVec n cs = c) {J : Finset ℤ}
    (rates : ∀ j ∈ J, ∃ p ∈ ps, (p:ℝ) = d.s j)
    (hh : h ∈ Set.Ioc 0 0.07204) :
    ∃ r ∈ thresholds cs ps, Simulates d J h r := by
  obtain ⟨r,hr,ok⟩ := probes_spec hh (events cs ps)
  refine ⟨r,hr,?_⟩
  intro j hj p hp e
  obtain ⟨a,ha,ea⟩ := rates j hj
  have ap : a = p := Rat.cast_injective (α:=ℝ) (ea.trans hp.symm)
  subst a
  obtain ⟨z,hz,ez⟩ := edge_collected cost e
  have present : premium p z ∈ events cs ps :=
    List.mem_flatMap.mpr ⟨p,ha,List.mem_map_of_mem hz⟩
  have test := ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ present))
  have fee : (premium p z:ℝ) = c e / Windows.floorPrice d j - 1 := by
    rw [premium,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,hp,ez]
    rfl
  have eq : (limit p r:ℝ) = ceiling d j (r:ℝ) := by
    unfold limit ceiling Windows.floorPrice
    push_cast
    rw [hp]
  rw [eq,Assembly.Discount.Cutoff.Thresholds.scaled_lt,
    Assembly.Discount.Cutoff.Thresholds.scaled_lt,
    Assembly.Discount.Cutoff.Thresholds.scaled_le,
    Assembly.Discount.Cutoff.Thresholds.scaled_le,← fee,Rat.cast_lt,Rat.cast_le]
  exact test
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.thresholds_spec
#print axioms Reservations.Paper.Due.thresholds_poly
