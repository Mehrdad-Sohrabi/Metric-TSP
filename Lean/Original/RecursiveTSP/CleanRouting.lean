import RecursiveTSP.CleanLink
import RecursiveTSP.Assignment

/-!
# Constructing the dual payment assignment

Small shores carry either a pair of witnesses or a terminal payment. The
reference law is fixed in advance. This construction discharges the failed
discount estimate, the uniform retention estimate, and the choice of a
single maximum multiplier for each unmarked reference edge.
-/
noncomputable section
namespace RecursiveTSP
open Finset TSPGap Retention Exterior CleanLabels
variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {r : RootEdge n} {B : Bundles c x} {S : Shore n}

/-- A witness system on whichever orientation of a cut avoids the root.
The alternative without witnesses is used for terminals, deferred shores
and uncharged cuts. -/
inductive RouteKind (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (S : Shore n)
  | terminal
  | direct (w : Witnesses x r S)
  | reverse (w : Witnesses x r Sᶜ)

namespace RouteKind

def isTest : RouteKind x r S → Bool
  | .terminal => false
  | .direct _ => true
  | .reverse _ => true

open Classical in
def keep : RouteKind x r S → Labels n → Bool
  | .terminal, _ => true
  | .direct w, R => decide (w.retain R)
  | .reverse w, R => decide (w.retain R)

theorem keep_prob (q : RouteKind x r S) (hx : x ∈ subtourLP n)
    (ν : TreeDist n (referencePoint r x)) :
    0.968 ≤ ν.probEvent (fun R => q.keep R) := by
  classical
  cases q with
  | terminal =>
    simp only [keep, TreeDist.probEvent_eq_sum, ite_true, ν.total]
    norm_num
  | direct w =>
    simpa only [keep,decide_eq_true_eq] using w.retained_under hx ν (reference_marginal hx r)
  | reverse w =>
    simpa only [keep,decide_eq_true_eq] using w.retained_under hx ν (reference_marginal hx r)

end RouteKind

theorem ShorePair.bill_nn (g : ShorePair n) (h T : Labels n) (S : Shore n) :
    0 ≤ g.bill h T S :=
  ite_nonneg (ite_nonneg (g.one_nn T) (ite_nonneg (g.two_nn T) le_rfl)) le_rfl

/-- The largest actual multiplier can be chosen uniformly over all
reference outcomes for one edge. -/
private theorem uniform_multiplier (ν : TreeDist n (referencePoint r x))
    (μ : TreeDist n y) (g : Labels n → ShorePair n) (e : Sym2 (Fin n))
    (h : ∀ R, ν.prob R ≠ 0 → e ∈ R →
      ∃ z : ℝ, UnmarkedEstimate z ∧ μ.expect (g R).peak ≤ beta * 0.115 * z) :
    ∃ z : ℝ, 0 ≤ z ∧ UnmarkedEstimate z ∧
      ∀ R, ν.prob R ≠ 0 → e ∈ R → μ.expect (g R).peak ≤ beta * 0.115 * z := by
  let outcomes := univ.filter (fun R => ν.prob R ≠ 0 ∧ e ∈ R)
  rcases outcomes.eq_empty_or_nonempty with he | hn
  · refine ⟨0,le_rfl,.inl (by norm_num),fun R hR her => ?_⟩
    have hh : R ∈ outcomes := mem_filter.mpr ⟨mem_univ _, hR, her⟩
    rw [he] at hh
    exact (notMem_empty R hh).elim
  obtain ⟨R,hR,hmax⟩ := exists_max_image outcomes (fun R => μ.expect (g R).peak) hn
  obtain ⟨z,hz,hub⟩ := h R (mem_filter.mp hR).2.1 (mem_filter.mp hR).2.2
  have hpos : 0 ≤ μ.expect (g R).peak :=
    sum_nonneg fun T _ => mul_nonneg (μ.prob_nonneg T) ((g R).peak_nn T)
  have hnz : 0 ≤ z := nonneg_of_mul_nonneg_right (hpos.trans hub)
    (mul_pos beta_pos (by norm_num))
  exact ⟨z,hnz,hz,fun R' hp he => (hmax R' (mem_filter.mpr ⟨mem_univ _,hp,he⟩)).trans hub⟩

/-- Remaining local choices and estimates. The terminal multipliers can
depend on the reference outcome and need not be bounded by a common witness.
No aggregate expected payment is assumed. -/
structure CleanRouting (B : Bundles c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (ν : TreeDist n (referencePoint r x)) (p : Labels n → Shore n → ℝ) where
  kind : ∀ S, RouteKind x r S
  event : Fin 5 → Labels n → Sym2 (Fin n) → Labels n → ℝ
  event_nn : ∀ i R e T, 0 ≤ event i R e T
  markedPair : Labels n → ShorePair n
  retainedPair : Sym2 (Fin n) → Labels n → ShorePair n
  localMarked : ∀ h ∈ B.family, ∃ z, TerminalEstimate z ∧
    μ.expect (markedPair h).peak ≤ beta*0.115*z
  localUnmarked : ∀ e ∈ edgeFinset n \ B.marked, ∀ R, ν.prob R ≠ 0 → e ∈ R →
    ∃ z, UnmarkedEstimate z ∧ μ.expect (retainedPair e R).peak ≤ beta*0.115*z
  localRate : ∀ R, ν.prob R ≠ 0 → ∀ e ∈ edgeFinset n, e ∈ R → ∀ i,
    μ.expect (event i R e) ≤ rate i + (if e ∉ B.marked then extra i else 0)
  witnessBill : ∀ R, ν.prob R ≠ 0 → ∀ T, μ.prob T ≠ 0 → ∀ S, p T S ≠ 0 →
    (kind S).isTest → (kind S).keep R →
    cutSum (cleanDiscount links laws hx T) S ≤
      ∑ e ∈ edgeFinset n, if e ∈ cutEdges S then eventCost event R e T else 0
  terminalBill : ∀ T, μ.prob T ≠ 0 → ∀ S, p T S ≠ 0 →
    cutSum x S ≤ 2.00025 → (kind S).isTest = false →
    cutSum (cleanDiscount links laws hx T) S ≤
      (∑ h ∈ B.family, (markedPair h).bill h T S) +
      (∑ e ∈ edgeFinset n \ B.marked,
        ν.expect fun R => if e ∈ R then (retainedPair e R).bill {e} T S else 0) +
      directResidual B S

namespace CleanRouting
variable {links : ∀ h : ↥B.family, Link x r h.val} {laws : ∀ h, BoundaryLaw μ (links h).data}
    {hx : x ∈ subtourLP n} {ν : TreeDist n (referencePoint r x)}
    {p : Labels n → Shore n → ℝ} (d : CleanRouting B links laws hx ν p)

def cleanTest (T : Labels n) (S : Shore n) : ℝ :=
  if (d.kind S).isTest then cutSum (cleanDiscount links laws hx T) S else 0

def other (T : Labels n) (S : Shore n) : ℝ :=
  cutSum (failedDiscount links laws hx T) S + d.cleanTest T S

theorem cleanTest_nn (T : Labels n) (S : Shore n) : 0 ≤ d.cleanTest T S :=
  ite_nonneg (sum_nonneg fun e _ => (CleanLabels.nonnegative links laws hx T e).2) le_rfl

/-- Both local probability estimates are now derived from the link and
witness systems. -/
def tests : ReferenceTests μ ν B p d.other where
  unclean := failedDiscount links laws hx
  clean := d.cleanTest
  keep S := (d.kind S).keep
  event := d.event
  event_nn := d.event_nn
  dominated := (reference_marginal hx r).dominated
  unclean_nn T e := (CleanLabels.nonnegative links laws hx T e).1
  clean_nn := d.cleanTest_nn
  split := by
    intro T _ S _
    rw [other,add_sub_cancel_right,sum_ite_mem,inter_eq_right.mpr (cutEdges_subset_edgeFinset'' S)]
    exact le_rfl
  failure e _ := failed_mean links laws hx e
  retention S := (d.kind S).keep_prob hx ν
  witnesses := by
    intro R hR T hT S hS hk
    unfold cleanTest
    split
    · exact d.witnessBill R hR T hT S hS ‹_› hk
    · exact sum_nonneg fun e _ => ite_nonneg (eventCost_nn _ d.event_nn _ _ _) le_rfl
  localRate := d.localRate

private theorem marked_witness (h : Labels n) :
    ∃ z : ℝ, h ∈ B.family → TerminalEstimate z ∧
      μ.expect (d.markedPair h).peak ≤ beta*0.115*z := by
  by_cases hm : h ∈ B.family
  · obtain ⟨z,hz⟩ := d.localMarked h hm
    exact ⟨z,fun _ => hz⟩
  exact ⟨0, fun h => (hm h).elim⟩

private theorem retained_witness (e : Sym2 (Fin n)) :
    ∃ z : ℝ, e ∈ edgeFinset n \ B.marked → 0 ≤ z ∧ UnmarkedEstimate z ∧
      ∀ R, ν.prob R ≠ 0 → e ∈ R → μ.expect (d.retainedPair e R).peak ≤ beta*0.115*z := by
  by_cases he : e ∈ edgeFinset n \ B.marked
  · obtain ⟨z,hz⟩ := uniform_multiplier ν μ (d.retainedPair e) e (d.localUnmarked e he)
    exact ⟨z,fun _ => hz⟩
  exact ⟨0,fun h => (he h).elim⟩

/-- Route both the clean and failed fractions of the sample's discount. -/
def toAssignment : Assignment (acceptance links laws hx) p where
  marginal := referencePoint r x
  reference := ν
  markedPair := d.markedPair
  retainedPair := d.retainedPair
  normal h := Classical.choose (d.marked_witness h)
  unmarked e := Classical.choose (d.retained_witness e)
  unmarked_nn e he := (Classical.choose_spec (d.retained_witness e) he).1
  localMarked h hh := (Classical.choose_spec (d.marked_witness h) hh).1
  localUnmarked e he := (Classical.choose_spec (d.retained_witness e) he).2.1
  markedMean h hh := (Classical.choose_spec (d.marked_witness h) hh).2
  retainedMean e he := (Classical.choose_spec (d.retained_witness e) he).2.2
  other := d.other
  tests := d.tests
  route := by
    intro T hT S hS
    have hm : 0 ≤ ∑ h ∈ B.family, (d.markedPair h).bill h T S :=
      sum_nonneg fun h _ => (d.markedPair h).bill_nn h T S
    have hu : 0 ≤ ∑ e ∈ edgeFinset n \ B.marked,
        ν.expect fun R => if e ∈ R then (d.retainedPair e R).bill {e} T S else 0 :=
      sum_nonneg fun e _ => sum_nonneg fun R _ => mul_nonneg (ν.prob_nonneg R)
        (ite_nonneg ((d.retainedPair e R).bill_nn {e} T S) le_rfl)
    have hr : 0 ≤ directResidual B S := sum_nonneg fun e _ =>
      ite_nonneg (mul_nonneg (by norm_num [residualRate,beta]) (hx.1 e)) le_rfl
    have hf : 0 ≤ cutSum (failedDiscount links laws hx T) S :=
      sum_nonneg fun e _ => (CleanLabels.nonnegative links laws hx T e).1
    have hid : cutSum ((acceptance links laws hx).discount T) S =
        cutSum (failedDiscount links laws hx T) S + cutSum (cleanDiscount links laws hx T) S := by
      rw [cutSum,cutSum,cutSum,← sum_add_distrib]
      exact sum_congr rfl fun e _ => (CleanLabels.split links laws hx T e).symm
    rw [other]
    by_cases hs : cutSum x S ≤ 2.00025
    · rw [ite_eq_left hs,hid,cleanTest]
      cases ht : (d.kind S).isTest with
      | true => simp only [ite_true]; linarith only [hm,hu,hr]
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        linarith only [d.terminalBill T hT S hS hs ht]
    · rw [ite_eq_right hs]
      linarith only [hf,d.cleanTest_nn T S,hm,hu,hr]

end CleanRouting
end RecursiveTSP
