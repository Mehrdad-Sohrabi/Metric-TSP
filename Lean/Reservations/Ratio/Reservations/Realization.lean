import Reservations.Reduction
import Reservations.GridBudget
import Reservations.SignedCover

/-!
# From a physical cover and three score estimates to the target tour
This is a conditional reduction. The open input below includes the actual
graph constructions and their price bounds. Tour existence at the advertised
ratio is not a field. Throughout this module use the exact optimal tour saving,
so that every available completed tour gives a valid lower bound on it.
-/
noncomputable section
namespace Reservations
open TSPGap RecursiveTSP Finset
set_option maxHeartbeats 1500000

/-- Finite row, occurrence and vertex sets can be relabeled by finite ordinals.
Row 0 is the zero row. The hypothesis on the weighted prices is required only
for a retention interval doing at least as well as the mean. -/
structure CoverInput {n : ℕ} (c : Vec n) (budget : ℝ) where
  ng : ℕ
  ne : ℕ
  nr : ℕ
  nv : ℕ
  nj : ℕ
  G : Cover.Groups n (Fin ng) (Fin ne)
  B : Cover.Basis (Fin nv) (Fin ng) (Fin nj)
  root : Fin nv
  rows : Cover.Rows (Fin ng) (Fin ne) (Fin (nr+1))
  col : Fin nj → Fin (nr+1) → Bool
  loopless : G.Loopless
  span : Cover.Spans G Set.univ
  min : G.Cheapest c
  bound : G.minimum c ≤ Cover.mu
  walls : B.WallCertificate root
  fundamental : B.Fundamental rows col
  zero : ∀ j, col j 0 = false
  parity : ∀ j i, col j (rows.mark i) = (col j (rows.left i) ^^ col j (rows.right i))
  even : ∀ j v, Even (mdeg (G.used (rows.read (col j))) v)
  comparisons : Cover.ThreeComparisons rows (Cover.mask col)
  price : Cover.p*G.physical c + (2-3*Cover.p)*G.minimum c ≤ budget

variable {n : ℕ} {c x : Vec n}

/-- Take a minimum over the finitely many possible Hamiltonian edge sets. -/
theorem attained (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w = tourOpt c := by
  obtain ⟨v,w,hw,_⟩ := finite_bound hn hc hx
  have ne : (tourValues c).Nonempty := ⟨_,v,w,hw,rfl⟩
  have hf : (tourValues c).Finite := by
    refine (Set.finite_range (fun E : Finset (Label n) => ∑ e ∈ E, c e)).subset ?_
    rintro _ ⟨a,W,hW,rfl⟩
    exact ⟨W.edges.toFinset, List.sum_toFinset c hW.isCycle.isTrail.edges_nodup⟩
  obtain ⟨z,hz⟩ := hf.isCompact.exists_isLeast ne
  change tourOpt c ∈ tourValues c
  rw [tourOpt,hz.csInf_eq]
  exact hz.1

theorem CoverInput.cost {budget : ℝ} (a : CoverInput c budget) (hn : 3 ≤ n)
    (hc : IsMetric c) : tourOpt c ≤ budget + (Column.debit:ℝ) := by
  have hh : TourLE c (budget + Cover.mu*(Cover.p-Cover.pHat)) :=
    a.G.tour_of_walls c hn hc a.loopless a.span a.min a.bound a.B a.root a.rows a.col
      a.walls a.fundamental a.zero a.parity a.even
      (Cover.projectionRat_of_comparisons _ _ a.comparisons) a.price
  have cp : (Column.debit:ℝ) = Cover.mu*(Cover.p-Cover.pHat) := by
    norm_num [Column.debit, Column.mu, Column.rho, Column.piHat, Column.p,
      Cover.mu, Cover.p, Cover.pHat]
  rw [cp]
  exact tourOpt_le hc hh

def meanBudget (F : ℝ) := 2-(Column.p:ℝ) +
    2*(Column.p:ℝ)*(∫ z in (0:ℝ)..1, Analysis.retention (Column.h0:ℝ) z) + (Column.t:ℝ)*F

/-- The remaining graph-dependent work at a regular shift. -/
structure Structural {n : ℕ} (c : Vec n) {Δ : ℝ} (g : ShiftData Δ) (s : ℚ) where
  weights : Weights
  F : ℝ
  before : Collection.Raw weights (3/2-tourOpt c) (g.H s) (g.D s)
    (g.residual s) F
  witness : CoverInput c (meanBudget F)

theorem Structural.atShift (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsSpanningTree n T)
    {g : ShiftData (1 - ∑ e ∈ T, c e)} {s : ℚ} (a : Structural c g s)
    (grid : a.weights.sum ≤ 2*g.H s) : Nonempty (AtShift c g s) := by
  have mst := tourOpt_le hc (tour_of_tree hn hc hx ht)
  obtain ⟨v,w,hw,hw'⟩ := attained hn hc hx
  have budget := a.witness.cost hn hc
  unfold meanBudget at budget
  refine ⟨⟨3/2-tourOpt c, ⟨v,w,hw,by linarith⟩, by linarith, a.weights, grid,
    a.F, a.before, ?_⟩⟩
  linarith

/-- Open. This is a proposition and is never declared as an axiom. -/
def GraphEstimates : Prop :=
  ∀ {n : ℕ} (large : 9957 ≤ n) (c x : Vec n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (T : Finset (Label n)) (ht : IsKruskal (-c) T),
    9956 ≤ (T.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ T, c e →
    let g := (Grid.metricData (by omega) hc hx unit ht).shifts
    ∀ s : ℚ, (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ) → (s:ℝ) ∉ g.events →
      ∃ (a : Structural c g s) (r : Fin n), Grid.Allocation hc x r s a.weights

theorem GraphEstimates.construction (hyp : GraphEstimates) : Construction := by
  intro n hn c x hc hx rc rx unit T ht hs hm g s hi he
  obtain ⟨a,r,alloc⟩ := hyp hn c x hc hx rc rx unit T ht hs hm s hi he
  exact Structural.atShift (by omega) hc hx unit ht.1 a (alloc.budget (by omega) hc hx unit ht)

theorem draft_of_graph_estimates (hyp : GraphEstimates) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  draft_of_construction hyp.construction hn hc hx

theorem gap_of_graph_estimates (hyp : GraphEstimates) :
    integralityRatio Set.univ < advertised :=
  gap_of_construction hyp.construction

end Reservations
