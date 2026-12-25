import CloudBlockListed
import Reservations.PathEditJump
import Reservations.PathSoftLine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A bypass is shortest precisely when no other crossing chord has
a smaller tree segment. Deleting each vertex in turn identifies that
segment without enumerating subsets of a block. -/
namespace Reservations.Paper.Basis.Bypass
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
open SimpleGraph MetricTSP
set_option maxHeartbeats 2600000
set_option maxRecDepth 9600

abbrev Choice := (Arc × Arc) × Index
abbrev Panel := Sections.Panel

def support (z : Panel) (a : Arc) (w : Cell) :=
  let n := z.1.1.1.1.1
  equalCity n a.1 w || !(Pendant.branch n z.2.2 z.2.1 w a.1 a.2)

def span (z : Panel) (a : Arc) :=
  (distinctCells z.1.1.1.1.1 (z.2.1.filter (support z a))).length

def crossing (z : Panel) (u : Cell) (a : Arc) :=
  let n := z.1.1.1.1.1
  !(equalCity n a.1 u) && (!(equalCity n a.2 u) &&
    (Measure.adjacent z.1.1.1 a && !(Pendant.branch n z.2.2 z.2.1 u a.1 a.2)))

def chords (z : Panel) (u : Cell) :=
  (z.2.1.product z.2.1).filter (crossing z u)

def shortest (z : Panel) (u : Cell) :=
  let A := chords z u
  A.filter fun a => !(sees A fun b => decide (span z b < span z a))

def pivot (z : Panel) (u : Cell) (a : Arc) :=
  let n := z.1.1.1.1.1
  let pass := passes z.1.1.1 z.1.1.2
  pass (u,a.1) && (pass (u,a.2) && (!(equalCity n a.1 a.2) &&
    (!(sees z.2.1 (Sections.highDegree (z,(u,a.1)) a.2)) &&
      !(Pendant.branch n z.2.2 z.2.1 u a.1 a.2))))

def pairs (z : Panel) (u : Cell) := (z.2.1.product z.2.1).filter (pivot z u)

def entries (z : Panel) (u : Cell) : List Choice :=
  let v := z.1.1.1
  let cuts := (pairs z u).product (shortest z u)
  (cuts.product (edgePairs v.1.1)).filter fun e => below v e.1.2 e.2

def options (p : History) (K : Cells) (rows : List Row) (U : Cell) :=
  entries (p,K,Sections.links rows) U

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J D : Finset (Piece n)} {K F : Cells}
    {cs xs : List ℚ} {s : ℚ} {L : List Location} {E : List Arc}
    {T : Labels q.final.card} {U W : Cell} {a b : Arc}
    {l : Label q.final.card → Label n}

local notation "v₀" => ((n,cs,xs),s)
local notation "h₀" => ((v₀,F),L)
local notation "z₀" => (h₀,K,E)
local notation "M" => members n
local notation "Q" => q.indexed T

theorem measure_segment (hk : reads n K = J) (he : Ribbon.Presents n E Q)
    (hf : (Q).IsAcyclic) (sub : D ⊆ J) (sg : Segment Q D (M a.1) (M a.2))
    (ne : M a.1 ≠ M a.2) :
    span z₀ a = D.card := by
  have ok (w : Cell) : support z₀ a w = true ↔ M w ∈ D := by
    by_cases eq : M a.1 = M w
    · have left : M w ∈ D := eq ▸ sg.left
      simp [support,equalCity_iff,eq,left]
    simp only [support,Bool.or_eq_true,equalCity_iff,eq,false_or,Bool.not_eq_true',
      ← Bool.not_eq_true,Pendant.branch_iff hk he (sub sg.left) eq]
    constructor
    · intro cut
      exact by_contra fun no => cut ((sg.connected _ sg.left _ sg.right).mono
        (remaining_mono _ (subset_erase.mpr ⟨sub,no⟩)))
    intro mem h
    exact Soft.separates sg hf ne mem (h.mono
      (remaining_mono _ (erase_subset_erase _ (subset_univ J))))
  have sets : reads n (K.filter (support z₀ a)) = D := by
    ext V
    rw [reads_iff]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (ok w).mp (List.mem_filter.mp hw).2
    intro hv
    obtain ⟨w,hw,rfl⟩ := reads_iff.mp (hk.symm ▸ sub hv)
    exact ⟨w,List.mem_filter.mpr ⟨hw,(ok w).mpr hv⟩,rfl⟩
  unfold span
  rw [distinct_length,sets]

theorem crossing_iff (h : Context R cs xs s) (hk : reads n K = J)
    (he : Ribbon.Presents n E Q) (ha : a.1 ∈ K) (hb : a.2 ∈ K) :
    crossing z₀ U a = true ↔ M a.1 ∈ J.erase (M U) ∧ M a.2 ∈ J.erase (M U) ∧
      R.graph.Adj (M a.1) (M a.2) ∧ ¬(remaining Q (J.erase (M U))).Reachable (M a.1) (M a.2) := by
  have hm : M a.1 ∈ J := hk ▸ reads_iff.mpr ⟨_,ha,rfl⟩
  have hn : M a.2 ∈ J := hk ▸ reads_iff.mpr ⟨_,hb,rfl⟩
  simp only [crossing,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    equalCity_iff,mem_erase,hm,hn,and_true,h.adjacent_iff]
  exact and_congr_right fun ne => and_congr_right fun _ => and_congr_right fun _ =>
    not_congr (Pendant.branch_iff hk he hm ne _)

end
end Reservations.Paper.Basis.Bypass
#print axioms Reservations.Paper.Basis.Bypass.measure_segment
