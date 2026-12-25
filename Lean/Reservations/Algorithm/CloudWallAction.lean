import CloudWallErase
import CloudWallThrough
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Both orientations of each replacement are allowed when testing the
two components of an erased spoke. The unchanged prefix rows remain
available to replay ordinary parity immediately before the exchange. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open Incidence.Plan.Interleaved
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

abbrev Stage := (Entry × PinMenu) × Rows
abbrev OptionPair := Entry × Entry

def travel (n : ℕ) (g : Rows) (x y : Index) :=
  let left := PathBoard.search n g x.1
  let right := PathBoard.search n g x.2
  (left.contains y.1 && right.contains y.2) || (left.contains y.2 && right.contains y.1)

def options (s : Stage) : List OptionPair :=
  s.1.2.2.1.flatMap fun x => s.1.2.2.1.map fun y => (x,y)

def allowed (n : ℕ) (E : List Entry) (cur : Rows) (s : Stage) (v : OptionPair) :=
  let x := linkOf v.1
  let p := pinned s.1.2
  let graph := liveGraph E s.1.1 s.2 (without x cur)
  distinctChild n v.2 p && ((mirror cur).contains x &&
    (travel n graph x (linkOf p) && travel n graph x (linkOf v.2)))

def chosenPair (n : ℕ) (E : List Entry) (cur : Rows) (s : Stage) : OptionPair :=
  ((options s).filter (allowed n E cur s)).getD 0 default

def bank (s : Stage) : Rows :=
  linkOf (pinned s.1.2) :: linkOf (default : OptionPair).2 :: (options s).map fun q => linkOf q.2

def pulse (n : ℕ) (E : List Entry) (ord : List PairRow) (cur : Rows) (s : Stage) : Rows :=
  let t := chosenPair n E cur s
  let rest := without (linkOf t.1) cur
  let side := (treeJob s.1.2).2.2
  (if odd side (rest ++ replay (cur,ord)) then linkOf t.2 else linkOf (pinned s.1.2)) :: rest

noncomputable section
open scoped Classical
variable {n : ℕ} {g : Rows} {x y : Index} {o e : Label (n+1)}

def Connected (G : SimpleGraph (Fin (n+1))) (o e : Label (n+1)) :=
  ∀ u v, o = s(u,v) → ∃ a b, e = s(a,b) ∧ G.Reachable u a ∧ G.Reachable v b

theorem travel_iff {G : SimpleGraph (Fin (n+1))}
    (h : ∀ p q : Fin (n+1), (PathBoard.search (n+1) g p.val).contains q.val = true ↔ G.Reachable p q)
    (hx : Names o x) (hy : Names e y) : travel (n+1) g x y = true ↔ Connected G o e := by
  obtain ⟨i,j,rfl,rfl⟩ := hx
  obtain ⟨a,b,rfl,rfl⟩ := hy
  simp only [travel,Bool.or_eq_true,Bool.and_eq_true,h]
  constructor
  · intro pair u v eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair.elim (fun p => ⟨a,b,rfl,p⟩) (fun p => ⟨b,a,Sym2.eq_swap,p⟩)
    exact pair.elim (fun p => ⟨b,a,Sym2.eq_swap,p.symm⟩) (fun p => ⟨a,b,rfl,p.symm⟩)
  intro h'
  obtain ⟨a',b',eq,pa,pb⟩ := h' i j rfl
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨pa,pb⟩
  exact .inr ⟨pa,pb⟩

theorem listed_iff {M : RecursiveTSP.Pricing.Edges (n+1)} (cur : Copies M g)
    (hx : Names o x) : (mirror g).contains x = true ↔ o ∈ M := by
  obtain ⟨i,j,rfl,rfl⟩ := hx
  rw [List.contains_iff_mem,cur.mirror i j,Multiset.mem_toFinset]

theorem options_iff {s : Stage} {v : OptionPair} :
    v ∈ options s ↔ v.1 ∈ s.1.2.2.1 ∧ v.2 ∈ s.1.2.2.1 := by
  rcases v with ⟨a,b⟩
  simp [options]

end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.travel_iff
