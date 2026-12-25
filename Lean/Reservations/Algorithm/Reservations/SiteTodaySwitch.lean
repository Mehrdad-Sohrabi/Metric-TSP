import Reservations.SiteTodayIncident
/-!
# The simultaneous switch schedule from a physical completion (§11)

Ordinary interleaving, constituent connectivity and the list of
retained labels determine every switch. There is no sequential
reachability assumption. The order and starting invariants are proved
from the original Kruskal graph.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 1800000
set_option maxRecDepth 8900
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {Q : Plan n m}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "ℛ" => row J A hh hc hT
theorem untouched (r s : (ℱ).Index) (le : s.1.val ≤ r.1.val) (Z : Edges n) :
    ∀ a ∈ (ℛ r).spokes, a ∉ slab A h s.1 Z := by
  intro a ha
  have hs := avoids_aux (A:=A) (i:=r.1) (j:=s.1) (hh:=hh) (K:=r.2.val)
    (a:=a) le (called J A hh hc hT r)
  exact hs ha Z

variable (σ : Fin k ≃ (family J A hh hc hT).Index)
def IsSorted : Prop :=
  ∀ ⦃i l⦄, i < l → (σ l).1.val < (σ i).1.val ∨
    ((σ l).1.val = (σ i).1.val ∧ (ℬ).atTime (σ i) ≤ (ℬ).atTime (σ l))

theorem sorted : IsSorted J A hh hc hT (sequence J A hh hc hT) :=
  fun _ _ => ordered J A hh hc hT

structure Placement (E : Interleaved Q k) where
  sorted : IsSorted J A hh hc hT σ
  atTest : Equiv.Perm (Fin k)
  remaining : Fin k → ℕ
  layers : ∀ j ∈ J, AvailableLayer A hh j (slab A h j (E.core + fixedLinks E)) E.core
  tests : ∀ i, E.U (atTest i) = E.A (atTest i)
  left : ∀ i, E.A (atTest i) = (ℱ).child (σ i).1 (σ i).2
  right : ∀ i, E.B (atTest i) = (ℱ).rest (σ i).1 (σ i).2
  all : ∀ i, E.S (atTest i) = betweenEdges (E.A (atTest i)) (E.B (atTest i))
  pick : ∀ i, E.edge (atTest i) = repair J A hh hc hT (σ i)
  after : ∀ i (j : Fin m), j.val < remaining i →
    Q.a j ∉ cutEdges (E.U (atTest i)) ∧ Q.b j ∉ cutEdges (E.U (atTest i))
  before : ∀ i j, i ≤ j → ∀ v : Fin m, remaining i ≤ v.val →
    ∀ a ∈ (ℛ (σ j)).spokes, a ∉ cutEdges (Q.U v)

variable {J A hh hc hT σ} {E : Interleaved Q k}

def Placement.schedule (B : Placement J A hh hc hT σ E) : MultilevelSchedule E where
  row := fun i => ℛ (σ i)
  price := fun i => (ℬ).atTime (σ i)
  π := fun i => filterPrice A (σ i).1
  N := fun i => slab A h (σ i).1 (E.core + fixedLinks E)
  fixed := by
    exact fun _ _ he => (Multiset.mem_filter.mp he).1
  future := by
    intro i l lt
    have le : (σ l).1.val ≤ (σ i).1.val :=
      (B.sorted lt).elim le_of_lt (fun q => q.1.le)
    exact untouched J A hh hc hT (σ i) (σ l) le (E.core + fixedLinks E)
  joined := by
    exact fun i =>
      (B.layers _ (σ i).1.property).groups _ (Board.at_piece (A:=A (σ i).1) (hh:=hh) (K:=(σ i).2.val) (called J A hh hc hT (σ i)))
  internal := by
    exact fun i _ he => (Multiset.mem_filter.mp he).2.2.2 _
      (Board.at_piece (A:=A (σ i).1) (hh:=hh) (K:=(σ i).2.val) (called J A hh hc hT (σ i)))
  low := by
    exact fun i _ he => low J A hh hc hT (σ i) he
  incident := by
    intro i a ha
    rw [on_time]
    exact incident (K:=(σ i).2.val) (j:=(σ i).1) A hh (B.layers (σ i).1 (σ i).1.property) (called J A hh hc hT (σ i)) a ha
  spans := by
    intro i a ha
    rw [on_time]
    exact reaches (K:=(σ i).2.val) (j:=(σ i).1) A hh (B.layers (σ i).1 (σ i).1.property) (called J A hh hc hT (σ i)) a ha
  order := by
    intro i k lt
    rcases B.sorted lt with hl|⟨same,time⟩
    · exact .inr (fun _ he => isolated J A hh hc hT (σ i) (σ k) hl.ne' he)
    exact .inl ⟨congrArg (fun j => slab A h j (E.core + fixedLinks E)) same,
      congrArg (filterPrice A) same,time,fun _ he =>
        same_away J A hh hc hT (σ i) (σ k) (σ.injective.ne lt.ne) same.symm he Subset.rfl⟩
  atTest := B.atTest
  remaining := B.remaining
  test := by
    intro i a ha
    rw [B.tests i,B.left i]
    exact test J A hh hc hT (σ i) a ha
  earlier := by
    intro i j lt a ha
    rw [B.tests j,B.left j]
    have p := good J A hh hc hT (σ j)
    rcases B.sorted lt with low|⟨same,_⟩
    · exact p.cell.no_cut ((interval J A hh hc hT (σ i) ha).trans_lt (d.strict_price low))
    exact same_away J A hh hc hT (σ i) (σ j) (σ.injective.ne lt.ne') same ha p.subset
  after := B.after
  before := B.before

def Placement.reattach (B : Placement J A hh hc hT σ E)
    (W : Realized L T) (Y : ℤ → Piece n → Labels n) (released : ℝ)
    (restore : B.schedule.Restoration) (omitted : Edges n)
    (whole : beforeRepairs E + omitted = (ℱ).edited Y + forestEdges J A hh)
    (paid : (ℬ).reductions ≤ cost (Windows.clipped d) omitted +
      ordinarySavings Q x (Windows.clipped d) - ordinarySavings W.plan x (Windows.clipped d) + released) :
    Reattachment J A hh hc hT W Y released where
  m := m
  k := k
  plan := Q
  extra := E
  switches := B.schedule
  e := σ
  rows := fun _ => rfl
  sides := fun i => ⟨B.left i,B.right i⟩
  tested := B.tests
  allowed := B.all
  reserve := B.pick
  restore := restore
  omitted := omitted
  complete := whole
  recovered := paid

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Placement.schedule
#print axioms Reservations.Assembly.Discount.Cutoff.Placement.reattach
