import Reservations.PathAdvanceTraceInterval

/-!
# Routing all single claims simultaneously

First reserve at most f per exceptional edge. A single claim is one
whose remaining cost is covered by one eligible edge. Keep only those
without a stop, and choose their intervals simultaneously.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchBatch
variable (M : q.BranchBatch H T J)

/-- A claimant is stopped as soon as a barrier is visible along an
open trace. This includes all endpoint and interior stops, and also
controls chords leading to isolates through another component. -/
def visibleStops := M.claimants.filter fun U =>
  ∃ e ∈ q.referrals H T J, M.Exit U e

theorem boundary_visible : M.boundaryStops ⊆ M.visibleStops := by
  intro U hu
  have claim : U ∈ M.claimants := by
    rcases mem_union.mp hu with h|h <;> exact (mem_filter.mp h).1
  exact mem_filter.mpr ⟨claim,M.boundary_exit hu⟩

theorem visible_count : M.visibleStops.card ≤ (q.referrals H T J).card := by
  obtain ⟨P,hp⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hp).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! key good loc using fun U (hu : U ∈ M.visibleStops) => (mem_filter.mp hu).2
  refine card_le_card_of_injOn key good ?_
  intro U hu V hv eq
  exact M.exit_unique (loc U hu) (eq ▸ loc V hv)

def traceDue (U) := M.due U - ((M.exceptional U).card:ℝ)*(Column.f:ℝ)
def traceRate (U) := (1+Paths.Global.T)*M.traceDue U

def simpleClaims := M.claimants.filter fun U =>
  ∃ e ∈ M.fiber U, q.branchEligible H T J U (M.tip e) ∧
    M.traceDue U ≤ face x U (M.tip e) - surcharge x (M.tip e) - q.loss U

def traceSingles := M.simpleClaims \ M.visibleStops

theorem simple_sub : M.simpleClaims ⊆ M.claimants := filter_subset _ _
theorem trace_sub : M.traceSingles ⊆ M.claimants := sdiff_subset.trans M.simple_sub

theorem trace_clear (hu : U ∈ M.traceSingles) : U ∉ M.boundaryStops :=
  fun h => (mem_sdiff.mp hu).2 (M.boundary_visible h)

theorem single_cap (hx : x ∈ subtourLP n) (hq : q.Full)
    (hu : U ∈ M.simpleClaims) : M.traceDue U ≤ (Column.f:ℝ) := by
  obtain ⟨e,he,_,hs⟩ := (mem_filter.mp hu).2
  have a := M.assigned he
  linarith only [hs,q.raw_deficit hx hq M.path.rel.1 a.owner a.usable_link]

theorem trace_iso (hu : U ∈ M.traceSingles) : 1 ≤ (q.isolates J).card :=
  lt_of_lt_of_le (card_pos.mpr ⟨U,M.trace_sub hu⟩) M.claim_count

structure TracePlan where
  link : Piece n → Label q.final.card
  far : Piece n → Piece n
  inside : Piece n → Finset (Piece n)
  member : ∀ U ∈ M.traceSingles, link U ∈ M.fiber U
  good : ∀ U ∈ M.traceSingles, q.branchEligible H T J U (M.tip (link U))
  payment : ∀ U ∈ M.traceSingles,
    M.traceDue U ≤ face x U (M.tip (link U))-surcharge x (M.tip (link U))-q.loss U
  segment : ∀ U ∈ M.traceSingles, q.TwinSegment J U (M.tip (link U)) (far U) (inside U)
  outside : ∀ U ∈ M.traceSingles, M.tip (link U) ∉ inside U
  inside_free : ∀ U ∈ M.traceSingles, inside U ⊆ M.free
  clear : ∀ U ∈ M.traceSingles, ¬q.barrier H T J (far U)
  via : ∀ U ∈ M.traceSingles, ∀ V ∈ inside U, M.OpenTrace U V ∧ U ≠ V ∧ ¬q.barrier H T J V

theorem has_trace : Nonempty M.TracePlan := by
  obtain ⟨U,hu⟩ := M.path.rel.2.1
  obtain ⟨i,_⟩ := q.U_onto (q.ordinary_final (mem_inter.mp hu).2)
  let _ : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! l hl ok hp using fun U (hu : U ∈ M.traceSingles) =>
    (mem_filter.mp (mem_sdiff.mp hu).1).2
  choose! z I hI hno free clear via using fun U (hu : U ∈ M.traceSingles) =>
    M.open_interval (hl U hu) (ok U hu) (M.trace_clear hu)
  exact ⟨l,z,I,hl,ok,hp,hI,hno,free,clear,via⟩

namespace TracePlan
variable {M} (A : M.TracePlan)
def cost (U) := q.tipDebit (insert U (A.inside U)) (A.far U)
def support (U) := insert U (A.inside U)

theorem arrow (hu : U ∈ M.traceSingles) :
    q.TraceDirection H T J U (M.tip (A.link U)) :=
  (M.assigned (A.member U hu)).forward_trace (A.good U hu)

theorem disjoint_far (hu : U ∈ M.traceSingles) (hv : V ∈ M.traceSingles)
    (h : A.far V = A.far U) (hne : U ≠ V) : Disjoint (A.support U) (A.support V) := by
  apply (A.arrow hu).disjoint_at (A.segment U hu) (A.arrow hv) (h ▸ A.segment V hv) hne
  · exact fun e => (mem_sdiff.mp (A.inside_free V hv e)).2 (mem_filter.mp (M.trace_sub hu)).1
  exact fun e => (mem_sdiff.mp (A.inside_free U hu e)).2 (mem_filter.mp (M.trace_sub hv)).1

theorem far_joint (zero : q.cycles J = 0) (hu : U ∈ M.traceSingles) (hv : V ∈ M.traceSingles)
    (h : A.far V = A.far U) (hne : U ≠ V) (hx : x ∈ subtourLP n) :
    A.cost U + A.cost V ≤ unitVa x (A.far U) := by
  unfold cost
  rw [h]
  exact (A.arrow hu).common_debit (A.segment U hu) (A.arrow hv)
    (h ▸ A.segment V hv) zero (A.clear U hu) hx (M.trace_iso hu) (A.disjoint_far hu hv h hne)

theorem hits_le (Z : Piece n) :
    (M.traceSingles.filter fun U => A.far U = Z).card ≤ 2 := by
  refine M.approach_two (Z:=Z) ?_
  intro U membership
  obtain ⟨hu,eq⟩ := mem_filter.mp membership
  subst Z
  have s := A.segment U hu
  exact ⟨M.open_neighbor (M.trace_sub hu) (M.trace_clear hu)
    (mem_sdiff.mpr ⟨s.tip,s.apart⟩) (q.neighbors_mem s.supported).2,s.different,A.clear U hu⟩

def passing (W) := M.traceSingles.filter fun U => W ∈ A.inside U

theorem passing_le (W) : (A.passing W).card ≤ 2 :=
  M.approach_two (Z:=W) (I:=A.passing W) fun U hu => A.via U (mem_filter.mp hu).1 W (mem_filter.mp hu).2

end TracePlan
end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.passing_le
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.has_trace
