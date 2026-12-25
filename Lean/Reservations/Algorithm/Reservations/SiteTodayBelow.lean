import Reservations.SiteTodayStatic
/-!
# Deriving static joins from preservation of lower bands (§11)

It is enough to preserve connectivity for individual labels inside the
lower bands. Composition yields the required connected cells even when
their original internal trees have been edited in several descendants.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2000000
set_option maxRecDepth 8800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {t h : ℝ} {K V : Piece n}
  {M N : Edges n} {a b : Fin n} {e : Label n}

def below (d : Bands c x) (j : ℤ) (M : Edges n) := M.filter (fun e => d.band e < d.s j)

def Preserved (d : Bands c x) (M : Edges n) : Prop :=
  ∀ j (a b : Fin n), c s(a,b) < d.s j → (support (below d j M)).Reachable a b

theorem transport {F : Labels n}
    (r : (edgeGraph F).Reachable a b)
    (hit : ∀ u v : Fin n, s(u,v) ∈ F → (support M).Reachable u v) :
    (support M).Reachable a b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hit _ _ (edgeGraph_adj.mp h).1).trans ih

theorem Preserved.joined (live : Preserved d M)
    (sub : ∀ a ∈ below d j M, a ∈ N) (cell : d.Cell j V) : Joined N V := by
  intro a ha b hb
  refine transport (cell.reach ha hb) (fun u v he => ?_)
  exact (live j u v (mem_filter.mp he).2).mono (supp_le sub)

theorem Preserved.full [NeZero n] (live : Preserved d M) : (support M).Connected := by
  refine ⟨?_⟩
  intro a b
  let e := s(a,b)
  have upper : c e < d.s (d.index e + 1) := by
    rcases lt_or_ge 0 (c e) with h|h
    · exact (d.index_spec e h).2
    exact h.trans_lt (d.positive _)
  exact (live _ a b upper).mono (supp_le fun _ he => (Multiset.mem_filter.mp he).1)

variable [NeZero n]

theorem Located.apart (z : Located L j t K) (y : Located L j t V) (ne : K ≠ V) :
    Disjoint K V :=
  disjoint_left.mpr fun _ ha hb => ne (z.shared y ha hb)

theorem Located.no_low (z : Located L j t K) (w : Band d j t) (le : d.band e < d.s j) :
    e ∉ cutEdges K := by
  intro cross
  obtain ⟨a,ha,b,hb,eq⟩ := mem_cutEdges_iff''.mp cross
  have mem : e ∈ d.F j := mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ cross,d.band_lt.mp le⟩
  have ne : a ≠ b := fun id => mem_compl.mp hb (id ▸ ha)
  rw [eq] at mem
  exact mem_compl.mp hb (z.below w a ha b (edgeGraph_adj.mpr ⟨mem,ne⟩).reachable)

theorem Located.no_cross (z : Located L j t K) (y : Located L j t V)
    (inside : e ∈ insideEdges K) : e ∉ cutEdges V := by
  intro hcut
  obtain ⟨a,ha,b,hb,eq⟩ := mem_cutEdges_iff''.mp hcut
  have hin := (mem_insideEdges.mp inside).2
  have aK := hin a (by rw [eq];exact Sym2.mem_mk_left _ _)
  have bK := hin b (by rw [eq];exact Sym2.mem_mk_right _ _)
  exact mem_compl.mp hb (z.shared y aK ha ▸ bK)

theorem Located.stable (z : Located L j t K) (w : Band d j t)
    (inside : e ∈ insideEdges K) (band : d.band e = d.s j) : L.stage e = 0 := by
  rcases L.stage_cases e with h|⟨i,hi⟩
  · exact h
  obtain ⟨lev,hit⟩ := (L.stage_spec hi).1
  have same := d.strict_price.injective (lev.symm.trans band)
  have dis := z.free w (w.active same)
  have aux {U : Piece n} (sub : U ⊆ L.U i ∪ L.V i) (h : e ∈ cutEdges U) : False := by
    obtain ⟨a,ha,b,_,eq⟩ := mem_cutEdges_iff''.mp h
    exact disjoint_left.mp dis (sub ha)
      ((mem_insideEdges.mp inside).2 a (by rw [eq];exact Sym2.mem_mk_left _ _))
  exact ((mem_union.mp hit).elim (aux subset_union_left) (aux subset_union_right)).elim

variable {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}

theorem lower_slab (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204) :
    ∀ e ∈ below d j M, e ∈ slab A h j M := by
  intro e he
  obtain ⟨mem,lo⟩ := Multiset.mem_filter.mp he
  refine Multiset.mem_filter.mpr ⟨mem,(d.band_lt.mp lo).trans_le (d.monotone (by omega)),
    .inl lo,?_⟩
  exact fun _ hK => ((A j).locate hK).no_low (window d j hh) lo

theorem internal_slab (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (z : Located L j (ceiling d j h) K) (inside : e ∈ insideEdges K)
    (up : c e < ceiling d j h) (band : d.band e = d.s j) (mem : e ∈ M) :
    e ∈ slab A h j M := by
  refine Multiset.mem_filter.mpr ⟨mem,up.trans_le (window d j hh).2,
    .inr (z.stable (window d j hh) inside band),?_⟩
  exact fun _ hK => z.no_cross ((A j).locate hK) inside

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.lower_slab
#print axioms Reservations.Assembly.Discount.Cutoff.internal_slab
