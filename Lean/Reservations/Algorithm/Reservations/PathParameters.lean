import Reservations.PathActualLayer

/-!
# The block parameters m, p, q, j and a from the actual forest
The selected heavy components are precisely the nontrivial ones
and the counted isolates. Every nontrivial component has at least
two terminals when the block has at least two.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V : Piece n} {A : Finset (Piece n)}

def isolates (J : Finset (Piece n)) := (q.terminals J).filter (q.isolate J)
def heavyClasses (H : Labels q.final.card) (J : Finset (Piece n)) :=
  Residual.selected (q.indexed H) J (q.terminals J)

theorem terminal_sub (J : Finset (Piece n)) : q.terminals J ⊆ J := sdiff_subset

theorem counted_sub (J : Finset (Piece n)) (t : ℝ) : q.counted J t ⊆ q.terminals J := by
  intro U hu
  obtain ⟨hu,h,_⟩ := mem_filter.mp (mem_filter.mp hu).1
  exact mem_sdiff.mpr ⟨hu,(mem_sdiff.mp h).2⟩

theorem uncounted_iff {t : ℝ} :
    U ∈ q.uncounted J t ↔ U ∈ q.terminals J ∧ U ∉ q.counted J t := mem_sdiff

theorem ordinary_kept (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    Retains (core R.graph J) (q.indexed H) J (q.terminals J) := by
  intro U hu hn V hv he
  have ho : U ∈ q.ordinary := by_contra fun h => hn (mem_sdiff.mpr ⟨hu,h⟩)
  exact q.basis_join hh hj hu ho (mem_usable.mpr ⟨hv,he.1,he.2⟩)

theorem terminals_simple (hh : Forest H (q.heavyPool J)) :
    SimpleOutside (q.indexed H) J (q.terminals J) := by
  apply outside_independent
  intro u hu v hv he
  exact (q.basis_touches hh he).elim (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2

theorem unabsorbed_eq (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hA : A ⊆ q.terminals J) :
    unabsorbed (q.indexed H) J A = q.isolates J ∩ A := by
  ext U
  rw [mem_inter,unabsorbed,mem_filter,isolates,mem_filter]
  constructor
  · rintro ⟨hu,hs⟩
    have h := (mem_sdiff.mp (hA hu)).1
    refine ⟨⟨hA hu,Finset.disjoint_left.mpr fun V hv ho => ?_⟩,hu⟩
    have hr := (q.basis_join hh hj (mem_usable.mp hv).1 ho (usable_symm h hv)).symm
    exact (mem_sdiff.mp (hA (hs (mem_cluster.mpr ⟨(mem_usable.mp hv).1,hr⟩)))).2 ho
  rintro ⟨⟨hu,hn⟩,hu'⟩
  refine ⟨hu',fun V hv => ?_⟩
  refine propagate_reachable (mem_cluster.mp hv).2 (fun V => U = V) rfl ?_ |>.symm ▸ hu'
  intro u v he ha
  subst u
  have ho := (q.basis_touches hh ha.1).resolve_left (mem_sdiff.mp hu).2
  exact (Finset.disjoint_left.mp hn (q.basis_core hj hh ha.1) ho).elim

theorem component_count (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) :
    (clusters (q.indexed H) J).card = (q.heavyClasses H J).card+(q.isolates J).card := by
  rw [selected_card (q.terminal_sub J) (q.terminals_simple hh),
    q.unabsorbed_eq hj hh Subset.rfl,inter_eq_left.mpr (show q.isolates J ⊆ q.terminals J
      from filter_subset _ _)]
  rfl

theorem classes_bound (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : 2 ≤ (q.terminals J).card) :
    2*(q.heavyClasses H J).card+(q.isolates J).card ≤ (q.terminals J).card := by
  have h := two_exits (mem_filter.mp hj).2.core_biconnected
    (q.ordinary_kept hj hh) (q.terminal_sub J) ht
  rw [q.unabsorbed_eq hj hh Subset.rfl,inter_eq_left.mpr
    (show q.isolates J ⊆ q.terminals J from filter_subset _ _)] at h
  exact h

end Reservations.Bands.Region.Schedule
