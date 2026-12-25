import Reservations.SpokeAdvanceMatchedPiece
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A removable terminal yields an incident pool edge on its own path.
Discarding that edge preserves every other matched connection. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Incidence Incidence.Plan RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 630000
set_option maxRecDepth 6400
variable {n : ℕ} {E F : Labels (n+1)} {u v : Fin (n+1)} {K : Piece (n+1)}
  {e : Label (n+1)} {ι : Type*} [DecidableEq ι] {S : Finset ι}
  {a b : ι → Fin (n+1)}

def touches (E : Labels (n+1)) (K : Piece (n+1)) (e : Label (n+1)) : Prop :=
  ∃ w ∈ e, component E w = K

theorem incident (between : (support (E ∪ F).val).Reachable u v)
    (apart : component E u ≠ component E v)
    (hk : component E u = K ∨ component E v = K) :
    ∃ e ∈ F, touches E K e ∧
      Links (component (E ∪ F.erase e) u) (component (E ∪ F.erase e) v) e := by
  let R := F.filter (touches E K)
  let N := E ∪ (F \ R)
  have eq : N ∪ R = E ∪ F := by
    rw [show N = E ∪ (F \ R) from rfl,union_assoc,sdiff_union_of_subset (filter_subset _ _)]
  have blocked {x y : Fin (n+1)} (hx : component E x = K)
      (h : (support N.val).Reachable x y) : component E y = K := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact hx
    | @cons a b c h p ih =>
      apply ih
      rcases mem_union.mp (show s(a,b) ∈ N from h.1) with base|pool
      · exact (same (reach_of_mem (N:=E.val) base rfl)).symm.trans hx
      exact ((mem_sdiff.mp pool).2 (mem_filter.mpr ⟨(mem_sdiff.mp pool).1,a,
        Sym2.mem_mk_left _ _,hx⟩)).elim
  have no : ¬ (support N.val).Reachable u v := by
    intro h
    rcases hk with hu|hv
    · exact apart (hu.trans (blocked hu h).symm)
    exact apart ((blocked hv h.symm).trans hv.symm)
  obtain ⟨e,he,x,hx,y,hy,h⟩ := Route.choose (E:=N) (F:=R) (by rw [eq]; exact between) no
  have sub : N ∪ R.erase e ⊆ E ∪ F.erase e := by
    intro f hf
    rcases mem_union.mp hf with hn|hr
    · rcases mem_union.mp hn with hb|hm
      · exact mem_union_left _ hb
      exact mem_union_right _ (mem_erase.mpr
        ⟨fun eq => (mem_sdiff.mp hm).2 (eq.symm ▸ he),(mem_sdiff.mp hm).1⟩)
    exact mem_union_right _ (mem_erase.mpr
      ⟨(mem_erase.mp hr).1,(mem_filter.mp (mem_erase.mp hr).2).1⟩)
  exact ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,x,Route.sub sub u hx,y,Route.sub sub v hy,h⟩

def terminal (E : Labels (n+1)) (a b : ι → Fin (n+1)) (i : ι) : Finset (Piece (n+1)) :=
  {component E (a i),component E (b i)}

structure Pairs (E F : Labels (n+1)) (S : Finset ι) (a b : ι → Fin (n+1)) : Prop where
  path : ∀ i ∈ S, (support (E ∪ F).val).Reachable (a i) (b i)
  split : ∀ i ∈ S, component E (a i) ≠ component E (b i)
  apart : (S : Set ι).PairwiseDisjoint (terminal E a b)

theorem Pairs.step (P : Pairs E F S a b) (hn : S.Nonempty) :
    ∃ i ∈ S, ∃ e ∈ F, Pairs E (F.erase e) (S.erase i) a b ∧
      (∃ x ∈ e, component E x ∈ terminal E a b i) ∧
      Links (component (E ∪ F.erase e) (a i)) (component (E ∪ F.erase e) (b i)) e := by
  let N := S.biUnion (terminal E a b)
  have left (i) : component E (a i) ∈ terminal E a b i := mem_insert_self ..
  have right (i) : component E (b i) ∈ terminal E a b i := mem_insert_of_mem (mem_singleton_self _)
  have ne : N.Nonempty := by
    obtain ⟨j,hj⟩ := hn
    exact ⟨_,mem_biUnion.mpr ⟨j,hj,left j⟩⟩
  obtain ⟨K,hK,remove⟩ := last_vertex (graph E F) N ne
  obtain ⟨i,hi,hKi⟩ := mem_biUnion.mp hK
  have ends : component E (a i) = K ∨ component E (b i) = K :=
    (mem_insert.mp hKi).imp Eq.symm (fun h => (mem_singleton.mp h).symm)
  obtain ⟨e,he,touch,links⟩ := incident (P.path i hi) (P.split i hi) ends
  have localEdge : ∃ x ∈ e, component E x ∈ terminal E a b i := by
    obtain ⟨x,hx,eq⟩ := touch
    exact ⟨x,hx,eq.symm ▸ hKi⟩
  refine ⟨i,hi,e,he,⟨?_,fun j hj => P.split j (mem_of_mem_erase hj),?_⟩,localEdge,links⟩
  · intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have off : K ∉ terminal E a b j :=
      fun hk => disjoint_left.mp (P.apart hj hi ne) hk hKi
    exact project_back touch (remove _ (mem_biUnion.mpr ⟨j,hj,left j⟩) _
      (mem_biUnion.mpr ⟨j,hj,right j⟩) (fun eq => off (eq ▸ left j))
      (fun eq => off (eq ▸ right j)) (project (P.path j hj)))
  exact fun _ hi _ hj ne => P.apart (mem_of_mem_erase hi) (mem_of_mem_erase hj) ne

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Pairs.step
