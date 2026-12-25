import Reservations.PathParallelReserve

/-!
# Confinement at two terminals with at least three strings

After two interior vertices are removed a third string still connects
the two terminals. In particular a sole interior of any string has
no chord. The same bypass will be used for the ends of intact strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A S : Finset (Piece n)}
  {U V W X Z : Piece n}

theorem spare_string (hm : 3 ≤ (q.strings J).card) (U X : Piece n) :
    ∃ A ∈ q.strings J, U ∉ A ∧ X ∉ A := by
  by_contra! hn
  let C := cluster (core R.graph J) (J ∩ q.ordinary)
  have h : q.strings J ⊆ {C U,C X} := by
    intro A ha
    by_cases hu : U ∈ A
    · exact mem_insert.mpr (.inl (component_eq ha hu))
    exact mem_insert_of_mem (mem_singleton.mpr (component_eq ha (hn A ha hu)))
  have he := (card_le_card h).trans (card_insert_le _ _)
  rw [card_singleton] at he
  omega

theorem touches_terminal (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (ha : A ∈ q.strings J) (hv : V ∈ q.terminals J) :
    ∃ U ∈ A, (core R.graph J).Adj U V := by
  obtain ⟨p,r,hne,he⟩ := q.string_ends hj ht.ge ha
  have hp : p ∈ q.ends J A := he.symm ▸ mem_insert_self _ _
  have hr : r ∈ q.ends J A := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hp₁,hp₂,hp₃⟩ := directed_mem.mp hp
  obtain ⟨hr₁,hr₂,hr₃⟩ := directed_mem.mp hr
  by_cases h : V = p.2
  · subst V
    exact ⟨p.1,hp₁,hp₃⟩
  rw [q.two_other ht hp₂ hv hr₂ h hne.symm]
  exact ⟨r.1,hr₁,hr₃⟩

theorem parallel_reach (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (hv : V ∈ q.terminals J) (hz : Z ∈ q.terminals J)
    (hv' : V ∈ (J.erase U).erase X) (hz' : Z ∈ (J.erase U).erase X) :
    (remaining R.graph ((J.erase U).erase X)).Reachable V Z := by
  obtain ⟨A,ha,hu,hx⟩ := q.spare_string hm U X
  obtain ⟨P,hp,h₁⟩ := q.touches_terminal hj ht ha hv
  obtain ⟨Q,hq,h₂⟩ := q.touches_terminal hj ht ha hz
  have sub : A ⊆ (J.erase U).erase X := by
    intro D hd
    exact mem_erase.mpr ⟨fun eq => hx (eq ▸ hd),mem_erase.mpr
      ⟨fun eq => hu (eq ▸ hd),(mem_inter.mp (component_sub ha hd)).1⟩⟩
  let M := remaining R.graph ((J.erase U).erase X)
  have hp' : M.Adj V P := ⟨h₁.1.symm,hv',sub hp⟩
  have hq' : M.Adj Q Z := ⟨h₂.1,sub hq,hz'⟩
  exact hp'.reachable.trans (((component_connected ha _ hp _ hq).mono
    ((remaining_le core_le A).trans (remaining_mono _ sub))).trans hq'.reachable)

theorem parallel_sole (hj : J ∈ q.cyclic) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (hu : U ∈ J ∩ q.ordinary)
    (hv : V ∈ q.terminals J) (hz : Z ∈ q.terminals J)
    (he : usable R.graph J U = {V,Z}) :
    q.neighbors U = usable R.graph J U := by
  have hb := (mem_filter.mp hj).1
  refine Subset.antisymm ?_ (q.usable_neighbors (q.blocks.sub _ hb) _)
  intro X hx
  have hx' := q.witness_neighbors hb (mem_inter.mp hu).1 (mem_inter.mp hu).2 hx
  by_contra hn
  have hsub (Y) (hy : Y ∈ usable R.graph J U) : Y ∈ (J.erase U).erase X := by
    obtain ⟨h₁,h₂,_⟩ := mem_usable.mp hy
    exact mem_erase.mpr ⟨fun eq => hn (eq ▸ hy),mem_erase.mpr ⟨h₂.ne.symm,h₁⟩⟩
  apply chord_separates (mem_filter.mp hj).2 (mem_inter.mp hu).1 he hx'
    (q.neighbors_mem hx).2 hn
  exact q.parallel_reach hj ht hm hv hz (hsub V (by rw [he];simp)) (hsub Z (by rw [he];simp))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.parallel_sole
