import Reservations.CloudJointMatching
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Expensive tree labels separating two contacts of the same member -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route Incidence.Plan.Interleaved
set_option maxHeartbeats 2300000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

def essential (W : Realized L T) (i : Fin L.m) :=
  (candidates W i).filter fun e => ∃ U ∈ (L.step i).ends,
    ∃ X ∈ L.finalContactsAt i U, ∃ Y ∈ L.finalContactsAt i U, ∃ u ∈ X, ∃ v ∈ Y,
      (edgeGraph (T ∩ L.lowPrefix (Route.top L i))).Reachable u v ∧
      ¬(edgeGraph (T.erase e)).Reachable u v

namespace CutTree

open SimpleGraph in
theorem prune {F G : Labels (n+1)} (acy : (edgeGraph T).IsAcyclic) (sub : F ⊆ T)
    (path : (edgeGraph F).Reachable u v)
    (keep : ∀ e ∈ F, ¬(edgeGraph (T.erase e)).Reachable u v → e ∈ G) :
    (edgeGraph G).Reachable u v := by
  obtain ⟨p,hp⟩ := path.some.toPath
  have extend : ∀ f ∈ p.edges, f ∈ (edgeGraph T).edgeSet := by
    intro f hf
    have h := p.edges_subset_edgeSet hf
    induction f using Sym2.ind with
    | _ a b => exact edgeGraph_mono sub h
  refine ⟨p.transfer _ ?_⟩
  intro e he
  have h := p.edges_subset_edgeSet he
  have req : ¬(edgeGraph (T.erase e)).Reachable u v := by
    intro reach
    obtain ⟨q,hq⟩ := reach.some.toPath
    have alt : ∀ f ∈ q.edges, f ∈ (edgeGraph T).edgeSet := by
      intro f hf
      have g := q.edges_subset_edgeSet hf
      induction f using Sym2.ind with
      | _ a b => exact edgeGraph_mono (erase_subset _ _) g
    have same := (acy.subsingleton_path u v).elim ⟨p.transfer _ extend,by rwa [Walk.isPath_transfer]⟩
      ⟨q.transfer _ alt,by rwa [Walk.isPath_transfer]⟩
    have eq : p.transfer _ extend = q.transfer _ alt := congrArg Subtype.val same
    rw [←Walk.edges_transfer _ extend,eq,Walk.edges_transfer] at he
    have g := q.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b => exact (mem_erase.mp (edgeGraph_adj.mp g).1).1 rfl
  induction e using Sym2.ind with
  | _ a b => exact edgeGraph_adj.mpr ⟨keep _ (edgeGraph_adj.mp h).1 req,(edgeGraph_adj.mp h).2⟩

def tip (X : Piece (n+1)) := if h : X.Nonempty then h.choose else 0

def core (_W : Realized L T) (R : d.Region) := T ∩ L.lowPrefix (d.s (R.level+1))

def rest (W : Realized L T) (R : d.Region) (A : Finset (Fin L.m)) :=
  core W R \ A.biUnion (essential W)

def key (W : Realized L T) (R : d.Region) (A : Finset (Fin L.m)) (X : Piece (n+1)) :=
  spanAt (rest W R A) (tip X)

theorem tip_mem (hX : X ∈ (L.localPlan R).final) : tip X ∈ X := by
  have h := (R.mem_children.mp ((L.localPlan _).final_sub hX)).1.nonempty
  rw [tip,dite_eq_left h]
  exact h.choose_spec

theorem no_cheap (he : e ∈ essential W i) : d.s (L.site i).level ≤ c e := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp (mem_filter.mp he).1
  have w : Band d (L.site i).level (splitAt L i 0.025) :=
    window _ _ (by constructor <;> norm_num)
  exact w.1.le.trans (mem_filter.mp h).2

theorem tree_early (reg : ∀ i ∈ A, L.site i = R) (hi : L.site i = R) :
    T ∩ d.F R.level ⊆ rest W R A := by
  intro e he
  obtain ⟨ht,hf⟩ := mem_inter.mp he
  have low : d.F R.level ⊆ L.lowPrefix (d.s (R.level+1)) := by
    rw [←hi]
    exact L.lower_prefix ((top_band L i).active rfl)
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht,low hf⟩,?_⟩
  intro hit
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hit
  have ge := no_cheap h
  rw [reg j hj] at ge
  exact (mem_filter.mp hf).2.not_ge ge

theorem early (hT : Bands.Greedy L.priorityKey T) (hi : i ∈ A)
    (hu : U ∈ (L.step i).ends) (hX : X ∈ L.finalContactsAt i U) (hY : Y ∈ L.finalContactsAt i U)
    (same : key W (L.site i) A X = key W (L.site i) A Y) :
    part L (splitAt L i 0.025) X = part L (splitAt L i 0.025) Y := by
  let F := rest W (L.site i) A
  let K := part L (Route.top L i) X
  have fx := (mem_filter.mp hX).2
  have fy := (mem_filter.mp hY).2
  have hx' : X ∈ contacts L i := by
    rcases mem_insert.mp hu with a|a
    · rw [a] at hX
      exact mem_union_left _ hX
    rw [mem_singleton.mp a] at hX
    exact mem_union_right _ hX
  have w : Band d (L.site i).level (splitAt L i 0.025) :=
    window _ _ (by constructor <;> norm_num)
  have fp : F ⊆ T ∩ L.lowPrefix (Route.top L i) := sdiff_subset
  have route : (edgeGraph F).Reachable (tip X) (tip Y) := span_eq_iff.mp same
  have loc : Located L (L.site i).level (Route.top L i) K := ⟨i,X,rfl,fx,rfl⟩
  have cl : PrefixClosed F K := fun a ha b h => loc.closed a ha b
    (h.mono (edgeGraph_mono (fp.trans inter_subset_right)))
  have r := closed_tree cl (part_contains (top_band L i) fx (tip_mem fx)) route
  rw [part_eq w (i:=i) rfl (final_cell fx).1 (tip_mem fx),
    part_eq w (i:=i) rfl (final_cell fy).1 (tip_mem fy)]
  refine span_eq_iff.mpr (prune (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)
    (inter_subset_left.trans (fp.trans inter_subset_left)) r ?_)
  intro e he no
  obtain ⟨hf,inside⟩ := mem_inter.mp he
  obtain ⟨tree,low⟩ := mem_inter.mp (fp hf)
  rcases lt_or_ge (c e) (splitAt L i 0.025) with cheap|high
  · exact cheap_sub w low cheap
  exfalso
  have zero : L.stage e = 0 := (mem_filter.mp low).2.resolve_right (by
    have age := d.band_eq.mpr ⟨w.1.le.trans high,(mem_filter.mp (mem_filter.mp low).1).2⟩
    rw [age,←d.succ]
    exact lt_irrefl _)
  have eligible : e ∈ candidates W i := mem_biUnion.mpr ⟨X,hx',mem_filter.mpr
    ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨Multiset.mem_toFinset.mpr (base_edge W tree zero),low⟩,
      inside⟩,high⟩⟩
  exact (mem_sdiff.mp hf).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
    ⟨eligible,U,hu,X,hX,Y,hY,tip X,tip_mem fx,tip Y,tip_mem fy,route.mono (edgeGraph_mono fp),no⟩⟩)

end CutTree
end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.CutTree.early
