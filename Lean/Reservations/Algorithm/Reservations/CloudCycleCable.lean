import Reservations.CloudCycleCuts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The selected anchor pairs have full relative rank on every subset. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

variable {ext : Fin L.m → Label (n+1)}

private theorem stable_region {τ : ℝ} (w : Band d (L.site i).level τ)
    (r : (edgeGraph (L.lowPrefix τ)).Reachable u v) (ha : u ∈ (L.site i).P) :
    v ∈ (L.site i).P := by
  refine (L.site i).upper.absorb ha (r.mono (edgeGraph_mono ?_))
  intro f hf
  obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp hf).1
  exact mem_filter.mpr ⟨a,b.trans_le w.2⟩

theorem ContactCuts.city (C : ContactCuts L A) (hi : i ∈ A) :
    ∃ f : Fin (n+1) → Prop,
      (∀ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
        ∀ u ∈ X.A, ∀ v ∈ Y.A, f u ∧ ¬f v) ∧
      (∀ a b, (edgeGraph (L.lowPrefix (Early.base L i))).Reachable a b → (f a ↔ f b)) ∧
      ∀ j ∈ A, j < i → (L.site j).level = (L.site i).level →
        ∀ U ∈ contacts L j, ∀ V ∈ contacts L j, ∀ a ∈ U, ∀ b ∈ V, (f a ↔ f b) := by
  obtain ⟨p,sep,prior⟩ := C _ hi
  let f := fun a => a ∈ (L.site i).P ∧ p (spanAt (L.lowPrefix (Early.base L i)) a)
  have w := Early.base_band L i
  have eq {U} (hu : U ∈ (L.localPlan (L.site i)).final) (a) (ha : a ∈ U) :
      f a ↔ p (part L (Early.base L i) U) := by
    rw [part_eq w (i:=i) rfl (final_cell hu).1 ha]
    exact and_iff_right ((final_cell hu).2 ha)
  refine ⟨f,?_,?_,?_⟩
  · intro X Y u hu v hv
    rw [eq (mem_filter.mp X.final).2 _ hu,eq (mem_filter.mp Y.final).2 _ hv]
    exact sep X Y
  · intro a b r
    dsimp only [f]
    rw [span_eq_iff.mpr r]
    exact and_congr_left' ⟨stable_region w r,stable_region w r.symm⟩
  intro j hj lt same U hU V hV a ha b hb
  have finU := stays hU
  have finV := stays hV
  by_cases site : L.site i = L.site j
  · have step := prior j hj lt site U hU V hV
    rw [Early.base,←site] at step
    rw [←site] at finU finV
    rw [eq finU a ha,eq finV b hb]
    exact step
  have dis := Bands.Region.disjoint same (Ne.symm site)
  exact iff_of_false (fun h => disjoint_left.mp dis ((final_cell finU).2 ha) h.1)
    (fun h => disjoint_left.mp dis ((final_cell finV).2 hb) h.1)

theorem rank_of_cuts (hT : Bands.Greedy L.priorityKey T) (cuts : ContactCuts L A)
    (endpoints : ∀ i ∈ A, EndsAt L i (ext i)) (j : ℤ) :
    Paths.Graphic.rank (T ∩ L.lowPrefix (Bands.Schedules.ceiling d j 0.025)) (L.cables A ext j) =
      ((A.filter fun i => (L.site i).level = j).card : ℝ) := by
  refine cable_rank ?_ (fun _ h => (L.lowPrefix_down
    ((window d j (by constructor <;> norm_num : (0.025:ℝ) ∈ Set.Ioc 0 0.07204)).pos)).1
      (mem_inter.mp h).2)
    (isAcyclic_of_subset inter_subset_left (isAcyclic_edgeGraph_of_isSpanningTree hT.tree))
  intro i hi
  obtain ⟨hiA,hiLev⟩ := mem_filter.mp hi
  subst j
  obtain ⟨f,sep,stable,prior⟩ := cuts.city hiA
  obtain ⟨X,Y,u,hu,v,hv,r⟩ := endpoints i hiA
  obtain ⟨x,y⟩ := sep X Y u hu v hv
  refine ⟨f,u,v,r,x,y,fun a b h => stable a b (h.mono (edgeGraph_mono inter_subset_right)),?_⟩
  intro k hk lt a b eq
  obtain ⟨hk,level⟩ := mem_filter.mp hk
  obtain ⟨C,D,s,hs,t,ht,e⟩ := endpoints k hk
  have h := prior k hk lt level _ (mem_union_left _ C.final) _ (mem_union_right _ D.final) s hs t ht
  rw [e] at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  exact h.symm

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.rank_of_cuts
