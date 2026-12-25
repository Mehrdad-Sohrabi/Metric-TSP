import Reservations.CloudCycleWeighted
import Reservations.CloudJointFunded
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Global weighted selection across all regions. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Shore Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

theorem half_region (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (sub : S ⊆ rows L pay R) :
    ∃ A ⊆ S, S.card ≤ 2*A.card ∧ ContactCuts L A := by
  have reg (i) (hi : i ∈ S) : L.site i = R := (mem_filter.mp (sub hi)).2
  have far (i) (hi : i ∈ S) : farClass L i := (P.pending _ (rows_pos (sub hi))).2.2.1
  let a := fun i => if h : i ∈ S then
      (chooseAnchor (far i h) (full _) (show L.U i ∈ (L.step i).ends from mem_insert_self ..)).A
    else ∅
  let b := fun i => if h : i ∈ S then
      (chooseAnchor (far i h) (full _) (show L.V i ∈ (L.step i).ends from
        mem_insert_of_mem (mem_singleton_self _))).A
    else ∅
  let key := part L (Bands.Schedules.ceiling d R.level 0.025)
  have left (i) (hi : i ∈ S) (X : L.Anchor i (L.U i) (anchorMass L i)) : a i = X.A := by
    dsimp only [a]
    rw [dite_eq_left hi]
    exact (anchor_exists (far _ hi) (full _) (mem_insert_self ..)).unique
      ⟨(chooseAnchor _ _ _).final,(chooseAnchor _ _ _).heavy⟩ ⟨X.final,X.heavy⟩
  have right (i) (hi : i ∈ S) (Y : L.Anchor i (L.V i) (anchorMass L i)) : b i = Y.A := by
    dsimp only [b]
    rw [dite_eq_left hi]
    exact (anchor_exists (far _ hi) (full _) (mem_insert_of_mem (mem_singleton_self _))).unique
      ⟨(chooseAnchor _ _ _).final,(chooseAnchor _ _ _).heavy⟩ ⟨Y.final,Y.heavy⟩
  have cuts : MarkedCuts S (fun i => (contacts L i).image key)
      (fun i => key (a i)) (fun i => key (b i)) := by
    intro i hi
    obtain ⟨fragment,X,Y,_⟩ := mem_filter.mp (mem_filter.mp (sub hi)).1
    have h := anchor_shade full (far i hi) reg hi X Y (obstruction hc hT full P fragment X Y).2
    dsimp only
    rw [left i hi X,right i hi Y]
    refine ⟨mem_image_of_mem _ (mem_union_left _ X.final),
      mem_image_of_mem _ (mem_union_right _ Y.final),?_⟩
    unfold key
    rw [←reg i hi]
    exact h
  obtain ⟨A,ha,free,size⟩ := select_half cuts
  refine ⟨A,ha,?_,?_⟩
  · rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]
    have := size ne
    omega
  intro i hi
  obtain ⟨f,hx,hy,prior⟩ := free i hi
  refine ⟨f,?_,?_⟩
  · intro X Y
    rw [Early.base,reg i (ha hi),←left i (ha hi) X,←right i (ha hi) Y]
    exact ⟨hx,hy⟩
  intro j hj lt _ U hu V hv
  rw [Early.base,reg j (ha hj)]
  exact prior j hj lt _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)

theorem weighted_region (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (sub : S ⊆ rows L pay R) (w : Fin L.m → ℝ) :
    ∃ A ⊆ S, (∑ i ∈ S, w i) ≤ 2*∑ i ∈ A, w i ∧ PathCuts L T A := by
  have reg (i) (hi : i ∈ S) : L.site i = R := (mem_filter.mp (sub hi)).2
  have far (i) (hi : i ∈ S) : farClass L i := (P.pending _ (rows_pos (sub hi))).2.2.1
  let a := fun i => if h : i ∈ S then
      (chooseAnchor (far i h) (full _) (show L.U i ∈ (L.step i).ends from mem_insert_self ..)).A
    else ∅
  let b := fun i => if h : i ∈ S then
      (chooseAnchor (far i h) (full _) (show L.V i ∈ (L.step i).ends from
        mem_insert_of_mem (mem_singleton_self _))).A
    else ∅
  let key := part L (Bands.Schedules.ceiling d R.level 0.025)
  have left (i) (hi : i ∈ S) (X : L.Anchor i (L.U i) (anchorMass L i)) : a i = X.A := by
    dsimp only [a]
    rw [dite_eq_left hi]
    exact (anchor_exists (far _ hi) (full _) (mem_insert_self ..)).unique
      ⟨(chooseAnchor _ _ _).final,(chooseAnchor _ _ _).heavy⟩ ⟨X.final,X.heavy⟩
  have right (i) (hi : i ∈ S) (Y : L.Anchor i (L.V i) (anchorMass L i)) : b i = Y.A := by
    dsimp only [b]
    rw [dite_eq_left hi]
    exact (anchor_exists (far _ hi) (full _) (mem_insert_of_mem (mem_singleton_self _))).unique
      ⟨(chooseAnchor _ _ _).final,(chooseAnchor _ _ _).heavy⟩ ⟨Y.final,Y.heavy⟩
  let city := spanAt (L.lowPrefix (Bands.Schedules.ceiling d R.level 0.025))
  have cuts : MarkedCuts S (fun i => (traced L T i).image city)
      (fun i => key (a i)) (fun i => key (b i)) := by
    intro i hi
    obtain ⟨fragment,X,Y,_⟩ := mem_filter.mp (mem_filter.mp (sub hi)).1
    have h := spine_shade hT full (far i hi) reg hi X Y (obstruction hc hT full P fragment X Y).2
    dsimp only
    rw [left i hi X,right i hi Y]
    unfold key city
    rw [←reg i hi]
    have center {U} (hu : U ∈ contacts L i) :
        part L (Early.base L i) U ∈ (traced L T i).image (spanAt (L.lowPrefix (Early.base L i))) := by
      have a := CutTree.tip_mem (stays hu)
      rw [part_eq (Early.base_band L i) (i:=i) rfl (final_cell (stays hu)).1 a]
      exact mem_image_of_mem _ (traced_contact hu a)
    exact ⟨center (mem_union_left _ X.final),center (mem_union_right _ Y.final),h⟩
  obtain ⟨A,ha,free,size⟩ := weighted_half cuts w
  refine ⟨A,ha,size,?_⟩
  intro i hi
  obtain ⟨f,hx,hy,prior⟩ := free i hi
  refine ⟨f,?_,?_⟩
  · intro X Y
    rw [Early.base,reg i (ha hi),←left i (ha hi) X,←right i (ha hi) Y]
    exact ⟨hx,hy⟩
  intro j hj lt _ u hu v hv
  rw [Early.base,reg i (ha hi)]
  exact prior j hj lt _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)

theorem weighted_distant (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (sub : S ⊆ distant L pay univ) (w : Fin L.m → ℝ) :
    ∃ A ⊆ S, (∑ i ∈ S, w i) ≤ 2*∑ i ∈ A, w i ∧ PathCuts L T A := by
  let B := fun R => S.filter fun i => L.site i = R
  have incl (R) : B R ⊆ rows L pay R := filter_subset_filter _ sub
  choose A ha le cut using fun R => weighted_region hc hT full P (incl R) w
  have reg (R) (i) (hi : i ∈ A R) : L.site i = R := (mem_filter.mp (ha R hi)).2
  refine ⟨univ.biUnion A,?_,?_,PathCuts.biUnion A cut reg⟩
  · intro i hi
    obtain ⟨R,_,hr⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (ha R hr)).1
  have dis : Set.PairwiseDisjoint (↑(univ : Finset d.Region)) A := by
    intro R _ Q _ ne
    exact disjoint_left.mpr fun i p q => ne ((reg _ _ p).symm.trans (reg _ _ q))
  have eq : (∑ R, ∑ i ∈ B R, w i) = ∑ i ∈ S, w i :=
    sum_fiberwise_of_maps_to (g:=L.site) (fun _ _ => mem_univ _) _
  rw [←eq,sum_biUnion dis,mul_sum]
  exact sum_le_sum fun R _ => le R

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.weighted_distant
