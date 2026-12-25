import CloudExteriorLayers
import Reservations.Compete

/-! Identification of the sparse recursion with the exact potential,
including heights contributed only by inactive children. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000
variable {n : ℕ} {X : Type} [DecidableEq X]

def PotentialExact (v : Potential n) (P : Shore n) :=
  ∀ t ∈ v.heights P, (∑ r ∈ v.heights P, if r ≤ t then v.width P r else 0) = t

theorem exact_hierarchy (x : Vec n) (lam : ℝ) (F : Shore n → Finset (Label n))
    (C : Shore n → Finset (Shore n)) (A B : Shore n → Shore n → ℝ) (P : Shore n) :
    PotentialExact (hierarchyPotential x lam F C A B) P :=
  (widths_exist _ (Potential.levels_positive C A B P)).choose_spec.2

def layerGrid (v : Potential n) (P : Shore n) (precise : PotentialExact v P)
    (R : Finset (Shore n)) (name : X → Shore n) (active : X → Prop) : Layers.Grid X where
  heights := v.heights P
  width := v.width P
  positive := v.positive P
  exact := precise
  active := active
  price u b := if b then v.A P (name u) else min (v.A P (name u)) (v.B P (name u))
  rate u b := if b then Trial.none R (v.rate P (name u)) else Trial.once R (v.rate P (name u))

variable {P : Shore n} {v : Potential n} {precise : PotentialExact v P}
    {R : Finset (Shore n)} {name : X → Shore n} {active : X → Prop} {K : List X}

theorem layerGrid_factor (u : X) (t : ℝ) :
    (layerGrid v P precise R name active).factor u t =
      if active u then v.factor R 0 P (name u) t else 1 := by
  have zero : ∀ D : Finset (Label n), Exchange.count 0 D = 0 := fun _ => by simp [Exchange.count]
  by_cases hu : active u
  · by_cases ha : t ≤ v.A P (name u) <;> by_cases hb : t ≤ v.B P (name u) <;>
      simp [Layers.Grid.factor,layerGrid,Fintype.sum_bool,hu,Potential.factor,Potential.threshold,
        zero,Trial.tail,le_min_iff,ha,hb] <;> ring
  simp [Layers.Grid.factor,layerGrid,hu]

theorem layerGrid_covers
    (levels : v.heights P = Potential.levels (fun _ => (K.map name).toFinset) v.A v.B P) :
    (layerGrid v P precise R name active).covers K := by
  intro u hu b
  have he : name u ∈ (K.map name).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hu)
  change 0 < (if b then v.A P (name u) else min (v.A P (name u)) (v.B P (name u))) →
    (if b then v.A P (name u) else min (v.A P (name u)) (v.B P (name u))) ∈ v.heights P
  intro pos
  rw [levels]
  refine mem_filter.mpr ⟨mem_union.mpr ?_,pos⟩
  split
  · exact .inl (mem_image_of_mem _ he)
  rw [min_def]
  split
  · exact .inl (mem_image_of_mem _ he)
  exact .inr (mem_image_of_mem _ he)

theorem layerGrid_eq (nd : K.Nodup) (inj : Set.InjOn name (K.toFinset : Set X))
    {C : Shore n → Finset (Shore n)}
    (members : C P = (K.toFinset.filter active).image name) :
    (layerGrid v P precise R name active).integral K none = v.regional C R 0 P := by
  unfold Layers.Grid.integral Potential.regional Potential.layer
  refine sum_congr rfl fun t _ => ?_
  rw [ite_eq_left (by simp [Layers.admits]),members,prod_image (inj.mono (filter_subset _ _))]
  rw [Layers.Grid.product,←List.prod_toFinset _ nd,prod_filter]
  simp only [layerGrid_factor]
  rfl

section Region
variable {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
  (L : RegionList c x D) (T : Sample n) (a b : RootLabel n)
  {P : Shore (n+1)} {name : X → Shore (n+1)} {K : List X}

def activeChild (u : X) := name u ∈ L.proposals T a b P

theorem active_count (hp : P ∈ D) (inj : Set.InjOn name (K.toFinset : Set X)) :
    (K.toFinset.filter (activeChild (P:=P) (name:=name) L T a b)).card ≤ 21 := by
  let S := K.toFinset.filter (activeChild (P:=P) (name:=name) L T a b)
  have child (u) (hu : u ∈ S) : name u ∈ L.children P :=
    (mem_filter.mp (show name u ∈ L.proposals T a b P from (mem_filter.mp hu).2)).1
  have hit (u) (hu : u ∈ S) : Exchange.count (sampled T a b) (cutEdges P) ≤ 21 ∧
      Exchange.count (sampled T a b) (outer P (name u)) = 1 :=
    (mem_filter.mp (show name u ∈ L.proposals T a b P from (mem_filter.mp hu).2)).2.2
  change S.card ≤ 21
  by_cases ne : S.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have h := sum_outer_count (sampled T a b) S name P
      (fun i hi => L.child_sub hp (child i hi))
      (fun i hi j hj ij => L.siblings P hp _ (child i hi) _ (child j hj)
        (fun e => ij (inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 e)))
    rw [sum_congr rfl (show ∀ i ∈ S, Exchange.count (sampled T a b)
      (outer P (name i)) = 1 from fun i hi => (hit i hi).2),sum_const_nat (fun _ _ => rfl)] at h
    simpa using h.trans (hit u hu).1
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem active_image (names : (K.map name).toFinset = L.children P) :
    L.proposals T a b P = (K.toFinset.filter (activeChild (P:=P) (name:=name) L T a b)).image name := by
  ext U
  rw [mem_image]
  constructor
  · intro h
    have hu := (mem_filter.mp h).1
    rw [←names,List.mem_toFinset] at hu
    obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hu
    exact ⟨u,mem_filter.mpr ⟨List.mem_toFinset.mpr hm,h⟩,rfl⟩
  rintro ⟨u,h,rfl⟩
  exact (mem_filter.mp h).2

end Region
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.active_count
#print axioms Reservations.Exterior.Code.layerGrid_eq
