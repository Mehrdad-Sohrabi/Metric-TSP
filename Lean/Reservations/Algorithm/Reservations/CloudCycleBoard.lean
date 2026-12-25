import Reservations.CloudCycleWeighted
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The graph just before the current connector is tested. -/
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

variable {ext : Fin L.m → Label (n+1)} {level : ℤ}

def front (L : d.Schedules hx) (T : Labels (n+1)) (S : Finset (Fin L.m)) (level : ℤ)
    (i : Fin L.m) :=
  (T ∩ L.lowPrefix (Bands.Schedules.ceiling d level 0.025)) ∪
    ((S.filter fun k => k < i ∧ (L.site k).level = level).biUnion (spine L T))

def board (L : d.Schedules hx) (T : Labels (n+1)) (S A : Finset (Fin L.m))
    (ext : Fin L.m → Label (n+1)) (i : Fin L.m) :=
  front L T S (L.site i).level i ∪ L.cables (A.filter fun k => k < i) ext (L.site i).level

theorem front_lo :
    T ∩ L.lowPrefix (Bands.Schedules.ceiling d level 0.025) ⊆ front L T S level i :=
  subset_union_left

theorem front_hi :
    front L T S level i ⊆ T ∩ L.lowPrefix (d.s (level+1)) := by
  intro e he
  rcases mem_union.mp he with early|late
  · obtain ⟨h,k⟩ := mem_inter.mp early
    exact mem_inter.mpr ⟨h,Early.prefix_mono L
      (window d level (by constructor <;> norm_num : (0.025:ℝ) ∈ Set.Ioc 0 0.07204)).2 k⟩
  obtain ⟨j,hj,edge⟩ := mem_biUnion.mp late
  rw [←(mem_filter.mp hj).2.2]
  exact spine_sub edge

theorem front_mono : Monotone (front L T S level) := by
  intro i j le e he
  rcases mem_union.mp he with early|late
  · exact mem_union_left _ early
  obtain ⟨k,hk,edge⟩ := mem_biUnion.mp late
  obtain ⟨h,lt,eq⟩ := mem_filter.mp hk
  exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨h,lt.trans_le le,eq⟩,edge⟩)

theorem board_lower : T ∩ d.F (L.site i).level ⊆ board L T S A ext i := by
  intro e he
  obtain ⟨h,k⟩ := mem_inter.mp he
  exact mem_union_left _ (front_lo (mem_inter.mpr
    ⟨h,L.lower_prefix ((Early.base_band L i).active rfl) k⟩))

theorem board_upper : board L T S A ext i ⊆
    L.lowPrefix (Route.top L i) ∪ L.cables (A.filter fun k => k < i) ext (L.site i).level :=
  union_subset_union (front_hi.trans inter_subset_right) Subset.rfl

theorem board_cut (C : PathCuts L T S) (sub : A ⊆ S)
    (ends : ∀ j ∈ A, EndsAt L j (ext j)) (hi : i ∈ S) :
    ∃ f : Fin (n+1) → Prop,
      (∀ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
        ∀ u ∈ X.A, ∀ v ∈ Y.A, f u ∧ ¬f v) ∧
      (∀ a b, s(a,b) ∈ board L T S A ext i → (f a ↔ f b)) := by
  obtain ⟨f,sep,stable,prior⟩ := C.city hi
  refine ⟨f,sep,?_⟩
  intro a b edge
  rcases mem_union.mp edge with fr|cab
  · rcases mem_union.mp fr with early|late
    · by_cases e : a = b
      · rw [e]
      exact stable _ _ (edgeGraph_adj.mpr ⟨(mem_inter.mp early).2,e⟩).reachable
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp late
    obtain ⟨s,lt,level⟩ := mem_filter.mp hj
    exact prior j s lt level _ (traced_spine h (Sym2.mem_mk_left _ _))
      _ (traced_spine h (Sym2.mem_mk_right _ _))
  obtain ⟨j,hj,e⟩ := mem_image.mp cab
  obtain ⟨hj,level⟩ := mem_filter.mp hj
  obtain ⟨s,lt⟩ := mem_filter.mp hj
  obtain ⟨X,Y,u,hu,v,hv,eq⟩ := ends j s
  have p := prior j (sub s) lt level _ (traced_contact (mem_union_left _ X.final) hu)
    _ (traced_contact (mem_union_right _ Y.final) hv)
  rw [eq] at e
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  exact p.symm

theorem board_separated (C : PathCuts L T S) (sub : A ⊆ S)
    (ends : ∀ j ∈ A, EndsAt L j (ext j)) (hi : i ∈ S)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (hu : u ∈ X.A) (hv : v ∈ Y.A) :
    ¬(edgeGraph (board L T S A ext i)).Reachable u v := by
  obtain ⟨f,sep,stable⟩ := board_cut C sub ends hi
  obtain ⟨a,b⟩ := sep X Y _ hu _ hv
  exact fun r => b (Bands.propagate_reachable r f a fun s t h e =>
    (stable s t (edgeGraph_adj.mp e).1).mp h)

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.board_separated
