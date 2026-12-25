import Reservations.CloudCycleShade
import Reservations.CloudCycleTwoColors
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A weighted half of the rows, with independent cables and monochromatic prior paths. -/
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

def PathCuts (L : d.Schedules hx) (T : Labels (n+1)) (A : Finset (Fin L.m)) : Prop :=
  ∀ i ∈ A, ∃ f : Piece (n+1) → Prop,
    (∀ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
      f (part L (Early.base L i) X.A) ∧ ¬f (part L (Early.base L i) Y.A)) ∧
    ∀ j ∈ A, j < i → L.site i = L.site j →
      ∀ u ∈ traced L T j, ∀ v ∈ traced L T j,
        (f (spanAt (L.lowPrefix (Early.base L i)) u) ↔ f (spanAt (L.lowPrefix (Early.base L i)) v))

theorem PathCuts.sub (C : PathCuts L T S) (h : A ⊆ S) : PathCuts L T A := by
  intro i hi
  obtain ⟨f,a,g⟩ := C i (h hi)
  exact ⟨f,a,fun j hj => g j (h hj)⟩

theorem PathCuts.biUnion (B : d.Region → Finset (Fin L.m))
    (cuts : ∀ R, PathCuts L T (B R)) (reg : ∀ R, ∀ i ∈ B R, L.site i = R) :
    PathCuts L T (univ.biUnion B) := by
  intro i hi
  obtain ⟨R,_,hr⟩ := mem_biUnion.mp hi
  obtain ⟨f,a,g⟩ := cuts R i hr
  refine ⟨f,a,?_⟩
  intro j hj lt same
  obtain ⟨Q,_,hq⟩ := mem_biUnion.mp hj
  have eq := (reg _ _ hr).symm.trans (same.trans (reg _ _ hq))
  exact g j (eq.symm ▸ hq) lt same

theorem PathCuts.contact (C : PathCuts L T A) : ContactCuts L A := by
  intro i hi
  obtain ⟨f,a,g⟩ := C i hi
  refine ⟨f,a,?_⟩
  intro j hj lt site U hU V hV
  have hu := CutTree.tip_mem (stays hU)
  have hv := CutTree.tip_mem (stays hV)
  have step := g j hj lt site _ (traced_contact hU hu) _ (traced_contact hV hv)
  rw [Early.base,site] at step
  rw [part_eq (Early.base_band L j) (i:=j) rfl (final_cell (stays hU)).1 hu,
    part_eq (Early.base_band L j) (i:=j) rfl (final_cell (stays hV)).1 hv]
  exact step

theorem PathCuts.city (C : PathCuts L T A) (hi : i ∈ A) :
    ∃ f : Fin (n+1) → Prop,
      (∀ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
        ∀ u ∈ X.A, ∀ v ∈ Y.A, f u ∧ ¬f v) ∧
      (∀ a b, (edgeGraph (L.lowPrefix (Early.base L i))).Reachable a b → (f a ↔ f b)) ∧
      ∀ j ∈ A, j < i → (L.site j).level = (L.site i).level →
        ∀ u ∈ traced L T j, ∀ v ∈ traced L T j, (f u ↔ f v) := by
  obtain ⟨p,sep,prior⟩ := C _ hi
  let f := fun a => a ∈ (L.site i).P ∧ p (spanAt (L.lowPrefix (Early.base L i)) a)
  have w := Early.base_band L i
  have eq {U} (hu : U ∈ (L.localPlan (L.site i)).final) (a) (ha : a ∈ U) :
      f a ↔ p (part L (Early.base L i) U) := by
    rw [part_eq w (i:=i) rfl (final_cell hu).1 ha]
    exact and_iff_right ((final_cell hu).2 ha)
  have stable {a b} (r : (edgeGraph (L.lowPrefix (Early.base L i))).Reachable a b)
      (ha : a ∈ (L.site i).P) : b ∈ (L.site i).P := by
    refine (L.site i).upper.absorb ha (r.mono (edgeGraph_mono ?_))
    intro e h
    obtain ⟨he,lt⟩ := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨he,lt.trans_le w.2⟩
  refine ⟨f,?_,?_,?_⟩
  · intro X Y u hu v hv
    rw [eq (mem_filter.mp X.final).2 _ hu,eq (mem_filter.mp Y.final).2 _ hv]
    exact sep X Y
  · intro a b r
    dsimp only [f]
    rw [span_eq_iff.mpr r]
    exact and_congr_left' ⟨stable r,stable r.symm⟩
  intro j hj lt same u hu v hv
  by_cases site : L.site i = L.site j
  · have mu := traced_region hu
    have mv := traced_region hv
    rw [←site] at mu mv
    exact and_congr (iff_of_true mu mv) (prior j hj lt site _ hu _ hv)
  have dis := Bands.Region.disjoint same (Ne.symm site)
  exact iff_of_false (fun h => disjoint_left.mp dis (traced_region hu) h.1)
    (fun h => disjoint_left.mp dis (traced_region hv) h.1)

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.PathCuts.city
