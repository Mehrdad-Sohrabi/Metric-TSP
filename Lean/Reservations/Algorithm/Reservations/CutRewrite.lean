import Reservations.SecondLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The exterior mass away from one child: `x(D∖v, V∖D) = 2 + e(D) − b_v`

`outMass x D D` is the cut `x(δD)` (`outMass_self`), and the exterior masses of disjoint parts of
`D` add up (`outMass_union`), so `x(D∖v, V∖D) = x(δD) − b_v = 2 + e(D) − b_v` with
`b_v = x(v, V∖D)` (`outMass_sdiff_eq`). At a root-free cell the cut of the split point at the lifted
cell is the original cut (`cutSum_splitPoint_lift`), so `e(D)` may be taken as the pipeline's
`cutSum (splitPoint x root) (lift D) − 2` (`outMass_sdiff_split`). Hence the crude bound of the mass
lost at a cell reads `≤ 2 + e(D) − b_v` (`massLossAt_le_cut`), and `≤ 1.5 + e(D)` when `b_v ≥ 1/2`
(`massLossAt_le_large`, the paper's bound with a fixed large child).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

/-- The exterior mass of a whole set is its cut `x(δD)`. -/
theorem outMass_self (D : Finset (Fin n)) : outMass x D D = cutSum x D := by
  unfold outMass cutSum cutEdges
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : ∃ u ∈ D, ∃ w, w ∉ D ∧ s(u,w) = e
  · obtain ⟨u,hu,w,hw,he⟩ := h
    have h' : ∃ u ∈ D, ∃ v ∈ Dᶜ, e = s(u,v) := ⟨u,hu,w,mem_compl.mpr hw,he.symm⟩
    rw [ite_eq_left ⟨u,hu,w,hw,he⟩,ite_eq_left h']
    unfold Grid.mass
    have hne : u ≠ w := fun h => hw (h ▸ hu)
    have hedge : e ∈ edgeFinset n := by
      rw [← he]
      simp [edgeFinset,hne]
    rw [ite_eq_left hedge]
  · have h' : ¬ ∃ u ∈ D, ∃ v ∈ Dᶜ, e = s(u,v) := by
      rintro ⟨u,hu,v,hv,he⟩
      exact h ⟨u,hu,v,mem_compl.mp hv,he.symm⟩
    rw [ite_eq_right h,ite_eq_right h']

/-- `x(D∖v, V∖D) = x(δD) − x(v, V∖D)`. -/
theorem outMass_sdiff (D v : Finset (Fin n)) (hv : v ⊆ D) :
    outMass x D (D \ v) = cutSum x D - outMass x D v := by
  have h := outMass_union (x := x) D (disjoint_sdiff : Disjoint v (D \ v)) hv
  rw [union_sdiff_of_subset hv,outMass_self] at h
  linarith

/-- **`x(D∖v, V∖D) = 2 + e(D) − b_v`** with `e(D) = x(δD) − 2` and `b_v = x(v, V∖D)`. -/
theorem outMass_sdiff_eq (D v : Finset (Fin n)) (hv : v ⊆ D) :
    outMass x D (D \ v) = 2 + (cutSum x D - 2) - outMass x D v := by
  rw [outMass_sdiff D v hv]
  ring

/-- At a root-free set the cut of the split point at the lifted set is the original cut. -/
theorem cutSum_splitPoint_lift (p : Fin n) (D : Finset (Fin n)) (hp : p ∉ D) :
    cutSum (splitPoint x p) (Family.lift D) = cutSum x D := by
  have hA : ∀ b : Fin n, b ∈ D ↔ b.castSucc ∈ Family.lift D := by
    intro b
    unfold Family.lift
    simp
  have hlast : Fin.last n ∉ Family.lift D := by
    unfold Family.lift
    simp only [mem_map,Fin.coe_castSuccEmb,not_exists,not_and]
    intro b _ hb
    exact Fin.castSucc_ne_last b hb
  rw [cutSum_eq_sum_outMass,cutSum_eq_sum_outMass,Fin.sum_univ_castSucc,ite_eq_right hlast,
    add_zero]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ D
  · have hap : a ≠ p := fun h => hp (h ▸ ha)
    rw [ite_eq_left ((hA a).mp ha),ite_eq_left ha,
      TSPGap.outMass_splitPoint_castSucc hA ha hap,ite_eq_right hp,ite_eq_right hlast]
    ring
  · rw [ite_eq_right (fun h => ha ((hA a).mpr h)),ite_eq_right ha]

/-- **The same with the pipeline's excess** `e(D) = cutSum (splitPoint x root) (lift D) − 2`
at a root-free set. -/
theorem outMass_sdiff_split (root : Fin n) (D v : Finset (Fin n)) (hv : v ⊆ D) (hr : root ∉ D) :
    outMass x D (D \ v) =
      2 + (cutSum (splitPoint x root) (Family.lift D) - 2) - outMass x D v := by
  rw [cutSum_splitPoint_lift root D hr]
  exact outMass_sdiff_eq D v hv

section Cut
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- **The crude bound as `2 + e(D) − b_v`.** -/
theorem massLossAt_le_cut (root : Fin n) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals) :
    massLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root D ≤
      2 + (cutSum x D.val - 2) - outMass x D.val v.val := by
  have hvD : v.val ⊆ D.val :=
    (ofBands d hn).le_iff.mp ((ofBands d hn).mem_children.mp hv).1.le
  rw [← outMass_sdiff_eq D.val v.val hvD]
  exact massLossAt_le_crude hn C L hc hK root D v hv hvr

/-- The same with the pipeline's excess at a root-free cell. -/
theorem massLossAt_le_splitCut (root : Fin n) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals) (hr : root ∉ D.val) :
    massLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root D ≤
      2 + (cutSum (splitPoint x root) (Family.lift D.val) - 2) - outMass x D.val v.val := by
  rw [cutSum_splitPoint_lift root D.val hr]
  exact massLossAt_le_cut hn C L hc hK root D v hv hvr

/-- **With a large remaining child** (`b_v ≥ 1/2`) the mass lost at `D` is at most `1.5 + e(D)`. -/
theorem massLossAt_le_large (root : Fin n) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals)
    (hlarge : 1/2 ≤ outMass x D.val v.val) :
    massLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root D ≤
      3/2 + (cutSum x D.val - 2) := by
  have h := massLossAt_le_cut hn C L hc hK (T := T) root D v hv hvr
  linarith

end Cut

end Reservations.Laminar
