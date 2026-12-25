import RecursiveTSP.GridPurchases

/-!
# The lower and upper sums from the individual grid regions

Cells not involved in a merger need not be charged. Their nonnegative
contributions are allowed for by upper bounds. No two merging regions
at the same index use the same child or internal label.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid

open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {T : Labels n}
variable {d : Grid c x} {i : ℤ}

def cells (d : Grid c x) (i : ℤ) : Finset (Shore n) :=
  (univ : Finset (edgeGraph (d.F i)).ConnectedComponent).image compVerts

theorem mem_cells {A : Shore n} : A ∈ d.cells i ↔ d.Cell i A := by
  simp [cells,Cell,eq_comm]

theorem cell_sum (d : Grid c x) (i : ℤ) (f : Shore n → ℝ) :
    (∑ A ∈ d.cells i, f A) =
      ∑ C : (edgeGraph (d.F i)).ConnectedComponent, f (compVerts C) := by
  apply sum_image
  intro C _ D _ h
  obtain ⟨v,hv⟩ := compVerts_nonempty C
  have hw : v ∈ compVerts D := h ▸ hv
  exact (mem_compVerts.mp hv).symm.trans (mem_compVerts.mp hw)

theorem active_proper (hT : IsKruskal (-c) T) (hi : i ∈ d.layers T)
    {A : Shore n} (hA : d.Cell i A) : A ≠ univ := by
  obtain ⟨u,v,h⟩ := d.layer_separates hT hi
  rintro rfl
  exact h (hA.reach (mem_univ _) (mem_univ _))

namespace Region
variable (R : Region d)

def lowerExcess : ℝ := ∑ A ∈ R.children, (cutSum x A - 2)

def highLabels : Labels n :=
  (insideEdges R.P \ d.F (R.level+1)) \ withinCells (d.F R.level)

def highMass : ℝ := ∑ f ∈ R.highLabels, x f
def upperCharge (r : Fin n) : ℝ := cellCharge x r R.P
def price : ℝ := d.s R.level

theorem high_inside {f : Sym2 (Fin n)} (h : f ∈ R.highLabels) : f ∈ insideEdges R.P :=
  (mem_sdiff.mp (mem_sdiff.mp h).1).1

theorem high_disjoint {R S : Region d} (h : R.level = S.level) (hne : R ≠ S) :
    Disjoint R.highLabels S.highLabels := by
  refine disjoint_left.mpr (fun e he he' => ?_)
  obtain ⟨u,hu⟩ := exists_mem_sym2 e
  exact disjoint_left.mp (disjoint h hne)
    ((mem_insideEdges.mp (R.high_inside he)).2 u hu)
    ((mem_insideEdges.mp (S.high_inside he')).2 u hu)

theorem high_subset :
    R.highLabels ⊆ (withinCells (d.F (R.level+1)) \ d.F (R.level+1)) \ withinCells (d.F R.level) := by
  intro f hf
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hf
  obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
  obtain ⟨C,hC⟩ := R.upper
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨C, mem_univ _, by rw [← hC]; exact h₃⟩, h₄⟩,h₂⟩

end Region

def onLayer (d : Grid c x) (i : ℤ) := (univ : Finset d.Region).filter (fun R => R.level = i)

theorem level_of_mem {R : Region d} (h : R ∈ d.onLayer i) : R.level = i :=
  (mem_filter.mp h).2

theorem lowerExcess_le (hx : x ∈ subtourLP n) (hT : IsKruskal (-c) T)
    (hi : i ∈ d.layers T) :
    (∑ R ∈ d.onLayer i, R.lowerExcess) ≤ d.excess i := by
  have hsep : (↑(d.onLayer i) : Set d.Region).PairwiseDisjoint Region.children :=
    fun _ _ _ _ h => disjoint_left.mpr (fun _ hu hv => h (Region.unique_child hu hv))
  have hsub : (d.onLayer i).biUnion Region.children ⊆ d.cells i := by
    intro A ha
    obtain ⟨R,hR,hA⟩ := mem_biUnion.mp ha
    rw [← level_of_mem hR]
    exact mem_cells.mpr (R.mem_children.mp hA).1
  unfold Region.lowerExcess excess
  rw [← sum_biUnion hsep, ← d.cell_sum i (fun A => cutSum x A - 2)]
  refine sum_le_sum_of_subset_of_nonneg hsub (fun A hA _ => ?_)
  have h := mem_cells.mp hA
  exact sub_nonneg.mpr (hx.2.2 _ h.nonempty (active_proper hT hi h))

theorem highMass_le (hx : x ∈ subtourLP n) (i : ℤ) :
    (∑ R ∈ d.onLayer i, R.highMass) ≤ d.overMass i := by
  have hsep : (↑(d.onLayer i) : Set d.Region).PairwiseDisjoint Region.highLabels :=
    fun _ hR _ hS h =>
      Region.high_disjoint ((level_of_mem hR).trans (level_of_mem hS).symm) h
  unfold Region.highMass overMass
  rw [← sum_biUnion hsep]
  apply sum_le_sum_of_subset_of_nonneg _ (fun f _ _ => hx.1 f)
  intro f hf
  obtain ⟨R,hR,h⟩ := mem_biUnion.mp hf
  rw [← level_of_mem hR]
  exact R.high_subset h

theorem upperCharge_le (hx : x ∈ subtourLP n) (r : Fin n) (i : ℤ) :
    (∑ R ∈ d.onLayer i, R.upperCharge r) ≤ d.cut r (i+1) := by
  have hsub : (d.onLayer i).image Region.P ⊆ d.cells (i+1) := by
    intro A hA
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hA
    rw [← level_of_mem hR]
    exact mem_cells.mpr R.upper
  unfold Region.upperCharge cut
  rw [← sum_image (f := cellCharge x r) Region.P_injective.injOn,
    ← d.cell_sum (i+1) (cellCharge x r)]
  exact sum_le_sum_of_subset_of_nonneg hsub fun A hA _ =>
    cellCharge_nonneg hx r (mem_cells.mp hA).nonempty

theorem sum_regions_le (hT : IsKruskal (-c) T) (f : Region d → ℝ) (g : ℤ → ℝ)
    (h : ∀ i ∈ d.layers T, (∑ R ∈ d.onLayer i, f R) ≤ g i) :
    (∑ R : Region d, R.price * f R) ≤ ∑ i ∈ d.layers T, d.s i * g i := by
  have hlev : ∀ R ∈ (univ : Finset (Region d)), R.level ∈ d.layers T :=
    fun R _ => R.level_active hT
  rw [← sum_fiberwise_of_maps_to hlev (fun R => R.price * f R)]
  refine sum_le_sum (fun i hi => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i hi) (d.positive i).le)
  rw [mul_sum]
  exact sum_le_sum (fun R hR => by unfold Region.price; rw [level_of_mem hR])

theorem total_lowerExcess (hx : x ∈ subtourLP n) (hT : IsKruskal (-c) T) :
    (∑ R : Region d, R.price * R.lowerExcess) ≤ ∑ i ∈ d.layers T, d.s i * d.excess i :=
  sum_regions_le hT _ _ (fun _ hi => lowerExcess_le hx hT hi)

theorem total_highMass (hx : x ∈ subtourLP n) (hT : IsKruskal (-c) T) :
    (∑ R : Region d, R.price * R.highMass) ≤ ∑ i ∈ d.layers T, d.s i * d.overMass i :=
  sum_regions_le hT _ _ (fun i _ => highMass_le hx i)

theorem total_upperCharge (hx : x ∈ subtourLP n) (hT : IsKruskal (-c) T) (r : Fin n) :
    (∑ R : Region d, R.price * R.upperCharge r) ≤ ∑ i ∈ d.layers T, d.s i * d.cut r (i+1) :=
  sum_regions_le hT _ _ (fun i _ => upperCharge_le hx r i)

theorem total_root (hT : IsKruskal (-c) T) (r : Fin n) :
    (∑ R : Region d, R.price * (if r ∈ R.P then (1 : ℝ) else 0)) ≤ ∑ i ∈ d.layers T, d.s i := by
  have hint : ∀ i ∈ d.layers T, (∑ R ∈ d.onLayer i, if r ∈ R.P then (1 : ℝ) else 0) ≤ 1 := by
    intro i _
    rw [sum_boole]
    exact_mod_cast (card_le_one.mpr fun R hR S hS => by
      obtain ⟨hR',hr⟩ := mem_filter.mp hR
      obtain ⟨hS',hs⟩ := mem_filter.mp hS
      by_contra hne
      exact disjoint_left.mp (Region.disjoint
        ((level_of_mem hR').trans (level_of_mem hS').symm) hne) hr hs)
  simpa only [mul_one] using
    sum_regions_le hT (fun R : Region d => if r ∈ R.P then (1:ℝ) else 0) (fun _ => 1) hint

end RecursiveTSP.Price.Grid
