import Reservations.LaminarCells
import Reservations.PairOrder

/-!
# The laminar family of original cells and its retained subfamilies

The original cells are the components of the bands at every level. With all
cities and the singletons they form a laminar family, by `Bands.Cell.nested`.
A retained family keeps all cities, every singleton and any chosen further
cells, for instance the root-free cells of excess at most `η` together with
the special walls. Each gives a hierarchy by `Family.cells`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap
open scoped Classical

namespace Family
variable {n : ℕ} (L : Family n)

/-- A subfamily that keeps all cities and every singleton. -/
def restrict (keep : Finset (Fin n) → Prop) (htop : keep univ) (hsingle : ∀ v, keep {v}) :
    Family n where
  sets := L.sets.filter keep
  ne s hs := L.ne s (mem_filter.mp hs).1
  top := mem_filter.mpr ⟨L.top,htop⟩
  single v := mem_filter.mpr ⟨L.single v,hsingle v⟩
  laminar s hs t ht := L.laminar s (mem_filter.mp hs).1 t (mem_filter.mp ht).1

theorem mem_restrict {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} {s : Finset (Fin n)} :
    s ∈ (L.restrict keep htop hsingle).sets ↔ s ∈ L.sets ∧ keep s := mem_filter

end Family

variable {n : ℕ} {c x : Vec n}

/-- The original cells at all levels, with all cities and every singleton. -/
def ofBands (d : Bands c x) (hn : 0 < n) : Family n where
  sets := univ.filter fun P => (∃ i, d.Cell i P) ∨ P = univ ∨ ∃ v, P = {v}
  ne s hs := by
    rcases (mem_filter.mp hs).2 with ⟨i,h⟩|h|⟨v,h⟩
    · exact h.nonempty
    · exact h ▸ univ_nonempty_iff.mpr ⟨⟨0,hn⟩⟩
    · exact h ▸ singleton_nonempty v
  top := mem_filter.mpr ⟨mem_univ _,.inr (.inl rfl)⟩
  single v := mem_filter.mpr ⟨mem_univ _,.inr (.inr ⟨v,rfl⟩)⟩
  laminar s hs t ht := by
    have point : ∀ {v : Fin n} {u : Finset (Fin n)}, {v} ⊆ u ∨ u ⊆ {v} ∨ Disjoint {v} u := by
      intro v u
      by_cases h : v ∈ u
      · exact .inl (singleton_subset_iff.mpr h)
      · exact .inr (.inr (disjoint_singleton_left.mpr h))
    rcases (mem_filter.mp hs).2 with ⟨i,hi⟩|rfl|⟨v,rfl⟩
    · rcases (mem_filter.mp ht).2 with ⟨j,hj⟩|rfl|⟨w,rfl⟩
      · exact hi.nested hj
      · exact .inl (subset_univ _)
      · rcases point (v := w) (u := s) with h|h|h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h.symm)
    · exact .inr (.inl (subset_univ _))
    · exact point

theorem mem_ofBands (d : Bands c x) (hn : 0 < n) {P : Finset (Fin n)} :
    P ∈ (ofBands d hn).sets ↔ (∃ i, d.Cell i P) ∨ P = univ ∨ ∃ v, P = {v} := by
  simp [ofBands]

/-- The cells retained at a threshold: all cities, every singleton, the original cells
avoiding the root `r` whose cut excess in `y` is at most `η`, and the extra walls `W`. -/
def retained (d : Bands c x) (hn : 0 < n) (y : Sym2 (Fin n) → ℝ) (r : Fin n) (η : ℝ)
    (W : Finset (Finset (Fin n))) : Family n :=
  (ofBands d hn).restrict
    (fun P => P = univ ∨ (∃ v, P = {v}) ∨ (r ∉ P ∧ cutSum y P - 2 ≤ η) ∨ P ∈ W)
    (.inl rfl) (fun v => .inr (.inl ⟨v,rfl⟩))

theorem mem_retained (d : Bands c x) (hn : 0 < n) (y : Sym2 (Fin n) → ℝ) (r : Fin n)
    (η : ℝ) (W : Finset (Finset (Fin n))) {P : Finset (Fin n)} :
    P ∈ (retained d hn y r η W).sets ↔
      ((∃ i, d.Cell i P) ∨ P = univ ∨ ∃ v, P = {v}) ∧
        (P = univ ∨ (∃ v, P = {v}) ∨ (r ∉ P ∧ cutSum y P - 2 ≤ η) ∨ P ∈ W) := by
  rw [retained,Family.mem_restrict,mem_ofBands]

/-- Every member of the band family strictly containing a child of a region contains every
child of that region. This is the condition of `Family.child_inside`. -/
theorem above_child (d : Bands c x) (hn : 0 < n) (R : d.Region) {U V : Finset (Fin n)}
    (hU : U ∈ R.children) (hV : V ∈ R.children) {q : Finset (Fin n)}
    (hq : q ∈ (ofBands d hn).sets) (lt : U ⊂ q) : V ⊆ q := by
  have cU := (R.mem_children.mp hU).1
  have sV := (R.mem_children.mp hV).2
  obtain ⟨u,hu⟩ := cU.nonempty
  rcases (mem_ofBands d hn).mp hq with ⟨j,hj⟩|rfl|⟨v,rfl⟩
  · rcases le_or_gt j R.level with hle|hgt
    · exact absurd (hj.mono cU hle (lt.1 hu) hu) (not_subset_of_ssubset lt)
    · have hP : R.P ⊆ q := R.upper.mono hj (by omega) ((R.mem_children.mp hU).2 hu) (lt.1 hu)
      exact sV.trans hP
  · exact subset_univ _
  · exfalso
    have hv : u = v := mem_singleton.mp (lt.1 hu)
    subst hv
    have : U = {u} := Subset.antisymm lt.1 (singleton_subset_iff.mpr hu)
    exact (ne_of_ssubset lt) this

/-- The same for any subfamily of the band family. -/
theorem above_child_restrict (d : Bands c x) (hn : 0 < n) (R : d.Region)
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {U V : Finset (Fin n)} (hU : U ∈ R.children) (hV : V ∈ R.children)
    (q : ((ofBands d hn).restrict keep htop hsingle).Node) (lt : U ⊂ q.val) : V ⊆ q.val :=
  above_child d hn R hU hV ((Family.mem_restrict _).mp q.2).1 lt

/-- The designated head of an adjacency on the side of the child `U` of a region: the child of
the owner (the least retained member containing `U ∪ V`) containing a given city of `U`
lies inside `U`. -/
theorem head_child (d : Bands c x) (hn : 0 < n) (R : d.Region)
    {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    {U V : Finset (Fin n)} (hU : U ∈ R.children) (hV : V ∈ R.children) (hne : U ≠ V)
    {u : Fin n} (hu : u ∈ U) :
    ∃ e ∈ ((ofBands d hn).restrict keep htop hsingle).children
        (((ofBands d hn).restrict keep htop hsingle).least (U ∪ V) ⟨u,mem_union_left _ hu⟩),
      u ∈ e.val ∧ e.val ⊆ U := by
  set L := (ofBands d hn).restrict keep htop hsingle
  obtain ⟨w,hw⟩ := (R.mem_children.mp hV).1.nonempty
  have ne : u ≠ w := fun h => disjoint_left.mp (R.children_disjoint hU hV hne) hu (h ▸ hw)
  obtain ⟨e,he,hue⟩ := L.least_child ⟨u,mem_union_left _ hu⟩ (mem_union_left _ hu)
    (mem_union_right _ hw) ne
  refine ⟨e,he,hue,L.child_inside (B := V) (fun q => ?_) (fun q lt => above_child_restrict
    d hn R hU hV q lt) _ he ⟨u,mem_inter.mpr ⟨hue,hu⟩⟩⟩
  have hq := ((Family.mem_restrict _).mp q.2).1
  have hUm : U ∈ (ofBands d hn).sets :=
    (mem_ofBands d hn).mpr (.inl ⟨R.level,(R.mem_children.mp hU).1⟩)
  exact (ofBands d hn).laminar _ hq _ hUm

end Reservations.Laminar
