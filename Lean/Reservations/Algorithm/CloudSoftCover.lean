import CloudExteriorBoard
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Ordered, noncrossing interactions between local decisions

Each state names a vertex and a local decision at that vertex. A
window picks exactly one allowed state at each vertex of an interval,
fixing its two endpoint states. -/
namespace Reservations.Paper.Polygon
open Finset
set_option maxHeartbeats 950000

abbrev State := ℕ × ℕ
abbrev Arc := State × State × ℚ
abbrev Key := State × State
abbrev Choice := List State
abbrev Table := List (Key × Choice)
abbrev Scores := List Arc
abbrev Engine := ℕ × Choice × Scores

structure Window (A : Choice) (a b : State) (X : Finset State) : Prop where
  left : a ∈ X
  right : b ∈ X
  has : ∀ u ∈ X, u ∈ A
  bounds : ∀ u ∈ X, a.1 ≤ u.1 ∧ u.1 ≤ b.1
  one : ∀ u ∈ X, ∀ v ∈ X, u.1 = v.1 → u = v
  full : ∀ i, a.1 ≤ i → i ≤ b.1 → ∃ u ∈ X, u.1 = i

variable {A : Choice} {a b c : State} {X Y : Finset State}
namespace Window

theorem two (ha : a ∈ A) (hb : b ∈ A) (adj : b.1 = a.1 + 1) :
    Window A a b {a,b} := by
  refine ⟨by simp,by simp,?_,?_,?_,?_⟩
  · simp [ha,hb]
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> omega
  · intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | exact fun _ => rfl | omega
  intro i h k
  rcases show i = a.1 ∨ i = b.1 by omega with e|e
  · exact ⟨a,by simp,e.symm⟩
  exact ⟨b,by simp,e.symm⟩

theorem unique_two (h : Window A a b X) (adj : b.1 = a.1 + 1) : X = {a,b} := by
  apply Subset.antisymm _ (insert_subset h.left (singleton_subset_iff.mpr h.right))
  intro u hu
  have hb := h.bounds u hu
  rcases show u.1 = a.1 ∨ u.1 = b.1 by omega with eq|eq
  · exact mem_insert.mpr (.inl (h.one _ hu _ h.left eq))
  exact mem_insert.mpr (.inr (mem_singleton.mpr (h.one _ hu _ h.right eq)))

theorem join (L : Window A a c X) (R : Window A c b Y) :
    Window A a b (X ∪ Y) := by
  have glue (u) (hu : u ∈ X) (v) (hv : v ∈ Y) (eq : u.1 = v.1) : u = v := by
    have hl := L.bounds u hu
    have hr := R.bounds v hv
    exact (L.one _ hu _ L.right (by omega)).trans (R.one _ R.left _ hv (by omega))
  refine ⟨mem_union_left _ L.left,mem_union_right _ R.right,?_,?_,?_,?_⟩
  · intro u hu
    exact (mem_union.mp hu).elim (L.has _) (R.has _)
  · intro u hu
    rcases mem_union.mp hu with l|r
    · have := L.bounds u l; have := R.bounds c R.left; omega
    have := R.bounds u r; have := L.bounds c L.right; omega
  · intro u hu v hv eq
    rcases mem_union.mp hu with l|r <;> rcases mem_union.mp hv with p|q
    · exact L.one _ l _ p eq
    · exact glue _ l _ q eq
    · exact (glue _ p _ r eq.symm).symm
    exact R.one _ r _ q eq
  intro i lo hi
  rcases le_total i c.1 with l|r
  · obtain ⟨u,hu,e⟩ := L.full i lo l
    exact ⟨u,mem_union_left _ hu,e⟩
  obtain ⟨u,hu,e⟩ := R.full i r hi
  exact ⟨u,mem_union_right _ hu,e⟩

theorem cut (h : Window A a b X) (k : ℕ) (lo : a.1 ≤ k) (hi : k ≤ b.1) :
    ∃ c ∈ A, c.1 = k ∧ ∃ Y Z, Window A a c Y ∧ Window A c b Z ∧ Y ∪ Z = X := by
  obtain ⟨c,hc,e⟩ := h.full k lo hi
  subst k
  let L := X.filter fun i => i.1 ≤ c.1
  let R := X.filter fun i => c.1 ≤ i.1
  refine ⟨c,h.has _ hc,rfl,L,R,?_,?_,?_⟩
  · refine ⟨mem_filter.mpr ⟨h.left,lo⟩,mem_filter.mpr ⟨hc,le_rfl⟩,
      fun i hi => h.has _ (mem_filter.mp hi).1,
      fun i hi => ⟨(h.bounds _ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩,
      fun _ hi _ hj => h.one _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1,?_⟩
    intro i h₁ h₂
    obtain ⟨u,hu,e⟩ := h.full i h₁ (h₂.trans hi)
    exact ⟨u,mem_filter.mpr ⟨hu,e.trans_le h₂⟩,e⟩
  · refine ⟨mem_filter.mpr ⟨hc,le_rfl⟩,mem_filter.mpr ⟨h.right,hi⟩,
      fun i hi => h.has _ (mem_filter.mp hi).1,
      fun i hi => ⟨(mem_filter.mp hi).2,(h.bounds _ (mem_filter.mp hi).1).2⟩,
      fun _ hi _ hj => h.one _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1,?_⟩
    intro i h₁ h₂
    obtain ⟨u,hu,e⟩ := h.full i (lo.trans h₁) h₂
    exact ⟨u,mem_filter.mpr ⟨hu,h₁.trans_eq e.symm⟩,e⟩
  ext u
  simp only [L,R,mem_union,mem_filter,← and_or_left,le_total,and_true]

theorem asLeft (L : Window A a c X) (R : Window A c b Y) {u : State} (le : u.1 ≤ c.1) :
    u ∈ X ∪ Y ↔ u ∈ X := by
  refine ⟨fun hu => (mem_union.mp hu).elim id fun hr => ?_,mem_union_left _⟩
  rw [R.one _ hr _ R.left (le_antisymm le (R.bounds _ hr).1)]
  exact L.right

theorem asRight (L : Window A a c X) (R : Window A c b Y) {u : State} (le : c.1 ≤ u.1) :
    u ∈ X ∪ Y ↔ u ∈ Y := by
  refine ⟨fun hu => (mem_union.mp hu).elim (fun hl => ?_) id,mem_union_right _⟩
  rw [L.one _ hl _ L.right (le_antisymm (L.bounds _ hl).2 le)]
  exact R.left

end Window
end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.Window.join
#print axioms Reservations.Paper.Polygon.Window.cut
