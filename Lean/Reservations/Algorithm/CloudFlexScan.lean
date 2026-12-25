import CloudSideSearch

/-!
# Enumerating the flexible mass and location tables

A signal carries the original two sides of one oriented paid link
and the rational shares landing at the wall. A split gives two child
indices together with the two city sets separated by their edge. The
signal table and the split data are fixed before the retention sweep.
No deduplication of signals is allowed, since distinct directions may
carry the same mass and have the same opposite cell.
-/
namespace Reservations.Paper.Flex
open SmallCut Finset
set_option maxHeartbeats 650000

abbrev Cell := List ℕ
abbrev Cells := List Cell
abbrev Shares := List (Cell × ℚ)
abbrev Signal := (Cell × Cell) × Shares
abbrev Split := (ℕ × ℕ) × Cell × Cell
abbrev Data := List Signal × List Split × Split

def contained (n : ℕ) (A B : Cell) :=
  (((List.range n).filter fun i => A.contains i).filter fun i => !(B.contains i)).isEmpty

def mass (n : ℕ) (F : Shares) (B : Cell) : ℚ :=
  (F.map fun j => if contained n j.1 B then j.2 else 0).sum

def blocks (n : ℕ) (D U E : Cell) :=
  contained n D E && (!(contained n E D) && contained n E U)

def live (n : ℕ) (K : Cells) (D : Cell) (t : Split) (q : Signal) :=
  (K.filter (blocks n D q.1.1)).isEmpty &&
    (decide (0 < mass n q.2 t.2.1) && decide (0 < mass n q.2 t.2.2))

def chosen (n : ℕ) (K : Cells) (D : Cell) (X : List Signal) (t : Split) :=
  X.filter (live n K D t)

def values (n : ℕ) (K : Cells) (D : Cell) (X : List Signal) (t : Split) : Shares :=
  (chosen n K D X t).map fun q => (q.1.2,mass n q.2 D)

def places (n : ℕ) (K : Cells) (D : Cell) (X : List Signal) (t : Split) :=
  (chosen n K D X t).map Prod.fst

def tables (n : ℕ) (K : Cells) (D : Cell) (X : Data) :=
  (X.2.1.map (fun t => (t.1,values n K D X.1 t)),
    X.2.1.map (fun t => (t.1,places n K D X.1 t)),
    values n K D X.1 X.2.2)

theorem contained_iff (n : ℕ) (A B : Cell) :
    contained n A B = true ↔ members n A ⊆ members n B := by
  simp only [contained,List.isEmpty_iff,List.filter_eq_nil_iff,List.mem_filter,
    List.mem_range,List.contains_iff_mem,Bool.not_eq_true',← Bool.not_eq_true,not_not]
  constructor
  · intro h i hi
    exact mem_members.mpr (h i.val ⟨i.isLt,mem_members.mp hi⟩)
  · rintro h i ⟨hi,hA⟩
    exact mem_members.mp (h (x:=⟨i,hi⟩) (mem_members.mpr hA))

noncomputable def amountAt (n : ℕ) (F : Shares) (B : Finset (Fin n)) :=
  (F.map (fun j => if members n j.1 ⊆ B then (j.2 : ℝ) else 0)).sum

theorem mass_eq (n : ℕ) (F : Shares) (B : Cell) :
    (mass n F B : ℝ) = amountAt n F (members n B) := by
  simp only [mass,amountAt,Rat.cast_list_sum,List.map_map,Function.comp_def,contained_iff]
  exact congrArg List.sum (List.map_congr_left fun j _ => by split <;> simp)

theorem blocks_iff (n : ℕ) (D U E : Cell) :
    blocks n D U E = true ↔
      members n D ⊂ members n E ∧ members n E ⊆ members n U := by
  simp only [blocks,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,contained_iff]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem live_iff (n : ℕ) (K : Cells) (D : Cell) (t : Split) (q : Signal) :
    live n K D t q = true ↔
      (∀ E ∈ K, ¬ (members n D ⊂ members n E ∧ members n E ⊆ members n q.1.1)) ∧
      0 < amountAt n q.2 (members n t.2.1) ∧ 0 < amountAt n q.2 (members n t.2.2) := by
  simp only [live,Bool.and_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff,
    blocks_iff,decide_eq_true_eq]
  rw [← Rat.cast_lt (K:=ℝ) (p:=0) (q:=mass n q.2 t.2.1),
    ← Rat.cast_lt (K:=ℝ) (p:=0) (q:=mass n q.2 t.2.2)]
  simp only [Rat.cast_zero,mass_eq]

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.live_iff
