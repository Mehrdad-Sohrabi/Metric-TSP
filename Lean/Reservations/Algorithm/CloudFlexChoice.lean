import CloudFlexScan

/-!
# Choosing a next child using rational landing weights

In the ordinary rule the largest share wins. In the priority rule,
a positive share at a remaining child outranks every positive share
at an omitted child, and zero shares come last. The first maximizing
child in the supplied order wins ties. A leaf is its own successor.
-/
namespace Reservations.Paper.Flex
open Finset SmallCut
set_option maxHeartbeats 750000

abbrev Priority := Bool × Cells
abbrev Menu := Cell × Cells
abbrev Atlas := List Menu

def omitted (n : ℕ) (Z : Cells) (U : Cell) :=
  !((Z.filter fun q => contained n U q && contained n q U).isEmpty)

def rankShare (priority removed : Bool) (u : ℚ) : ℚ :=
  if priority then
    if 0 < u then if removed then 1 else 1 + u else 0
  else u

def score (n : ℕ) (M : Priority) (F : Shares) (U : Cell) : ℚ :=
  rankShare M.1 (omitted n M.2 U) (mass n F U)

def winners (n : ℕ) (M : Priority) (F : Shares) (L : Cells) : Cells :=
  L.filter fun U => (L.filter fun V => decide (score n M F U < score n M F V)).isEmpty

def chooseChild (n : ℕ) (M : Priority) (F : Shares) (p : Menu) :=
  (winners n M F p.2).headD p.1

def transitions (n : ℕ) (M : Priority) (F : Shares) (J : Atlas) :=
  J.map fun p => (p.1,chooseChild n M F p)

theorem winner_iff (n : ℕ) (M : Priority) (F : Shares) (L : Cells) (U : Cell) :
    U ∈ winners n M F L ↔ U ∈ L ∧ ∀ V ∈ L, score n M F V ≤ score n M F U := by
  simp only [winners,List.mem_filter,List.isEmpty_iff,List.filter_eq_nil_iff,decide_eq_true_eq,
    not_lt]

theorem chooseChild_max (n : ℕ) (M : Priority) (F : Shares) (p : Menu)
    (hp : p.2 ≠ []) :
    chooseChild n M F p ∈ p.2 ∧ ∀ V ∈ p.2, score n M F V ≤ score n M F (chooseChild n M F p) := by
  have hne : p.2.toFinset.Nonempty := by
    obtain ⟨U,hU⟩ := List.exists_mem_of_ne_nil _ hp
    exact ⟨U,List.mem_toFinset.mpr hU⟩
  obtain ⟨U,hU,hmax⟩ := p.2.toFinset.exists_max_image (score n M F) hne
  have hu : U ∈ winners n M F p.2 := (winner_iff ..).mpr
    ⟨List.mem_toFinset.mp hU,fun V hv => hmax V (List.mem_toFinset.mpr hv)⟩
  apply (winner_iff ..).mp
  unfold chooseChild
  cases h : winners n M F p.2 with
  | nil => rw [h] at hu; exact (List.not_mem_nil hu).elim
  | cons a l => exact List.mem_cons_self ..

theorem chooseChild_leaf (n : ℕ) (M : Priority) (F : Shares) (p : Menu) (h : p.2 = []) :
    chooseChild n M F p = p.1 := by
  rw [chooseChild,h]
  rfl

theorem omitted_iff (n : ℕ) (Z : Cells) (U : Cell) :
    omitted n Z U = true ↔ ∃ q ∈ Z, members n q = members n U := by
  simp only [omitted,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,
    List.filter_eq_nil_iff,Bool.and_eq_true,contained_iff]
  push Not
  exact exists_congr fun q => and_congr_right fun _ =>
    ⟨fun h => Subset.antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

noncomputable section
open scoped Classical

def priorityWeight {n : ℕ} (priority : Bool) (Z : Finset (Finset (Fin n)))
    (m : Finset (Fin n) → ℝ) (U : Finset (Fin n)) : ℝ :=
  if priority then if 0 < m U then if U ∈ Z then 1 else 1 + m U else 0 else m U

theorem score_eq {n : ℕ} {M : Priority} {Z : Finset (Finset (Fin n))}
    (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B) (F : Shares) (U : Cell) :
    (score n M F U : ℝ) = priorityWeight M.1 Z (amountAt n F) (members n U) := by
  have h : (0:ℝ) < (mass n F U:ℝ) ↔ 0 < mass n F U := Rat.cast_pos
  simp only [score,rankShare,priorityWeight,hz,omitted_iff,← mass_eq,h]
  split_ifs <;> simp

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.chooseChild_max
#print axioms Reservations.Paper.Flex.score_eq
