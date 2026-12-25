import Reservations.PrimaryLocalOrder

/-!
# The state-copy inequalities on paths of two to four owners (§13)

The entries below take the larger of the two manuscript columns at each
length and weight. Their comparison with 2112 is checked here. Realizing
these upper bounds on actual compatible incidences is a separate input.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {s : Finset J} (G : PathFacts Z)
    (c : Room J) (w : J → ℕ)

/-- k is the number of vertices, t the total number of selected copies. -/
def maximum (k t : ℕ) : ℕ := match k,t with
  | 2,2 => 3910 | 2,3 => 5490 | 2,4 => 7578
  | 3,3 => 6079 | 3,4 => 8070 | 3,5 => 10130 | 3,6 => 12202
  | 4,4 => 8177 | 4,5 => 10184 | 4,6 => 12672 | 4,7 => 14778 | 4,8 => 16852
  | _,_ => 0

theorem maximum_safe (k t : ℕ) : (maximum k t : ℝ) ≤ 2112 * t := by
  have b : maximum k t ≤ 2112 * t := by unfold maximum; split <;> omega
  exact_mod_cast b

def vertex (i : J) := 2112 * (w i : ℝ) - PathHall.room c w i
def edge (Z : D.Family) (w : J → ℕ) (i j : J) := 2 * line (demand Z) w i j

structure Words (Z : D.Family) (c : Room J) : Prop where
  nn : ∀ j C, 0 ≤ c j C
  two : ∀ (w : J → ℕ), (∀ j, w j ≤ 2) → ∀ {a b}, Adj Z a b → 0 < w a → 0 < w b →
    vertex c w a + vertex c w b + edge Z w a b ≤ maximum 2 (w a+w b)
  three : ∀ (w : J → ℕ), (∀ j, w j ≤ 2) → ∀ {a b d}, Adj Z a b → Adj Z b d → a ≠ d →
    0 < w a → 0 < w b → 0 < w d →
    vertex c w a + vertex c w b + vertex c w d + edge Z w a b + edge Z w b d ≤
      maximum 3 (w a+w b+w d)
  four : ∀ (w : J → ℕ), (∀ j, w j ≤ 2) → ∀ {a b d e}, Adj Z a b → Adj Z b d → Adj Z d e →
    a ≠ d → b ≠ e → 0 < w a → 0 < w b → 0 < w d → 0 < w e →
    vertex c w a + vertex c w b + vertex c w d + vertex c w e + edge Z w a b +
      edge Z w b d + edge Z w d e ≤ maximum 4 (w a+w b+w d+w e)

theorem off {a b : J} (h : ¬ Adj Z a b) : line (demand Z) w a b = 0 := by
  have z (e) : demand Z a b e = 0 := le_antisymm (not_lt.mp (fun h' => h ⟨e,h'⟩))
    (demand_nn _ _ _ _)
  simp [line,z]

theorem reflect_line (Z : D.Family) (a b : J) :
    line (demand Z) w b a = line (demand Z) w a b := by
  rw [line,line,mul_comm (w b : ℝ)]
  simp_rw [demand_symm Z b a]

include G
theorem diag (a : J) : line (demand Z) w a a = 0 := off w (G.loopless a)
theorem adj_ne {a b : J} (ab : Adj Z a b) : a ≠ b := by
  rintro rfl
  exact G.loopless a ab

theorem words_fit {c : Room J} (H : Words Z c) : PathHall.Fits (demand Z) c := by
  apply of_connected _ _ (demand_nn Z) (demand_symm Z)
  intro w hw s connected pos
  cases order_support G connected with
  | one a eq =>
    subst s
    simp only [PathHall.paid,sum_singleton,diag G w,PathHall.room,PathHall.available]
    split_ifs
    · exact le_rfl
    · exact le_min (H.nn _ _) (H.nn _ _)
    exact add_nonneg (H.nn _ _) (H.nn _ _)
  | two a b eq ab =>
    subst s
    have h := (H.two w hw ab (pos a (by simp)) (pos b (by simp))).trans (maximum_safe _ _)
    simp only [vertex,edge,Nat.cast_add] at h
    simp [PathHall.paid,adj_ne G ab,diag G w,reflect_line w Z a b]
    linarith only [h]
  | three a b d eq ab bd ad =>
    subst s
    have h := (H.three w hw ab bd ad (pos a (by simp)) (pos b (by simp)) (pos d (by simp))).trans
      (maximum_safe _ _)
    have no : ¬Adj Z a d := fun he => G.no_triangle ab bd (G.symm he)
    simp only [vertex,edge,Nat.cast_add] at h
    simp [PathHall.paid,adj_ne G ab,adj_ne G bd,ad,diag G w,reflect_line w Z a b,reflect_line w Z b d,
      off w no,off w (mt G.symm no)]
    linarith only [h]
  | four a b d e eq ab bd de ad be =>
    subst s
    have h := (H.four w hw ab bd de ad be (pos a (by simp)) (pos b (by simp))
      (pos d (by simp)) (pos e (by simp))).trans (maximum_safe _ _)
    have no₁ : ¬Adj Z a d := fun he => G.no_triangle ab bd (G.symm he)
    have no₂ : ¬Adj Z b e := fun he => G.no_triangle bd de (G.symm he)
    have no₃ : ¬Adj Z a e := fun he => G.no_square ab bd de (G.symm he) ad be
    have ae : a ≠ e := by rintro rfl; exact G.no_triangle ab bd de
    simp only [vertex,edge,Nat.cast_add] at h
    simp [PathHall.paid,adj_ne G ab,adj_ne G bd,adj_ne G de,ad,be,ae,diag G w,
      reflect_line w Z a b,reflect_line w Z b d,reflect_line w Z d e,
      off w no₁,off w (mt G.symm no₁),off w no₂,off w (mt G.symm no₂),
      off w no₃,off w (mt G.symm no₃)]
    linarith only [h]

#print axioms words_fit
end Reservations.Selection.System.Transfer.FixedShares
