import Shift.Transfer

/-! # Rational evaluation of the single objective for the common shift -/

namespace Reservations.ShiftMachine
open Column Finset

def factor : ℚ := (P - 374/100)/2
lemma factor_cast : (factor : ℝ) = ((P:ℝ)-3.74)/2 := by
  unfold factor
  push_cast
  norm_num

attribute [local irreducible] mu P Q u Hrho Lminus factor

def phase (a s : ℚ) := if s ≤ a then s/a else s/(a*mu)
def stair (y : ℚ) := y / (1-1/mu)
def clip (y : ℚ) := max ((1+u)*y-1) 0
def window (y : ℚ) := (mu-1-u)*(1/mu)*stair y + max (1-(1+u)*y) 0
def weight (r : Row) (y : ℚ) :=
  Q * (r.2.1 * stair y) + P * (r.2.2.1 * clip y) -
    factor * (r.2.2.2 * (window y - Lminus * stair y))
def evaluate (s : ℚ) (r : Row) := weight r (phase r.1 s)
def score (rs : Rows) (s : ℚ) := (rs.map (evaluate s)).sum
def limit (rs : Rows) := Hrho * (Q * (rs.map (fun r => r.2.1)).sum + P * u^2 / 2)
def allowed (rs : Rows) (s : ℚ) :=
  decide (1 < s) && decide (s < mu) && !(rs.map Prod.fst).contains s &&
    decide (score rs s < limit rs)

def Good (rs : Rows) (s : ℚ) : Prop :=
  1 < s ∧ s < mu ∧ s ∉ rs.map Prod.fst ∧ score rs s < limit rs

theorem allowed_iff (rs : Rows) (s : ℚ) : allowed rs s = true ↔ Good rs s := by
  simp [allowed,Good,and_assoc]

noncomputable def realEval (s : ℝ) (r : RRow) :=
  (Q : ℝ) * (r.2.1 * Grid.gridStep mu r.1 s) +
  (P : ℝ) * (r.2.2.1 * Grid.clipping mu r.1 u s) -
  (((P:ℝ)-3.74)/2) *
    (r.2.2.2 * (Grid.window mu r.1 u s - (Lminus:ℝ) * Grid.gridStep mu r.1 s))

lemma phase_cast (a s : ℚ) : (phase a s : ℝ) = Grid.phase mu a s := by
  unfold phase Grid.phase
  simp only [Rat.cast_le]
  split <;> simp

lemma evaluate_cast (r : Row) (s : ℚ) :
    (evaluate s r : ℝ) = realEval s (embed r) := by
  unfold evaluate weight stair clip window stair realEval Grid.window Grid.clipping Grid.gridStep
  dsimp only [embed]
  simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_max,
    Rat.cast_zero,Rat.cast_one,phase_cast,factor_cast]

variable {ι : Type} [Fintype ι] {Δ : ℝ} {rs : Rows} {d : Grid.Data ι Δ}

theorem Matches.score_cast (h : Matches rs d) (s : ℚ) :
    (score rs s : ℝ) = gridObjective d.H d.D d.residual s := by
  have he : ((rs.map (evaluate s)).map (fun q : ℚ => (q:ℝ))) =
      rs.map (fun r => realEval s (embed r)) := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => evaluate_cast r s
  rw [score,cast_sum,he,h (realEval s)]
  simp only [gridObjective,Grid.Data.H,Grid.Data.D,Grid.Data.residual,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  rfl

theorem Matches.limit_cast (h : Matches rs d) : (limit rs : ℝ) = shiftLimit Δ := by
  have he : (((rs.map (fun r => r.2.1)).sum : ℚ) : ℝ) = Δ := by
    rw [cast_sum,List.map_map]
    exact (h (fun r => r.2.1)).trans d.sumDefect
  unfold limit shiftLimit
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_mul,he]
  push_cast
  rfl

theorem Matches.good_iff (h : Matches rs d) (s : ℚ) :
    Good rs s ↔ (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ) ∧ (s:ℝ) ∉ Finset.univ.image d.a ∧
      gridObjective d.H d.D d.residual s < shiftLimit Δ := by
  rw [Good,h.events,← h.score_cast,← h.limit_cast,Set.mem_Ioo]
  simp only [Rat.cast_lt,and_assoc]
  norm_cast

theorem Matches.exists_good (h : Matches rs d) : ∃ s, Good rs s := by
  obtain ⟨s,hgood⟩ := d.rational_shift
  exact ⟨s,(h.good_iff s).mpr hgood⟩

end Reservations.ShiftMachine
