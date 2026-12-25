import Reservations.Analysis

/-!
# Finite partitions for the two threshold averages

All events may be included. The intervals have disjoint interiors
and telescope for every potential, so the same partition works
for length and logarithmic mass.
-/
noncomputable section
namespace Reservations.PriceIntervals
open Finset Classical
set_option maxHeartbeats 1400000

abbrev Cell := ℝ × ℝ

structure Split (lo hi : ℝ) (events : Finset ℝ) where
  cells : Finset Cell
  bounds : ∀ x ∈ cells, lo ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ hi
  clear : ∀ x ∈ cells, ∀ e ∈ events, ¬(x.1 < e ∧ e < x.2)
  total : ∀ f : ℝ → ℝ, (∑ x ∈ cells, (f x.2-f x.1)) = f hi-f lo

theorem interior {l t : ℝ} (events : Finset ℝ) (lt : l < t)
    (e : ∀ x ∈ events, l < x ∧ x < t) : Nonempty (Split l t events) := by
  induction events using Finset.induction_on_max generalizing t with
  | empty =>
    exact ⟨⟨{(l,t)},by simp [lt],by simp,by simp⟩⟩
  | insert a E high ih =>
    obtain ⟨la,at'⟩ := e a (mem_insert_self _ _)
    obtain ⟨P⟩ := ih la (fun x hx => ⟨(e x (mem_insert_of_mem hx)).1,high x hx⟩)
    have fresh : (a,t) ∉ P.cells := fun h => at'.not_ge (P.bounds (a,t) h).2.2
    refine ⟨⟨insert (a,t) P.cells,?_,?_,?_⟩⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨la.le,at',le_rfl⟩
      obtain ⟨a₁,a₂,a₃⟩ := P.bounds x hx
      exact ⟨a₁,a₂,a₃.trans at'.le⟩
    · intro x hx y hy h
      rcases mem_insert.mp hx with rfl|hx
      · rcases mem_insert.mp hy with rfl|hy
        · exact lt_irrefl _ h.1
        exact (high y hy).not_ge h.1.le
      rcases mem_insert.mp hy with rfl|hy
      · exact h.2.not_ge (P.bounds _ hx).2.2
      exact P.clear x hx y hy h
    intro f
    rw [sum_insert fresh,P.total]
    dsimp
    ring

theorem partition {l t : ℝ} (events : Finset ℝ) (lt : l < t) : Nonempty (Split l t events) := by
  obtain ⟨P⟩ := interior (events.filter (fun x => l < x ∧ x < t)) lt
    (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨⟨P.cells,P.bounds,?_,P.total⟩⟩
  intro x hx e he h
  obtain ⟨b,_,c⟩ := P.bounds _ hx
  exact P.clear _ hx _ (mem_filter.mpr ⟨he,b.trans_lt h.1,h.2.trans_le c⟩) h

def width (x : Cell) := x.2 - x.1
def mass (x : Cell) := Real.log x.2 - Real.log x.1
def cutoff (x : Cell) := width x / mass x

theorem log_bound {a b : ℝ} (a₀ : 0 < a) (ab : a < b) :
    (Real.log b - Real.log a)*a < b-a ∧ b-a < (Real.log b-Real.log a)*b := by
  have b₀ := a₀.trans ab
  have t := Real.log_lt_sub_one_of_pos (div_pos b₀ a₀) ((one_lt_div a₀).mpr ab).ne'
  have s := Real.log_lt_sub_one_of_pos (div_pos a₀ b₀) ((div_lt_one b₀).mpr ab).ne
  rw [Real.log_div b₀.ne' a₀.ne'] at t
  rw [Real.log_div a₀.ne' b₀.ne'] at s
  have ht := mul_lt_mul_of_pos_right t a₀
  have hs := mul_lt_mul_of_pos_right s b₀
  rw [sub_mul (b/a),div_mul_cancel₀ _ a₀.ne'] at ht
  rw [sub_mul (a/b),div_mul_cancel₀ _ b₀.ne'] at hs
  constructor <;> linarith only [ht,hs]

namespace Split
variable {l t : ℝ} {events : Finset ℝ} (P : Split l t events) {x : Cell}

theorem positive (h : 0 < l) (hx : x ∈ P.cells) : 0 < mass x :=
  sub_pos.mpr (Real.log_lt_log (h.trans_le (P.bounds x hx).1) (P.bounds x hx).2.1)

theorem inside (h : 0 < l) (hx : x ∈ P.cells) : x.1 < cutoff x ∧ cutoff x < x.2 := by
  obtain ⟨a,b⟩ := log_bound (h.trans_le (P.bounds x hx).1) (P.bounds x hx).2.1
  rw [cutoff,lt_div_iff₀ (P.positive h hx),div_lt_iff₀ (P.positive h hx),mul_comm x.1,mul_comm x.2]
  exact ⟨a,b⟩

theorem mean (h : 0 < l) : (∑ x ∈ P.cells, mass x * cutoff x) = t-l := by
  apply Eq.trans _ (P.total id)
  exact sum_congr rfl fun x hx => mul_div_cancel₀ (width x) (P.positive h hx).ne'

theorem exact : (∑ x ∈ P.cells, mass x) = Real.log t - Real.log l := P.total Real.log

end Split
end Reservations.PriceIntervals
