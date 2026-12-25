import Reservations.TreeEvents

/-! A deterministic approximation to the same ideal spanning tree law as
the conditional estimates. Each step may use any certified overfull edge.
The iteration counter is polynomial and does not depend on the LP data. -/
namespace Reservations.Exterior
namespace Law
variable {I Ω : Type}

def advance (find : List I → Option I) (l : List I) :=
  match find l with
  | none => l
  | some i => i :: l

variable [Fintype Ω] [Nonempty Ω]
def Detects (ref : Law Ω) (X : I → Ω → ℝ) (α : ℝ) (find : List I → Option I) : Prop :=
  ∀ l, match find l with
  | none => ∀ i, (gibbs (score X α l)).avg (X i) ≤ ref.avg (X i) + α
  | some i => ref.avg (X i) + α < (gibbs (score X α l)).avg (X i)

theorem iterate_fit {X : I → Ω → ℝ} (hX : ∀ i w, X i w = 0 ∨ X i w = 1)
    {ref : Law Ω} {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    {find : List I → Option I} (detect : Detects ref X α find)
    (b : ℕ) (l : List I) (hv : Valid ref X α l)
    (hbudget : ref.energy (score X α l) < b * (α^2/4)) :
    let r := (advance find)^[b] l
    Valid ref X α r ∧ r.length < l.length + b ∧
    ∀ i, (gibbs (score X α r)).avg (X i) ≤ ref.avg (X i) + α := by
  induction b generalizing l with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hbudget
    exact ((ref.energy_nonneg _).not_gt hbudget).elim
  | succ b ih =>
    have det := detect l
    cases e : find l with
    | none =>
      rw [e] at det
      have fixed : advance find l = l := by simp [advance,e]
      rw [Function.iterate_fixed fixed]
      exact ⟨hv,by omega,det⟩
    | some i =>
      rw [e] at det
      have step : advance find l = i :: l := by simp [advance,e]
      have hi : ref.avg (X i) + α < (gibbs (score X α l)).avg (X i) := det
      have next : ref.energy (score X α (i :: l)) < b * (α^2/4) := by
        rw [score]
        rw [Nat.cast_succ] at hbudget
        linarith only [hbudget, ref.energy_step (score X α l) (X i) (hX i) α ha ha1 hi]
      rw [Function.iterate_succ_apply,step]
      have h := ih (i::l) (.step hv hi) next
      exact ⟨h.1,lt_of_lt_of_eq h.2.1 (by simp; omega),h.2.2⟩

end Law

namespace Trees
open TSPGap Finset
set_option maxHeartbeats 1250000

def denominator (n : ℕ) := 10^14 * (n+1)^5
def iterations (n : ℕ) := 4 * (n+1)^2 * (denominator n)^2 + 1
def increment (n : ℕ) : ℚ := 1 / (denominator n : ℚ)

theorem denominator_pos (n : ℕ) : 0 < denominator n := by unfold denominator; positivity

theorem increment_cast (n : ℕ) : (increment n:ℝ) = 1 / (denominator n:ℝ) := by
  unfold increment
  push_cast
  rfl

theorem increment_bounds (n : ℕ) : 0 < (increment n:ℝ) ∧ (increment n:ℝ) ≤ 1 := by
  rw [increment_cast]
  have hd : (1:ℝ) ≤ denominator n := by exact_mod_cast denominator_pos n
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by simpa using hd)⟩

theorem label_count (n : ℕ) : (Fintype.card (Edge n):ℝ) ≤ ((n:ℝ)+1)^2 := by
  have h : Fintype.card (Edge n) ≤ Fintype.card (Fin n × Fin n) :=
    Fintype.card_le_of_surjective (fun p => s(p.1,p.2)) (by
      intro e
      induction e using Sym2.ind with | _ i j => exact ⟨(i,j),rfl⟩)
  rw [Fintype.card_prod,Fintype.card_fin] at h
  have h' : (Fintype.card (Edge n):ℝ) ≤ (n:ℝ)*n := by exact_mod_cast h
  exact h'.trans (by nlinarith)

variable {n : ℕ}

theorem budget (hn : 2 ≤ n) :
    Real.log (Fintype.card (Sample n)) < (iterations n:ℝ) * ((increment n:ℝ)^2/4) := by
  let _ := sample_nonempty hn
  have hlog : Real.log (Fintype.card (Sample n)) ≤ (Fintype.card (Edge n) : ℝ) * Real.log 2 := by
    have hc' : (Fintype.card (Sample n) : ℝ) ≤ 2 ^ Fintype.card (Edge n) :=
      by exact_mod_cast sample_bound n
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) hc'
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have ht : Real.log (Fintype.card (Sample n)) ≤ ((n:ℝ)+1)^2 :=
    hlog.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2).trans (label_count n))
  apply ht.trans_lt
  rw [increment_cast]
  have hd : (0:ℝ) < denominator n := Nat.cast_pos.mpr (denominator_pos _)
  unfold iterations
  push_cast
  field_simp
  linarith

theorem tv_rate (n : ℕ) :
    (Fintype.card (Edge n):ℝ)^2 * (increment n:ℝ) ≤ 1 / (10^14*((n:ℝ)+1)) := by
  rw [increment_cast,denominator]
  push_cast
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (label_count n) 2)
    (by positivity : 0 ≤ (1:ℝ) / (100000000000000*((n:ℝ)+1)^5))).trans
  exact le_of_eq (by field_simp <;> norm_num)

def history (find : List (Edge n) → Option (Edge n)) :=
  (Law.advance find)^[iterations n] []

noncomputable def fitted (hn : 2 ≤ n) (find : List (Edge n) → Option (Edge n)) : Law (Sample n) :=
  letI := sample_nonempty hn
  Law.gibbs (Law.score (Law.feature (flag n)) (increment n) (history find))

def Detects (hn : 2 ≤ n) {y : Edge n → ℝ} (μ : TreeDist n y)
    (find : List (Edge n) → Option (Edge n)) : Prop :=
  letI := sample_nonempty hn
  Law.Detects (asLaw μ) (Law.feature (flag n)) (increment n) find

theorem fit_spec (hn : 2 ≤ n) {y : Edge n → ℝ} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    {find : List (Edge n) → Option (Edge n)} (detect : Detects hn μ find) :
    (history find).length < iterations n ∧
    (fitted hn find).tv (asLaw μ) ≤ 1/(10^14*((n:ℝ)+1)) := by
  let _ := sample_nonempty hn
  let _ : Nonempty (Edge n) := ⟨s((⟨0,by omega⟩ : Fin n), (⟨1,by omega⟩ : Fin n))⟩
  obtain ⟨ha,ha1⟩ := increment_bounds n
  obtain ⟨_,hlen,hfit⟩ := Law.iterate_fit (Law.feature_binary (flag n) flag_binary)
    ha ha1 detect (iterations n) [] .start (by rw [Law.initial_energy]; exact budget hn)
  refine ⟨by simpa only [history,List.length_nil,zero_add] using hlen,?_⟩
  have hl1 := (asLaw μ).marginal_l1 _ _ (n-1:ℕ) (Law.feature_total (flag n) (n-1) flag_total)
    _ ha.le hfit
  obtain ⟨v,hl⟩ := max_entropy_sequence μ hμ
  obtain ⟨u,hu⟩ := Law.score_is_product (flag n) (increment n) (history find)
  unfold fitted
  unfold history at hu ⊢
  rw [hu] at hl1 ⊢
  have ht := Law.variation_to_ideal (flag n) (n-1) flag_total
    (edge_anticorrelation hn) (asLaw μ) v hl u
  refine ht.trans ((mul_le_mul_of_nonneg_left hl1 (by positivity)).trans ?_)
  let m := Fintype.card (Edge n)
  have hm : ((m - 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ 1)
  calc
    _ ≤ (m:ℝ) / 2 * (2 * m * (increment n:ℝ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (by norm_num)) (by positivity)
    _ = (Fintype.card (Edge n):ℝ)^2 * (increment n:ℝ) := by unfold m; ring
    _ ≤ _ := tv_rate n

end Trees
end Reservations.Exterior
#print axioms Reservations.Exterior.Trees.fit_spec
