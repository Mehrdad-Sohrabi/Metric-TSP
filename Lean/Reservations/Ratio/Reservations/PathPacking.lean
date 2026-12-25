import Reservations.PathConflicts

/-!
# The packing inequality in Section 6
Every finite noncrossing hard/soft problem admits an optimal hard-stable
choice and a fractional triangle packing proving the stated score bound.
The proof uses a direct law on the original witnesses.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 1600000

variable (P : Problem)

def stable (A : Finset ℕ) := A ⊆ P.vertices ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ P.hard a b

def score (A : Finset ℕ) :=
  (∑ i : ↥P.vertices, if i.val ∈ A then P.weight i.val else 0) -
  (∑ e : ↥P.soft, if e.val.1 ∈ A ∧ e.val.2 ∈ A then P.penalty e.val.1 e.val.2 else 0)

def total := ∑ i : ↥P.vertices, P.weight i.val

theorem optimal : ∃ A, P.stable A ∧ ∀ B, P.stable B → P.score B ≤ P.score A := by
  let Q := P.vertices.powerset.filter P.stable
  have hn : Q.Nonempty := ⟨∅,mem_filter.mpr ⟨empty_mem_powerset _,by simp [stable]⟩⟩
  obtain ⟨A,ha,hm⟩ := Q.exists_max_image P.score hn
  exact ⟨A,(mem_filter.mp ha).2,fun B hb => hm B (mem_filter.mpr ⟨mem_powerset.mpr hb.1,hb⟩)⟩

variable {P} {ι : Type} [Fintype ι] {L : Law ι} {y : P.Resources → ℝ}

def outcome (P : Problem) (L : Law ι) (i : ι) := P.vertices.filter (fun a => L.bit a i)

theorem no_conflict (h : Valid P.vertices P.edge (marginal y) (distance y) L)
    (i : ι) (hi : 0 < L.w i) : P.stable (P.outcome L i) := by
  refine ⟨filter_subset _ _,?_⟩
  intro a ha b hb hh
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hf := penalty_bound y ha hb (P.sub _ _ hh)
  rw [hard_zero y hh,← h.2 _ ha _ hb (P.sub _ _ hh),zero_div] at hf
  have h₁ : L.w i ≤ pair L.w (L.bit a) (L.bit b) := by
    simp only [pair,mass]
    have hh := single_le_sum (s := univ)
      (f := fun j => if (L.bit a j && L.bit b j) then L.w j else 0)
      (fun j _ => by split; exact L.nonneg _; exact le_rfl) (mem_univ i)
    simpa [ha',hb'] using hh
  exact hi.not_ge (h₁.trans hf)

theorem expected (h : Valid P.vertices P.edge (marginal y) (distance y) L) :
    2*P.total - (∑ r, P.cap r * y r) ≤ 5 * ∑ i, L.w i * P.score (P.outcome L i) := by
  have hv (a : ↥P.vertices) :
      5 * (∑ i, L.w i * (if a.val ∈ P.outcome L i then P.weight a.val else 0)) =
      2*P.weight a.val-P.weight a.val * y (.inl a) := by
    have he : (∑ i, L.w i * (if a.val ∈ P.outcome L i then P.weight a.val else 0)) =
        mass L.w (L.bit a.val) * P.weight a.val := by
      rw [mass,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [outcome,mem_filter,a.property,true_and]
      split <;> simp
    rw [he,h.1 _ a.property,marginal,vertex_at]
    ring
  have he (e : ↥P.soft) :
      5 * (∑ i, L.w i * (if e.val.1 ∈ P.outcome L i ∧ e.val.2 ∈ P.outcome L i then
          P.penalty e.val.1 e.val.2 else 0)) ≤ P.penalty e.val.1 e.val.2 * y (.inr e) := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp e.property).1
    have hh := (mem_filter.mp e.property).2.2.1
    have hv := penalty_bound y ha hb hh
    rw [toll_at,← h.2 _ ha _ hb hh] at hv
    have hh' : (∑ i, L.w i * (if e.val.1 ∈ P.outcome L i ∧ e.val.2 ∈ P.outcome L i then
          P.penalty e.val.1 e.val.2 else 0)) =
        pair L.w (L.bit e.val.1) (L.bit e.val.2) * P.penalty e.val.1 e.val.2 := by
      rw [pair,mass,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [outcome,mem_filter,ha,hb,true_and,Bool.and_eq_true]
      split <;> simp
    rw [hh']
    linarith only [mul_le_mul_of_nonneg_right hv (P.penalty_nn _ ha _ hb)]
  have h₁ := sum_congr (s₁ := univ) rfl (fun i _ => hv i)
  have h₂ := sum_le_sum (s := univ) (fun e _ => he e)
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_comm] at h₁
  rw [← mul_sum,sum_comm] at h₂
  rw [Fintype.sum_sum_type]
  simp only [score,mul_sub,mul_sum,sum_sub_distrib,cap,Sum.elim_inl,Sum.elim_inr,total]
  simp only [mul_sum] at h₁ h₂
  linarith only [h₁,h₂]

variable (P)

/-- The triangle packing lower bound, including the capacities on both
vertices and soft edges. The maximum packing can only weaken this bound. -/
theorem packing :
    ∃ A, P.stable A ∧ (∀ B, P.stable B → P.score B ≤ P.score A) ∧
      ∃ p, Packing.Feasible P.uses P.cap p ∧
        (2*P.total - ∑ t, p t)/5 ≤ P.score A := by
  obtain ⟨A,hA,hmax⟩ := P.optimal
  have cert (y : P.Resources → ℝ) (hn : ∀ r, 0 ≤ y r ∧ y r ≤ 1) (hc : Packing.Cover P.uses y) :
      2*P.total - 5*P.score A ≤ ∑ r, P.cap r * y r := by
    obtain ⟨ι,inst,L,hL⟩ := realize P.outer (distances y hc hn)
    have hh : (∑ i, L.w i * P.score (P.outcome L i)) ≤ P.score A := by
      calc
        _ ≤ ∑ i, L.w i * P.score A := by
          refine sum_le_sum fun i _ => ?_
          rcases (L.nonneg i).eq_or_lt with h|h
          · rw [← h,zero_mul,zero_mul]
          exact mul_le_mul_of_nonneg_left (hmax _ (no_conflict hL i h)) h.le
        _ = _ := by rw [← sum_mul,L.unit,one_mul]
    linarith only [expected hL,hh]
  obtain ⟨p,hp,h⟩ := Packing.pack P.uses P.cap P.cap_nn _ cert
  exact ⟨A,hA,hmax,p,hp,by linarith only [h]⟩

end Reservations.Paths.Polygon.Problem
