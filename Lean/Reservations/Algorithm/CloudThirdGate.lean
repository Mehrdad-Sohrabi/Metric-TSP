import CloudThirdToss

/-! The conditional quarter bound.  A newly vanishing translate costs
one half. The opposite designation then leaves a nonzero ordinary image,
so its future cost is zero. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def blocked (k : ℕ) (a : A) (i : J) (W : Submodule F A) : Prop :=
  ∃ b r, D.Below k (a + D.value i b) ∧ a + D.value i b ∉ W ∧
    a + D.value i b + D.raw r ∈ W

def reached (a : A) (i : J) (W : Submodule F A) : Prop :=
  ∃ b, a + D.value i b ∈ W

def gate (k : ℕ) (a : A) (i : J) (W : Submodule F A) : ℝ :=
  if D.blocked k a i W then 0 else if D.reached a i W then 1/2 else 1/4

variable (k : ℕ) (x : Mask A) (s : J → Bool) (a : A) (i : J)

theorem gate_range (W : Submodule F A) : 0 ≤ D.gate k a i W ∧ D.gate k a i W ≤ 1/2 := by
  unfold gate
  split_ifs <;> norm_num

theorem gate_initial (hs : D.Nonslot a) : D.gate 0 a i (D.L x s 0) ≤ 1/4 := by
  have hn : ¬D.reached a i (D.L x s 0) := by
    rintro ⟨b,hb⟩
    have he : a + D.value i b = 0 := by simpa [L,run,pins] using hb
    exact hs i b (by rw [← add_zero a,← double_zero (D.value i b),← add_assoc,he,zero_add])
  rw [gate,ite_eq_right hn]
  split <;> norm_num

theorem blocked_next (h : D.blocked k a i (D.L x s k)) :
    D.blocked (k+1) a i (D.L x s (k+1)) := by
  obtain ⟨b,r,hl,hn,he⟩ := h
  exact ⟨b,r,(fun m hm => hl _ (by omega)),
    (D.stable x s hl (Nat.le_succ k)).not.mpr hn,D.L_mono x s (Nat.le_succ k) he⟩

theorem blocked_opposite (hn : ¬D.reached a i (D.L x s k))
    (h : D.reached a i (D.L x s (k+1))) :
    D.blocked (k+1) a i (D.L x (D.turn k s) (k+1)) := by
  obtain ⟨b,hb⟩ := h
  cases ho : D.owner k with
  | none =>
    simp only [L,D.run_empty x s ho] at hb
    exact (hn ⟨b,hb⟩).elim
  | some j =>
    obtain rfl := (D.owner_eq _ _).mp ho
    rw [D.turn_eq]
    obtain hold|⟨_,he⟩ := (D.mem_step x s j _).mp hb
    · exact (hn ⟨b,hold⟩).elim
    refine ⟨b,D.slot j (s j),D.lower x s hb,?_,?_⟩
    · intro h'
      have h₁ : D.Falls x s (a+D.value i b) := D.L_mono x s (D.bound j) hb
      have h₂ : D.Falls x (flip j s) (a+D.value i b) := D.L_mono x (flip j s) (D.bound j) h'
      have ht : D.Top (D.ht j) (a+D.value i b) := by
        refine ⟨D.lower x s hb,?_⟩
        have eq := D.lower x s he _ le_rfl
        rw [map_add,(D.top j _).2] at eq
        rcases binary (D.test (D.ht j) (a+D.value i b)) with hz|hz
        · rw [hz,zero_add] at eq
          exact (one_ne_zero eq).elim
        exact hz
      have cap := (D.pair_cap x s j ht).trans (ind_le_one _)
      rw [ind,ite_eq_left h₁,ind,ite_eq_left h₂] at cap
      norm_num at cap
    · apply D.L_mono x (flip j s) (Nat.le_succ _)
      simpa only [L,D.flip_run,value] using he

theorem gate_pair :
    D.gate (k+1) a i (D.L x s (k+1)) +
    D.gate (k+1) a i (D.L x (D.turn k s) (k+1)) ≤ 2*D.gate k a i (D.L x s k) := by
  have ht : D.L x (D.turn k s) k = D.L x s k := by simp only [L,D.turn_run]
  have he : D.turn k (D.turn k s) = s := by
    unfold turn
    cases D.owner k with
    | none => rfl
    | some j => exact flip_flip _ _
  have h₁ := (D.gate_range (k+1) a i (D.L x s (k+1))).2
  have h₂ := (D.gate_range (k+1) a i (D.L x (D.turn k s) (k+1))).2
  by_cases hb : D.blocked k a i (D.L x s k)
  · have h₃ := D.blocked_next k x s a i hb
    have h₄ := D.blocked_next k x (D.turn k s) a i (by rw [ht]; exact hb)
    norm_num [gate,hb,h₃,h₄]
  by_cases hr : D.reached a i (D.L x s k)
  · rw [show D.gate k a i (D.L x s k) = 1/2 by rw [gate,ite_eq_right hb,ite_eq_left hr]]
    linarith only [h₁,h₂]
  rw [show D.gate k a i (D.L x s k) = 1/4 by rw [gate,ite_eq_right hb,ite_eq_right hr]]
  by_cases h : D.reached a i (D.L x s (k+1))
  · have H := D.blocked_opposite k x s a i hr h
    rw [show D.gate (k+1) a i (D.L x (D.turn k s) (k+1)) = 0 by rw [gate,ite_eq_left H]]
    linarith only [h₁]
  by_cases h' : D.reached a i (D.L x (D.turn k s) (k+1))
  · have H := D.blocked_opposite k x (D.turn k s) a i (by rw [ht]; exact hr) h'
    rw [he] at H
    rw [show D.gate (k+1) a i (D.L x s (k+1)) = 0 by rw [gate,ite_eq_left H]]
    linarith only [h₂]
  simp only [gate,ite_eq_right h,ite_eq_right h']
  split_ifs <;> norm_num

theorem gate_open (h : D.Top (D.ht i) a) (hf : D.Falls x s a) :
    D.gate (D.ht i) a i (D.L x s (D.ht i)) = 1/2 := by
  obtain ⟨ha,hb⟩ := (D.entry x s i h).mp hf
  have hr : D.reached a i (D.L x s (D.ht i)) := ⟨s i,hb⟩
  have hn : ¬D.blocked (D.ht i) a i (D.L x s (D.ht i)) := by
    rintro ⟨b,r,_,he,hc⟩
    have neq : s i ≠ b := by intro h'; rw [h'] at hb; contradiction
    have eq : s i = !b := by cases b <;> cases e : s i <;> simp_all
    rw [eq] at hb
    have H := Submodule.add_mem _ hc hb
    rw [add_right_comm _ (D.raw r),add_add_add_comm a _ a _,double_zero,zero_add,D.partner] at H
    exact ha.2.2 r H
  rw [gate,ite_eq_right hn,ite_eq_left hr]

theorem gate_final (h : D.Top (D.ht i) a) :
    ind (D.Falls x s a)+ind (D.Falls x (flip i s) a) ≤
      2*D.gate (D.ht i) a i (D.L x s (D.ht i))*miss (D.mark i) x := by
  have hp := (D.pair_cap x s i h).trans (ind_imp (fun ha => ha.1 : D.Allowed x s i → x (D.mark i) = 0))
  change _ ≤ miss (D.mark i) x at hp
  by_cases hf : D.Falls x s a
  · rw [D.gate_open x s a i h hf]
    linarith only [hp]
  by_cases hf' : D.Falls x (flip i s) a
  · have hh := D.gate_open x (flip i s) a i h hf'
    rw [show D.L x (flip i s) (D.ht i) = D.L x s (D.ht i) by simp only [L,D.flip_run]] at hh
    rw [hh]
    linarith only [hp]
  rw [ind,ite_eq_right hf,ind,ite_eq_right hf',zero_add]
  exact mul_nonneg (mul_nonneg (by norm_num) (D.gate_range _ _ _ _).1) (miss_bounds _ _).1
end Reservations.Selection.System
#print axioms Reservations.Selection.System.gate_final
