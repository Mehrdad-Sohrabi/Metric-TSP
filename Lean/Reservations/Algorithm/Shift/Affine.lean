import Shift.Score

/-!
# Breakpoints and affine pieces

In addition to the phase change at a, clipping can change formula at
a/(1+u) or aμ/(1+u). Listing all three values avoids having to decide
which branch of the phase actually contains the clipping breakpoint.
-/

namespace Reservations.ShiftMachine
open Column

lemma u_positive : 0 < u := by decide +kernel
lemma scale_positive : 0 < 1 + u := add_pos one_pos u_positive

attribute [local irreducible] mu P Q u Hrho Lminus factor

def breaks (r : Row) : List ℚ := [r.1,r.1/(1+u),r.1*mu/(1+u)]

def events (rs : Rows) : List ℚ := 1 :: mu :: rs.flatMap breaks

def Piece (f : ℚ → ℚ) (l h : ℚ) : Prop :=
  ∃ A B : ℚ, ∀ t ∈ Set.Ioo l h, f t = A*t + B

lemma Piece.add {f g : ℚ → ℚ} {l h : ℚ} (hf : Piece f l h) (hg : Piece g l h) :
    Piece (fun t => f t + g t) l h := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  exact ⟨a+c,b+d,fun t ht => by dsimp only; rw [hf t ht,hg t ht]; ring⟩

lemma no_event {l h x : ℚ} (hx : x ∉ Set.Ioo l h) : x ≤ l ∨ h ≤ x := by
  by_cases hh : x ≤ l
  · exact .inl hh
  exact .inr (le_of_not_gt (fun hs => hx ⟨lt_of_not_ge hh,hs⟩))

lemma linear_phase (r : Row) {l h : ℚ} (he : ∀ b ∈ breaks r, b ∉ Set.Ioo l h) :
    ∃ d : ℚ, (∀ t ∈ Set.Ioo l h, phase r.1 t = t/d) ∧ d/(1+u) ∉ Set.Ioo l h := by
  rcases no_event (he r.1 (by simp [breaks])) with h₁|h₂
  · refine ⟨r.1*mu, fun t ht => ?_, he _ (by simp [breaks])⟩
    exact ite_eq_right (not_le.mpr (lt_of_le_of_lt h₁ ht.1))
  · refine ⟨r.1, fun t ht => ?_, he _ (by simp [breaks])⟩
    exact ite_eq_left (ht.2.le.trans h₂)

lemma linear_clip {l h d : ℚ} (hl : 1 ≤ l) (hd : d/(1+u) ∉ Set.Ioo l h) :
    (∀ t ∈ Set.Ioo l h, (1+u)*(t/d) ≤ 1) ∨
      (∀ t ∈ Set.Ioo l h, 1 ≤ (1+u)*(t/d)) := by
  by_cases hpos : 0 < d
  · rcases no_event hd with ha|hb
    · right
      intro t ht
      have hz := (div_le_iff₀ scale_positive).mp (ha.trans ht.1.le)
      rw [← mul_div_assoc,le_div_iff₀ hpos,one_mul,mul_comm]
      exact hz
    · left
      intro t ht
      have hz := (le_div_iff₀ scale_positive).mp (ht.2.le.trans hb)
      rw [← mul_div_assoc,div_le_iff₀ hpos,one_mul,mul_comm]
      exact hz
  left
  intro t ht
  have ht' : 0 ≤ t := zero_le_one.trans (hl.trans ht.1.le)
  exact (mul_nonpos_of_nonneg_of_nonpos scale_positive.le
    (div_nonpos_of_nonneg_of_nonpos ht' (le_of_not_gt hpos))).trans zero_le_one

set_option maxHeartbeats 800000 in
lemma evaluate_piece (r : Row) {l h : ℚ} (hl : 1 ≤ l)
    (he : ∀ b ∈ breaks r, b ∉ Set.Ioo l h) :
    Piece (fun t => evaluate t r) l h := by
  obtain ⟨d,hd,hbr⟩ := linear_phase r he
  let m := (1/d)/(1-1/mu)
  let k := (1+u)/d
  let w := (mu-1-u)*(1/mu)*m
  rcases linear_clip hl hbr with hlo|hhi
  · refine ⟨Q*(r.2.1*m) - factor*(r.2.2.2*(w-k-Lminus*m)),-(factor*r.2.2.2),?_⟩
    intro t ht
    dsimp only
    rw [evaluate,hd t ht,weight,clip,window,max_eq_right (sub_nonpos.mpr (hlo _ ht)),
      max_eq_left (sub_nonneg.mpr (hlo _ ht))]
    unfold w k m stair
    ring
  · refine ⟨Q*(r.2.1*m) + P*(r.2.2.1*k) - factor*(r.2.2.2*(w-Lminus*m)),
      -(P*r.2.2.1),?_⟩
    intro t ht
    dsimp only
    rw [evaluate,hd t ht,weight,clip,window,max_eq_left (sub_nonneg.mpr (hhi _ ht)),
      max_eq_right (sub_nonpos.mpr (hhi _ ht))]
    unfold w k m stair
    ring

theorem score_piece (rs : Rows) {l h : ℚ} (hl : 1 ≤ l)
    (he : ∀ b ∈ events rs, b ∉ Set.Ioo l h) : Piece (score rs) l h := by
  induction rs with
  | nil => exact ⟨0,0,fun t _ => by simp [score]⟩
  | cons r rs ih =>
    have hr := evaluate_piece r (h := h) hl (fun b hb =>
      he b (by simp only [events,List.flatMap_cons,List.mem_cons,List.mem_append]; tauto))
    have hs := ih (fun b hb => he b (by
      simp only [events,List.flatMap_cons,List.mem_cons,List.mem_append] at hb ⊢
      tauto))
    have hfun : score (r :: rs) = (fun t => evaluate t r + score rs t) := by
      funext t
      rw [score,List.map_cons,List.sum_cons,score]
    rw [hfun]
    exact hr.add hs

end Reservations.ShiftMachine
