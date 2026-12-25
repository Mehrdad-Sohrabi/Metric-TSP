import Reservations.Potential

/-!
# Derandomizing the seven-position exchanges

At each merge the maximizing child is chosen using its current number
of extra exits. We then select an alternate whose actual credit and
remaining potentials reach the previous sum. The gain in each branch
is supported by edits of the seven sampled multigraphs.
-/
noncomputable section
namespace Reservations.Exterior.Exchange.Potential
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1700000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D R : Finset (Shore n)} {C : Shore n → Finset (Shore n)}
    {P Q U : Shore n} {Ω : Type} [Fintype Ω] (v : Potential n)

theorem choose_outcome (sites : Sites G W D C)
    (dis : ∀ Q ∈ D, ∀ U ∈ C Q, ∀ V ∈ C Q, U ≠ V → Disjoint U V)
    (q : Law Ω) (new : Ω → Edges n) (small : ∀ w, (new w).card ≤ 1)
    (sub : R ⊆ D) (hp : P ∈ R)
    (risk : ∀ Q ∈ R.erase P, ∀ U ∈ C Q,
      q.avg (fun w => (count (new w) (outer Q U) : ℝ)) ≤ v.rate Q U P)
    (M : Edges n) (credit : Ω → ℝ) (current : v.regional C R M P ≤ q.avg credit) :
    ∃ w, v.total C R M ≤ credit w + v.total C (R.erase P) (M + new w) := by
  obtain ⟨w,_,hw⟩ := q.exists_above (fun w => credit w + v.total C (R.erase P) (M + new w))
  refine ⟨w,le_trans ?_ hw⟩
  rw [q.avg_add credit (fun w => v.total C (R.erase P) (M + new w)),total,
    ← add_sum_erase _ _ hp]
  refine add_le_add current ?_
  unfold total
  rw [q.avg_sum (R.erase P) (fun Q w => v.regional C (R.erase P) (M + new w) Q)]
  apply sum_le_sum
  intro Q hq
  unfold regional
  rw [q.avg_sum (v.heights Q) (fun t w => v.layer C (R.erase P) (M + new w) Q t)]
  exact sum_le_sum fun t _ =>
    v.layer_mean sites dis q new small hp (sub (mem_of_mem_erase hq)) (risk Q hq) M t

/-- The rates bound alternate incidence. The width conditions say that
the finite partition does not overcharge a candidate's two scores. -/
structure Matches (G : Edges n) (W : Finset (Label n))
    (D : Finset (Shore n)) (C : Shore n → Finset (Shore n)) (c x : Vec n) : Prop where
  disjoint : ∀ Q ∈ D, ∀ U ∈ C Q, ∀ V ∈ C Q, U ≠ V → Disjoint U V
  exactA : ∀ Q ∈ D, ∀ U ∈ C Q, v.measured Q (v.A Q U)
  exactB : ∀ Q ∈ D, ∀ U ∈ C Q, v.measured Q (v.B Q U)
  offer : ∀ P ∈ D, ∀ U ∈ C P,
    ∃ d : Lottery G W P U c x,
      v.A P U ≤ d.A ∧ v.B P U ≤ d.B ∧
      ∀ Q ∈ D, Q ≠ P → Q.card ≤ P.card → ∀ Y ∈ C Q,
        d.draw.avg (fun w => (count (alternate w) (outer Q Y) : ℝ)) ≤ v.rate Q Y P

theorem measured_zero (P : Shore n) : v.measured P 0 := by
  unfold measured
  exact (sum_eq_zero fun t ht => ite_eq_right (not_le_of_gt (v.positive P t ht))).le

theorem measured_value (h : v.Matches G W D C c x) (hp : P ∈ D)
    (hu : U ∈ C P) (M : Edges n) : v.measured P (v.value P U M) := by
  unfold value
  dsimp only
  split_ifs
  · exact h.exactA P hp U hu
  · exact h.exactB P hp U hu
  · exact v.measured_zero P

theorem value_le_avg {d : Lottery G W P U c x}
    (ha : v.A P U ≤ d.A) (hb : v.B P U ≤ d.B) (M : Edges n) :
    v.value P U M ≤ d.draw.avg (d.score (count M (outer P U))) := by
  let N := count M (outer P U)
  change (if N = 0 then v.A P U else if N = 1 then v.B P U else 0) ≤ d.draw.avg (d.score N)
  rw [show d.score N = fun w => d.score N w from rfl]
  by_cases h : N = 0
  · simpa [Lottery.score,h,Lottery.A] using ha
  by_cases h' : N = 1
  · simpa [Lottery.score,h',Lottery.B] using hb
  · simp [Lottery.score,h,h',Law.avg_const]

theorem count_le {F H : Edges n} (sub : F ≤ H) (E : Finset (Label n)) :
    count F E ≤ count H E := by
  have hp := congrArg (fun X => count X E) (Multiset.sub_add_cancel sub)
  simp only [count_add] at hp
  omega

theorem advances (sites : Sites G W D C) (h : v.Matches G W D C c x) :
    Advance G W D C c x (v.total C) := by
  intro R sub P hp hmax M V enough
  rcases (C P).eq_empty_or_nonempty with empty|active
  · let q : Law Unit := ⟨fun _ => 1, by simp, by simp⟩
    have hs : v.regional C R M P ≤ q.avg (fun _ => 0) := by
      simp [regional,layer,empty,Law.avg_const]
    have risk (Q) (_ : Q ∈ R.erase P) (U) (_ : U ∈ C Q) :
        q.avg (fun _ => (count (0 : Edges n) (outer Q U) : ℝ)) ≤ v.rate Q U P := by
      rw [q.avg_const,show count (0 : Edges n) (outer Q U) = 0 from rfl,Nat.cast_zero]
      exact (v.prob Q U P).1
    obtain ⟨_,hh⟩ := v.choose_outcome sites h.disjoint q (fun _ => 0) (by simp)
      sub hp risk M (fun _ => 0) hs
    exact .inl (by simpa using hh)
  obtain ⟨U,hu,hbest⟩ := exists_max_image (C P) (fun U => v.value P U M) active
  obtain ⟨d,ha,hb,risk⟩ := h.offer P (sub hp) U hu
  let N := count M (outer P U)
  have current : v.regional C R M P ≤ d.draw.avg (d.score N) :=
    (v.current_bound P M hmax _ (v.measured_value h (sub hp) hu M) hbest).trans
      (v.value_le_avg ha hb M)
  choose new le offer using (d.outcome (enough U hu))
  have small (w : Draw P U) : (new w).card ≤ 1 := by
    refine le_trans (Multiset.card_le_card (le w)) ?_
    cases w <;> simp [alternate]
  have hr (Q) (hq : Q ∈ R.erase P) (Y) (hy : Y ∈ C Q) :
      d.draw.avg (fun w => (count (new w) (outer Q Y) : ℝ)) ≤ v.rate Q Y P := by
    have hq' := mem_of_mem_erase hq
    have bound := risk Q (sub hq') (mem_erase.mp hq).1 (hmax Q hq') Y hy
    exact le_trans (d.draw.avg_mono fun w => Nat.cast_le.mpr (count_le (le w) _)) bound
  obtain ⟨w,hw⟩ := v.choose_outcome sites h.disjoint d.draw new small sub hp hr M _ current
  exact .inr ⟨U,hu,d.score N w,new w,offer w,hw⟩

theorem tour (sites : Sites G W D C) (h : v.Matches G W D C c x)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 - v.total C D 0 / 7) :=
  seven_tour sites (by simp [total]) (v.advances sites h) hn hc hx hg hl

theorem combined (sites : Sites G W D C) (h : v.Matches G W D C c x)
    (z : Shore n → ℝ) (regional : ∀ P ∈ D, Earnable9 G W P (C P) c x (z P))
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 -
      ((1-δ)*((∑ P ∈ D, z P)/9) + δ*(v.total C D 0/7))) := by
  rcases le_total ((∑ P ∈ D, z P)/9) (v.total C D 0/7) with hle|hle
  · apply (v.tour sites h hn hc hx hg hl).mono
    linarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hd')]
  · apply (nine_tour sites z regional hn hc hx hg hl).mono
    linarith only [mul_le_mul_of_nonneg_left hle hd]

end Reservations.Exterior.Exchange.Potential
