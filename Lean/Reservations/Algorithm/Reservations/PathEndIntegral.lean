import Reservations.PathEndMass

/-!
# Integrating the end deduction over the heights (draft lines 2607–2623)

The draft's end deduction at height `t` is `ω₂ (2q - j - 2a)₊`, where `j` counts the terminals of
the nontrivial components that are uncounted at `t`. At least that many counted ends lie in
two-terminal components, so the deduction is at most `ω₂` times the number of those ends counted
at `t`. An end `w` is counted exactly at the heights `t ≤ ū_w`, so after integration the
deduction is at most `ω₂ Σ_w ū_w`, which the end allowances pay (`end_payment`).

This file adds the corresponding layer integration: a per-height inequality with an extra
term `ω · count E v t` integrates to an extra `ω Σ_E v` (`Twins.integrate_ends`,
`Covers.direct_ends`, `Orientation.integrated_ends`), and the extra term is paid by the end
allowances (`ends_paid`).
-/
noncomputable section
namespace Reservations.Paths.Graphic
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000

variable {m : ℕ} {F H A T B S : Labels m} {h z b d : Vec m}
  {ι κ : Type*} {ℓ α β C k fee ω : ℝ}

namespace Twins
variable (g : Twins F H S B h A T)
include g

/-- `integrate` with a height-dependent extra term `ω · count E v t`: integrating over the
heights adds `ω Σ_E v`. -/
theorem integrate_ends (M : Finset ι) (u : ι → ℝ) (E : Finset κ) (v : κ → ℝ) (hl : 0 ≤ ℓ)
    (hu : ∀ i ∈ M, 0 ≤ u i ∧ u i ≤ ℓ) (hv : ∀ i ∈ E, 0 ≤ v i ∧ v i ≤ ℓ)
    (hh : ∀ e ∈ B, 0 ≤ h e ∧ h e ≤ ℓ)
    (hp : ∀ t, 0 < t → t ≤ ℓ → k*count M u t ≤
      α*rank H (above B h t)+β*rank (H ∪ S) (above B h t)+fee+ω*count E v t) :
    k*(∑ i ∈ M, u i) ≤ integrated A T B h α β + ℓ*fee + ω*(∑ i ∈ E, v i) := by
  let D := insert ℓ ((M.image u ∪ E.image v) ∪ B.image h)
  have hd t (ht : t ∈ D) : 0 ≤ t ∧ t ≤ ℓ := by
    rcases mem_insert.mp ht with rfl|ht
    · exact ⟨hl,le_rfl⟩
    rcases mem_union.mp ht with he|he
    · rcases mem_union.mp he with he|he
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact hu _ hi
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact hv _ hi
    obtain ⟨e,he₁,rfl⟩ := mem_image.mp he
    exact hh _ he₁
  obtain ⟨w,hw,hzero,hall,hs⟩ := levels hl D (mem_insert_self _ _) hd
  have h₁ := layer_count (E := M) (u := u) hs (fun _ hi =>
    mem_insert_of_mem (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image_of_mem _ hi))))))
  have h₃ := layer_count (E := E) (u := v) hs (fun _ hi =>
    mem_insert_of_mem (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem _ hi))))))
  have hin e (he : e ∈ B) : h e ∈ D :=
    mem_insert_of_mem (mem_union.mpr (.inr (mem_image_of_mem _ he)))
  have h₂ (P : Labels m) := layer_count (E := P ∩ B) (u := h) hs
    (fun _ he => hin _ (mem_inter.mp he).2)
  rw [integrated,← h₁,← h₂ A,← h₂ T,← h₃,← hall]
  rw [sum_mul,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  rcases le_or_gt t 0 with he|he
  · simp [hzero _ ht he]
  have hb := hp t he (hd t ht).2
  rw [← g.rank_B,← g.rank_S] at hb
  change k*count M u t ≤ α*count (A ∩ B) h t+β*count (T ∩ B) h t+fee+ω*count E v t at hb
  linear_combination mul_le_mul_of_nonneg_left hb (hw _ ht)

end Twins

/-- `Covers.direct` with the extra term `ω · count E v t`. -/
theorem Covers.direct_ends (ht : Covers T F H z) (g : Setting F H S B) (h : Vec m)
    (M : Finset ι) (u : ι → ℝ) (E : Finset κ) (v : κ → ℝ) (hl : 0 ≤ ℓ)
    (hu : ∀ i ∈ M, 0 ≤ u i ∧ u i ≤ ℓ) (hv : ∀ i ∈ E, 0 ≤ v i ∧ v i ≤ ℓ)
    (hh : ∀ e ∈ B, 0 ≤ h e ∧ h e ≤ ℓ)
    (hb : 0 ≤ β) (hz : ∀ e ∈ F, 0 ≤ z e) (he : ∀ e ∈ B, 0 ≤ b e)
    (hd : ∀ e ∈ S, d e ≤ z e) (hc : ∀ e ∈ S, d e ≤ C)
    (hm : ∀ e ∈ B, charge α β C (h e) ≤ z e+b e)
    (hp : ∀ t, 0 < t → t ≤ ℓ → k*count M u t ≤
      α*rank H (above B h t)+β*rank (H ∪ S) (above B h t)+fee+ω*count E v t) :
    k*(∑ i ∈ M, u i)+(∑ e ∈ S, d e) ≤
      (∑ e ∈ T \ H, z e)+(∑ e ∈ B, b e)+ℓ*fee+ω*(∑ i ∈ E, v i) := by
  obtain ⟨A,U,tw⟩ := g.twins h
  have hi := tw.integrate_ends M u E v hl hu hv hh hp
  have hs := tw.supply hb hz he hd hc hm
  have ht' := ht.best A tw.first.toForest tw.first_sub
  linarith only [hi,hs,ht']

end Reservations.Paths.Graphic

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Direct Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {J : Finset (Piece n)}
  {H S T : Labels q.final.card} {i w : Piece n}

variable {q} in
/-- `Orientation.integrated` with a height-dependent saving at a set `E` of marked ends: a
per-height bound with the extra term `ω · count E height t` integrates to the extra
`ω Σ_{w ∈ E} ū_w`. -/
theorem Orientation.integrated_ends (o : q.Orientation H J)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ht : Covers T (q.blockEdges J) H q.cap)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (fee ω : ℝ) (E : Finset (Piece n))
    (hp : ∀ u : ℝ, 0 < u → u ≤ Column.ell → 1.25*count (q.marked J) (q.height J) u ≤
      0.832*rank H (Paths.Graphic.above (q.directEdges H J) o.price u) +
      (second:ℝ)*rank (H ∪ S) (Paths.Graphic.above (q.directEdges H J) o.price u)+fee +
      ω*count E (q.height J) u) :
    1.25*(∑ U ∈ q.marked J, q.height J U)+(∑ e ∈ S, debt e) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J + (Column.ell:ℝ)*fee +
        ω*(∑ U ∈ E, q.height J U) := by
  have hi := ht.direct_ends g o.price (q.marked J) (q.height J) E (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj i) (fun i _ => q.height_range hx hq hj i)
    (fun e _ => q.height_range hx hq hj (o.fromMark e))
    beta_nn (fun e _ => q.cap_nn hx e) (fun e he => o.bonus_nn hx hq hj he) hs hc
    (fun e he => o.paid hx hq hj he) hp
  linarith [o.total hx hq hj]

/-- The end allowances pay the integrated end deduction: if every end `w ∈ E` is a mark that is
not an isolate, with an ordinary usable neighbour `first w` (the first ordinary vertex of its
string), then `0.038 Σ_E ū_w ≤ Σ_E 0.131(2ℓ_{first w} + e_w)/4` and
`0.065 Σ_E ū_w ≤ Σ_E 0.056(2ℓ_{first w} + e_w)`. -/
theorem ends_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (E : Finset (Piece n)) (first : Piece n → Piece n)
    (hE : ∀ w ∈ E, w ∈ q.marked J ∧ ¬ q.isolate J w ∧
      first w ∈ usable R.graph J w ∧ first w ∈ q.ordinary) :
    0.038*(∑ w ∈ E, q.height J w) ≤
        ∑ w ∈ E, 0.131*(2*q.loss (first w) + (cutSum x w - 2))/4 ∧
      0.065*(∑ w ∈ E, q.height J w) ≤
        ∑ w ∈ E, 0.056*(2*q.loss (first w) + (cutSum x w - 2)) := by
  rw [mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun w hw => ?_
    obtain ⟨h1,h2,h3,h4⟩ := hE w hw
    exact (q.end_payment hx hq hj h1 h2 h3 h4).1
  · refine sum_le_sum fun w hw => ?_
    obtain ⟨h1,h2,h3,h4⟩ := hE w hw
    exact (q.end_payment hx hq hj h1 h2 h3 h4).2

end Reservations.Bands.Region.Schedule
