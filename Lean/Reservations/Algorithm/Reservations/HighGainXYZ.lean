import Reservations.PaperGainMix

/-!
# sig:gain, case `k > m`: the decomposition (sig:XYZ) (Draft 8527–8554)

Notation: a single mark `h_j = p + a` (`q : SinglePair j`), `p = value q.k q.c` at the higher owner
`q.k` (the draft's `i`), `a = value q.i q.b` at the lower owner `q.i` (the draft's `k`),
`I_i = miss (mark q.k)`, `I_k = miss (mark q.i)`.

"Let `D` indicate satisfaction of all other requirements, apart from designation and `I_i`
... Thus `D` is known before the designation at `k`. Write `X = E(D | I_i = 1)`,
`Y = E(D | I_i = 1, I_k = 0)`, `Z = E[(1 − I_i) F(a)]`. ... Thus before charges the bound is
`(2X + Y)/16 + Z`."

`hg_xyz` proves this for **any** weight `D ≥ 0` of the coins and the mask that does not see the
designation at `q.i` (`D x (flip q.i s) = D x s`) and satisfies `I_i · D · (1 − C) ≤ 1{p accepted}`
for a charge `C ≥ 0` (the postponed tests):

`gainR j ≥ (2X + Y)/16 + Z − Ch`, with `X = 2 E[I_i ΣD]/S`, `Y = 4 E[I_i (1 − I_k) ΣD]/S`,
`Z = E[(1 − I_i) massR a]/S`, `Ch = E[Σ_s I_i D C (1 − F(a))]/(2S)`.

The steps: `witness_gainR` and (sig:product) `productM` give `gainR ≥ E W` with
`W = F(p) + F(a) − 3F(p)F(a) = F(p)(1 − F(a)) + F(a)(1 − 2F(p))`; pairing the designation at `q.k`
(`slot_pairedR`, `pair_capR`, `flip_lowerR`) turns the first term into
`½ 1{accepted}(1 − F(a))` and shows the second is at least `(1 − I_i) F(a)`; pairing the
designation at `q.i` (`pair_capR` for `a`, invariance of `D`) replaces `1 − F(a)` by `1 − I_k/2`.
(`hg_point` is the pointwise form; `hg_xyz` integrates it.)
-/

noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

variable [Fintype J]

theorem hg_sum_flip (j : J) (f : (J → Bool) → ℝ) : ∑ s, f (flip j s) = ∑ s, f s :=
  (flipEquiv j).sum_comp f

/-- **(sig:XYZ), pointwise in the mask.** -/
theorem hg_point (Δ : D.DescentM) (T : PaperTests J A) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    {j : J} (q : D.SinglePair j) (Dv C : Mask A → (J → Bool) → ℝ)
    (hD0 : ∀ x s, 0 ≤ Dv x s) (hflip : ∀ x s, Dv x (flip q.i s) = Dv x s)
    (hacc : ∀ x s, miss (D.mark q.k) x * Dv x s * (1 - C x s) ≤
      ind (D.AllowedAt (D.paperRule T) x s q.k q.c)) (x : Mask A) :
    miss (D.mark q.k) x * (1 - miss (D.mark q.i) x / 2) * (∑ s, Dv x s) / 2
      - (∑ s, miss (D.mark q.k) x * Dv x s * C x s *
          (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / 2
      + (1 - miss (D.mark q.k) x) * D.massR (D.paperRule T) x (D.value q.i q.b)
    ≤ D.massR (D.paperRule T) x (D.value q.k q.c) + D.massR (D.paperRule T) x (D.value q.i q.b)
      - 3 * D.massR (D.paperRule T) x (D.mark j) := by
  set Fp : (J → Bool) → ℝ := fun s => ind (D.FallsR (D.paperRule T) x s (D.value q.k q.c))
    with hFp
  set Fa : (J → Bool) → ℝ := fun s => ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b))
    with hFa
  set Ii := miss (D.mark q.k) x with hIi
  set Ik := miss (D.mark q.i) x with hIk
  have hIi0 : 0 ≤ Ii := ind_nonneg _
  have hIi1 : Ii ≤ 1 := ind_le_one _
  have hFa0 : ∀ s, 0 ≤ Fa s := fun s => ind_nonneg _
  have hFa1 : ∀ s, Fa s ≤ 1 := fun s => ind_le_one _
  have hFp0 : ∀ s, 0 ≤ Fp s := fun s => ind_nonneg _
  -- `a` lies below `q.k`; its collapse does not see the designation at `q.k`
  have hbA : D.Below (D.ht q.k) (D.value q.i q.b) :=
    fun t ht => (D.top q.i q.b).1 t (by have := q.earlier; omega)
  have hFaflip : ∀ s, Fa (flip q.k s) = Fa s := fun s => by
    simp only [hFa, D.flip_lowerR _ x s q.k hbA]
  have hcapP : ∀ s, Fp s + Fp (flip q.k s) ≤ Ii := fun s =>
    D.pair_capR _ x s q.k (D.top q.k q.c)
  have hpair : ∀ s, Fp s + Fp (flip q.k s) = ind (D.AllowedAt (D.paperRule T) x s q.k q.c) :=
    fun s => D.slot_pairedR _ x s q.k q.c
  have hcapA : ∀ s, Fa s + Fa (flip q.i s) ≤ Ik := fun s =>
    D.pair_capR _ x s q.i (D.top q.i q.b)
  -- (sig:product): the mark collapses exactly when both slots do
  have ha : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  have hr : D.value q.k q.c + D.value q.i q.b ∈ Δ.H := ha ▸ Δ.marks j
  have hprod : D.massR (D.paperRule T) x (D.mark j) = ∑ s, Fp s * Fa s := by
    unfold massR
    refine sum_congr rfl fun s _ => ?_
    rw [ha, D.productM x s Δ T hopp q.c q.b q.earlier hr, ind_and]
  -- (a) `Σ F(a)(1 − 2F(p)) ≥ (1 − I_i) Σ F(a)`
  have h1 : 2 * ∑ s, Fa s * Fp s ≤ Ii * ∑ s, Fa s := by
    have e : 2 * ∑ s, Fa s * Fp s = ∑ s, Fa s * (Fp s + Fp (flip q.k s)) := by
      have := hg_sum_flip (J := J) q.k (fun s => Fa s * Fp s)
      simp only [hFaflip] at this
      rw [two_mul]
      nth_rewrite 2 [← this]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e, mul_sum]
    exact sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (hcapP s) (hFa0 s)
      linarith
  -- (b) `2 Σ F(p)(1 − F(a)) = Σ 1{accepted}(1 − F(a))`
  have h2 : 2 * ∑ s, Fp s * (1 - Fa s) =
      ∑ s, ind (D.AllowedAt (D.paperRule T) x s q.k q.c) * (1 - Fa s) := by
    have := hg_sum_flip (J := J) q.k (fun s => Fp s * (1 - Fa s))
    simp only [hFaflip] at this
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by rw [← hpair s]; ring
  -- (c) acceptance through `D`
  have h3 : ∑ s, Ii * Dv x s * (1 - C x s) * (1 - Fa s) ≤
      ∑ s, ind (D.AllowedAt (D.paperRule T) x s q.k q.c) * (1 - Fa s) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hacc x s) (by linarith [hFa1 s])
  -- (d) the designation at `q.i`: `2 Σ D F(a) ≤ I_k Σ D`
  have h4 : 2 * ∑ s, Dv x s * Fa s ≤ Ik * ∑ s, Dv x s := by
    have e : 2 * ∑ s, Dv x s * Fa s = ∑ s, Dv x s * (Fa s + Fa (flip q.i s)) := by
      have := hg_sum_flip (J := J) q.i (fun s => Dv x s * Fa s)
      simp only [hflip] at this
      rw [two_mul]
      nth_rewrite 2 [← this]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    rw [e, mul_sum]
    exact sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (hcapA s) (hD0 x s)
      linarith
  -- assemble
  have hsplit : ∑ s, Ii * Dv x s * (1 - C x s) * (1 - Fa s) =
      Ii * ∑ s, Dv x s - Ii * ∑ s, Dv x s * Fa s -
        ∑ s, Ii * Dv x s * C x s * (1 - Fa s) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  have hW : D.massR (D.paperRule T) x (D.value q.k q.c) +
      D.massR (D.paperRule T) x (D.value q.i q.b) - 3 * D.massR (D.paperRule T) x (D.mark j) =
      ∑ s, Fp s * (1 - Fa s) + (∑ s, Fa s - 2 * ∑ s, Fa s * Fp s) := by
    rw [hprod]
    unfold massR
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by simp only [hFp, hFa]; ring
  have hmA : D.massR (D.paperRule T) x (D.value q.i q.b) = ∑ s, Fa s := rfl
  have h4' := mul_le_mul_of_nonneg_left h4 hIi0
  rw [hW, hmA]
  nlinarith [h1, h2, h3, h4', hsplit]

/-- **(sig:XYZ)** (Draft 8533–8554): for any weight `D ≥ 0` not seeing the designation at `q.i`
with `I_i D (1 − C) ≤ 1{p accepted}`,
`(2X + Y)/16 + Z − Ch ≤ gainR j`. -/
theorem hg_xyz (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (hA : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    (Dv C : Mask A → (J → Bool) → ℝ)
    (hD0 : ∀ x s, 0 ≤ Dv x s) (hflip : ∀ x s, Dv x (flip q.i s) = Dv x s)
    (hacc : ∀ x s, miss (D.mark q.k) x * Dv x s * (1 - C x s) ≤
      ind (D.AllowedAt (D.paperRule T) x s q.k q.c)) :
    (2 * (2 * D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, Dv x s) / samples J) +
        4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, Dv x s) /
          samples J) / 16 +
      D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule T) x (D.value q.i q.b)) / samples J -
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * Dv x s * C x s *
        (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / (2 * samples J)
    ≤ D.gainR (D.paperRule T) j := by
  have hS := samples_pos (J := J)
  have ha : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  have h1 := D.witness_gainR hh complete T q.earlier ha hu hA
  -- the collapse of the mark: the fresh top bit
  have htop : D.Top (D.ht q.k) (D.mark j) := D.repr_top q.c q.b q.earlier ha
  have hkn : D.ht q.k < D.n := lt_trans q.below (D.bound j)
  have hcol : D.collapseR (D.paperRule T) j =
      D.E 0 (fun x => D.massR (D.paperRule T) x (D.mark j)) / samples J := by
    unfold collapseR lossR
    rw [D.fair_draw htop hkn (D.earlier_massR _ q.k htop)]
    ring
  -- integrate the pointwise bound
  have hint := D.ev_mono 0 (fun _ => fair) D.n
    (D.hg_point Δ T hopp q Dv C hD0 hflip hacc)
  change D.E 0 _ ≤ D.E 0 _ at hint
  rw [D.E_sub, D.E_add, D.E_add, D.E_sub, D.E_mul] at hint
  unfold pickedR at h1
  rw [hcol] at h1
  -- the left side in the stated form
  have hL1 : D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x / 2) *
      (∑ s, Dv x s) / 2) =
      (D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, Dv x s) +
        D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, Dv x s)) / 4 := by
    rw [← D.E_add, ← D.E_div]
    congr 1
    funext x
    ring
  have hL2 : D.E 0 (fun x => (∑ s, miss (D.mark q.k) x * Dv x s * C x s *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / 2) =
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * Dv x s * C x s *
        (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / 2 := D.E_div _ _ _
  rw [hL1, hL2] at hint
  set S := samples J
  set E1 := D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, Dv x s)
  set E2 := D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, Dv x s)
  set EZ := D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
    D.massR (D.paperRule T) x (D.value q.i q.b))
  set EC := D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * Dv x s * C x s *
    (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b))))
  set Ep := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c))
  set Ea := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.i q.b))
  set Eh := D.E 0 (fun x => D.massR (D.paperRule T) x (D.mark j))
  -- divide by `S`
  have key : (E1 + E2) / 4 - EC / 2 + EZ ≤ Ep + Ea - 3 * Eh := hint
  have key' := div_le_div_of_nonneg_right key hS.le
  have e : (2 * (2 * E1 / S) + 4 * E2 / S) / 16 + EZ / S - EC / (2 * S) =
      ((E1 + E2) / 4 - EC / 2 + EZ) / S := by
    field_simp
    ring
  have e2 : (Ep + Ea - 3 * Eh) / S = Ep / S + Ea / S - 3 * (Eh / S) := by
    field_simp
  rw [e]
  rw [e2] at key'
  linarith only [key', h1]

end System
end Reservations.Selection
