import Reservations.PaperCollapse

/-!
# Joint exposure of the designations at `i` and `kk`, and the exceptional slot case

Draft 8286–8326. Let `r` have top `ht i` and translates `r + v_i(b)` of top `ht kk`. The four
coin vectors that differ from `s` only at `i, kk` share the span `L₀` before `kk`. Collapse of
`r` needs both mark bits, `h_i, h_kk ∉ L₀`, and the selected point
`r + v_i(b) + v_kk(c) ∈ L₀` (`expose_oneR`). Summing over the four coin vectors bounds the
collapse by the number `cnt` of eligible points (`expose_fourR`). The four points pairwise
differ by `h_i`, `h_kk` or `z = h_i + h_kk`, so `cnt ≤ 1` when `z ∉ L₀` (`cnt_le_one`).

**Exceptional slot point** `r + v_i(b₀) + v_kk(c₀) = v_l(d₀)` with `h_l = z`, and `m = top(h_i)`:

* `l > m` (`exc_highR`): if `z ∈ L₀` the owner `l` was skipped, and all four points have top `l`.
* `l = m` (`exc_eqP`, paper rule): if `z ∈ L₀` and an eligible point is in `L₀`, then the
  exclusion `{h_m, h_i + e_m}` of `R_i` lies in `L₀`, with `e_m = v_m(true)`.
* `l < m` (`exc_lowR`): the two remaining points have top `m`. The mark bits of `i, kk` average to
  that of `z` over the fresh bit `m`. At `m` at most one designation adds them (Draft 8323–8326).

Each case gives `16 E F(r) ≤ samples`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

/-- The number of the four points `r + v_i(b) + v_kk(c)` lying in `L`. -/
def cnt (L : Submodule F A) (r : A) (i kk : J) : ℝ :=
  ind (r + D.value i true + D.value kk true ∈ L) + ind (r + D.value i true + D.value kk false ∈ L) +
  ind (r + D.value i false + D.value kk true ∈ L) + ind (r + D.value i false + D.value kk false ∈ L)

theorem LR_flip_le (x : Mask A) (s : J → Bool) (j : J) {k : ℕ} (hk : k ≤ D.ht j) :
    D.LR ok x (flip j s) k = D.LR ok x s k := by
  simp only [LR]
  rw [D.agreeR ok x (flip j s) k (x' := x) (s' := s) (fun _ _ => rfl) (fun j' hj' => by
    have hne : j' ≠ j := fun e => by subst e; omega
    simp [flip,hne])]

/-- One coin vector: collapse of `r` through `i` and `kk`. -/
theorem expose_oneR {i kk : J} (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) (x : Mask A) (s : J → Bool) :
    ind (D.FallsR ok x s r) ≤ miss (D.mark i) x * miss (D.mark kk) x *
      ind (D.mark i ∉ D.LR ok x s (D.ht kk)) * ind (D.mark kk ∉ D.LR ok x s (D.ht kk)) *
      ind (r + D.value i (s i) + D.value kk (s kk) ∈ D.LR ok x s (D.ht kk)) := by
  by_cases hF : D.FallsR ok x s r
  · obtain ⟨⟨hxi,hmi,-⟩,hmem⟩ := (D.entryR ok x s i hr).mp hF
    have hFa : D.FallsR ok x s (r + D.value i (s i)) :=
      (D.stableR ok x s (D.translate i hr (s i)) (D.bound i).le).mpr hmem
    obtain ⟨⟨hxk,hmk,-⟩,hmem2⟩ := (D.entryR ok x s kk (hrk (s i))).mp hFa
    have hmi' : D.mark i ∉ D.LR ok x s (D.ht kk) := fun h => hmi (D.LR_mono ok x s hik.le h)
    have hmk' : D.mark kk ∉ D.LR ok x s (D.ht kk) := hmk
    simp [ind,miss,hF,hxi,hxk,hmi',hmk',hmem2]
  · rw [show ind (D.FallsR ok x s r) = 0 by simp [ind,hF]]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (miss_bounds _ x).1
      (miss_bounds _ x).1) (ind_nonneg _)) (ind_nonneg _)) (ind_nonneg _)

/-- The four coin vectors differing at `i, kk` together. -/
theorem expose_fourR {i kk : J} (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) (x : Mask A) (s : J → Bool) :
    ind (D.FallsR ok x s r) + ind (D.FallsR ok x (flip i s) r) +
      ind (D.FallsR ok x (flip kk s) r) + ind (D.FallsR ok x (flip i (flip kk s)) r) ≤
    miss (D.mark i) x * miss (D.mark kk) x * ind (D.mark i ∉ D.LR ok x s (D.ht kk)) *
      ind (D.mark kk ∉ D.LR ok x s (D.ht kk)) * D.cnt (D.LR ok x s (D.ht kk)) r i kk := by
  have hne : i ≠ kk := fun e => by rw [e] at hik; exact lt_irrefl _ hik
  have L1 : D.LR ok x (flip i s) (D.ht kk) = D.LR ok x s (D.ht kk) :=
    D.LR_flip_le ok x s i hik.le
  have L2 : D.LR ok x (flip kk s) (D.ht kk) = D.LR ok x s (D.ht kk) :=
    D.LR_flip_le ok x s kk le_rfl
  have L3 : D.LR ok x (flip i (flip kk s)) (D.ht kk) = D.LR ok x s (D.ht kk) := by
    rw [D.LR_flip_le ok x _ i hik.le,L2]
  have e1 := D.expose_oneR ok hik hr hrk x s
  have e2 := D.expose_oneR ok hik hr hrk x (flip i s)
  have e3 := D.expose_oneR ok hik hr hrk x (flip kk s)
  have e4 := D.expose_oneR ok hik hr hrk x (flip i (flip kk s))
  rw [L1] at e2
  rw [L2] at e3
  rw [L3] at e4
  have f1 : (flip i s) i = !s i := by simp [flip]
  have f2 : (flip i s) kk = s kk := by simp [flip,hne.symm]
  have f3 : (flip kk s) i = s i := by simp [flip,hne]
  have f4 : (flip kk s) kk = !s kk := by simp [flip]
  have f5 : (flip i (flip kk s)) i = !s i := by simp [flip,hne]
  have f6 : (flip i (flip kk s)) kk = !s kk := by simp [flip,hne.symm]
  rw [f1,f2] at e2
  rw [f3,f4] at e3
  rw [f5,f6] at e4
  set L := D.LR ok x s (D.ht kk)
  set M := miss (D.mark i) x * miss (D.mark kk) x * ind (D.mark i ∉ L) * ind (D.mark kk ∉ L)
  have hcnt : ind (r + D.value i (s i) + D.value kk (s kk) ∈ L) +
      ind (r + D.value i (!s i) + D.value kk (s kk) ∈ L) +
      ind (r + D.value i (s i) + D.value kk (!s kk) ∈ L) +
      ind (r + D.value i (!s i) + D.value kk (!s kk) ∈ L) = D.cnt L r i kk := by
    unfold cnt
    cases hb : s i <;> cases hc : s kk <;> simp only [Bool.not_true,Bool.not_false] <;> ring
  rw [← hcnt,mul_add,mul_add,mul_add]
  linarith only [e1,e2,e3,e4]

private theorem pts_i (r a b c : A) : (r + a + c) + (r + b + c) = a + b := by
  rw [show (r + a + c) + (r + b + c) = (r + r) + (a + b) + (c + c) by abel,double_zero,
    double_zero,zero_add,add_zero]

private theorem pts_k (r a c d : A) : (r + a + c) + (r + a + d) = c + d := by
  rw [show (r + a + c) + (r + a + d) = (r + r) + (a + a) + (c + d) by abel,double_zero,
    double_zero,zero_add,zero_add]

private theorem pts_z (r a b c d : A) : (r + a + c) + (r + b + d) = (a + b) + (c + d) := by
  rw [show (r + a + c) + (r + b + d) = (r + r) + ((a + b) + (c + d)) by abel,double_zero,zero_add]

/-- Two eligible points differ by `h_i`, `h_kk` or `z`: with all three outside `L`, at most one
point is in `L`. -/
theorem cnt_le_one (L : Submodule F A) (r : A) (i kk : J) (hi : D.mark i ∉ L)
    (hk : D.mark kk ∉ L) (hz : D.mark i + D.mark kk ∉ L) : D.cnt L r i kk ≤ 1 := by
  have pi : D.value i true + D.value i false = D.mark i := D.partner i true
  have pk : D.value kk true + D.value kk false = D.mark kk := D.partner kk true
  have x13 : ¬(r + D.value i true + D.value kk true ∈ L ∧
      r + D.value i false + D.value kk true ∈ L) := fun ⟨a,b⟩ => hi (by
    have := L.add_mem a b; rwa [pts_i,pi] at this)
  have x24 : ¬(r + D.value i true + D.value kk false ∈ L ∧
      r + D.value i false + D.value kk false ∈ L) := fun ⟨a,b⟩ => hi (by
    have := L.add_mem a b; rwa [pts_i,pi] at this)
  have x12 : ¬(r + D.value i true + D.value kk true ∈ L ∧
      r + D.value i true + D.value kk false ∈ L) := fun ⟨a,b⟩ => hk (by
    have := L.add_mem a b; rwa [pts_k,pk] at this)
  have x34 : ¬(r + D.value i false + D.value kk true ∈ L ∧
      r + D.value i false + D.value kk false ∈ L) := fun ⟨a,b⟩ => hk (by
    have := L.add_mem a b; rwa [pts_k,pk] at this)
  have x14 : ¬(r + D.value i true + D.value kk true ∈ L ∧
      r + D.value i false + D.value kk false ∈ L) := fun ⟨a,b⟩ => hz (by
    have := L.add_mem a b; rwa [pts_z,pi,pk] at this)
  have x23 : ¬(r + D.value i true + D.value kk false ∈ L ∧
      r + D.value i false + D.value kk true ∈ L) := fun ⟨a,b⟩ => hz (by
    have := L.add_mem a b; rwa [pts_z,pi,add_comm (D.value kk false),pk] at this)
  unfold cnt
  by_cases h1 : r + D.value i true + D.value kk true ∈ L
  · have n2 : ¬(r + D.value i true + D.value kk false ∈ L) := fun h => x12 ⟨h1,h⟩
    have n3 : ¬(r + D.value i false + D.value kk true ∈ L) := fun h => x13 ⟨h1,h⟩
    have n4 : ¬(r + D.value i false + D.value kk false ∈ L) := fun h => x14 ⟨h1,h⟩
    simp [ind,h1,n2,n3,n4]
  · by_cases h2 : r + D.value i true + D.value kk false ∈ L
    · have n3 : ¬(r + D.value i false + D.value kk true ∈ L) := fun h => x23 ⟨h2,h⟩
      have n4 : ¬(r + D.value i false + D.value kk false ∈ L) := fun h => x24 ⟨h2,h⟩
      simp [ind,h1,h2,n3,n4]
    · by_cases h3 : r + D.value i false + D.value kk true ∈ L
      · have n4 : ¬(r + D.value i false + D.value kk false ∈ L) := fun h => x34 ⟨h3,h⟩
        simp [ind,h1,h2,h3,n4]
      · have := ind_le_one (r + D.value i false + D.value kk false ∈ L)
        simp only [ind,h1,h2,h3,↓reduceIte,zero_add] at this ⊢
        exact this

/-- If the mark of `ll` lies in the span before `kk` (above `ll`), nothing of top `ht ll`
does: the owner `ll` was skipped. -/
theorem out_of_skippedR (x : Mask A) (s : J → Bool) (ll : J) {k : ℕ} (hk : D.ht ll < k)
    (hz : D.mark ll ∈ D.LR ok x s k) {w : A} (hw : D.Top (D.ht ll) w) :
    w ∉ D.LR ok x s k := by
  intro hwm
  have hz' : D.mark ll ∈ D.LR ok x s (D.ht ll) :=
    (D.stableR ok x s (D.mark_lower ll) hk.le).mp hz
  have hw' : w ∈ D.LR ok x s (D.ht ll + 1) := (D.stableR ok x s hw.1 hk).mp hwm
  rcases (D.memR_step ok x s ll w).mp hw' with h|⟨hal,_⟩
  · exact one_ne_zero (hw.2.symm.trans (D.lowerR ok x s h _ le_rfl))
  · exact hal.2.1 hz'

/-- In the exceptional slot configuration with `z ∈ L₀`, only the two points
`v_l(d₀) + h_i` and `v_l(d₀) + h_kk` can be eligible, and they are eligible together. -/
theorem cnt_exc (x : Mask A) (s : J → Bool) {i kk ll : J} (hlk : D.ht ll < D.ht kk) {r : A}
    {b₀ c₀ d₀ : Bool} (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀)
    (hz : D.mark ll = D.mark i + D.mark kk) (hzL : D.mark ll ∈ D.LR ok x s (D.ht kk)) :
    D.cnt (D.LR ok x s (D.ht kk)) r i kk ≤
      2 * ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) := by
  set L := D.LR ok x s (D.ht kk)
  have q1 : r + D.value i (!b₀) + D.value kk c₀ = D.value ll d₀ + D.mark i := by
    calc r + D.value i (!b₀) + D.value kk c₀
        = r + D.value i (!b₀) + D.value kk c₀ + (D.value i b₀ + D.value i b₀) := by
          rw [double_zero,add_zero]
      _ = (r + D.value i b₀ + D.value kk c₀) + (D.value i b₀ + D.value i (!b₀)) := by abel
      _ = D.value ll d₀ + D.mark i := by rw [hP,D.partner]
  have q2 : r + D.value i b₀ + D.value kk (!c₀) = D.value ll d₀ + D.mark kk := by
    calc r + D.value i b₀ + D.value kk (!c₀)
        = r + D.value i b₀ + D.value kk (!c₀) + (D.value kk c₀ + D.value kk c₀) := by
          rw [double_zero,add_zero]
      _ = (r + D.value i b₀ + D.value kk c₀) + (D.value kk c₀ + D.value kk (!c₀)) := by abel
      _ = D.value ll d₀ + D.mark kk := by rw [hP,D.partner]
  have q3 : r + D.value i (!b₀) + D.value kk (!c₀) = D.value ll (!d₀) := by
    calc r + D.value i (!b₀) + D.value kk (!c₀)
        = r + D.value i (!b₀) + D.value kk (!c₀) + (D.value i b₀ + D.value i b₀)
            + (D.value kk c₀ + D.value kk c₀) := by
          rw [double_zero,double_zero,add_zero,add_zero]
      _ = (r + D.value i b₀ + D.value kk c₀) + (D.value i b₀ + D.value i (!b₀))
            + (D.value kk c₀ + D.value kk (!c₀)) := by abel
      _ = D.value ll d₀ + (D.mark i + D.mark kk) := by rw [hP,D.partner,D.partner,add_assoc]
      _ = D.value ll (!d₀) := by
          rw [← hz,← D.partner ll d₀,← add_assoc,double_zero,zero_add]
  have o1 : D.value ll d₀ ∉ L := D.out_of_skippedR ok x s ll hlk hzL (D.top ll d₀)
  have o2 : D.value ll (!d₀) ∉ L := D.out_of_skippedR ok x s ll hlk hzL (D.top ll (!d₀))
  have e2 : (D.value ll d₀ + D.mark kk ∈ L) ↔ (D.value ll d₀ + D.mark i ∈ L) := by
    have k1 : D.value ll d₀ + D.mark kk + D.mark ll = D.value ll d₀ + D.mark i := by
      rw [hz]
      calc D.value ll d₀ + D.mark kk + (D.mark i + D.mark kk)
          = D.value ll d₀ + D.mark i + (D.mark kk + D.mark kk) := by abel
        _ = D.value ll d₀ + D.mark i := by rw [double_zero,add_zero]
    have k2 : D.value ll d₀ + D.mark i + D.mark ll = D.value ll d₀ + D.mark kk := by
      rw [hz]
      calc D.value ll d₀ + D.mark i + (D.mark i + D.mark kk)
          = D.value ll d₀ + D.mark kk + (D.mark i + D.mark i) := by abel
        _ = D.value ll d₀ + D.mark kk := by rw [double_zero,add_zero]
    constructor
    · intro h
      have := L.add_mem h hzL
      rwa [k1] at this
    · intro h
      have := L.add_mem h hzL
      rwa [k2] at this
  have hc : D.cnt L r i kk = ind (r + D.value i b₀ + D.value kk c₀ ∈ L) +
      ind (r + D.value i (!b₀) + D.value kk c₀ ∈ L) +
      ind (r + D.value i b₀ + D.value kk (!c₀) ∈ L) +
      ind (r + D.value i (!b₀) + D.value kk (!c₀) ∈ L) := by
    unfold cnt
    cases b₀ <;> cases c₀ <;> simp only [Bool.not_true,Bool.not_false] <;> ring
  rw [hc,hP,q1,q2,q3,e2]
  simp only [ind,o1,o2,↓reduceIte,zero_add,add_zero]
  split_ifs <;> norm_num

variable [Fintype J]

/-- Four times the collapse mass is bounded by the eligible-point count, summed over coins. -/
theorem mass_exposeR {i kk : J} (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) (x : Mask A) :
    4 * D.massR ok x r ≤ ∑ s : J → Bool, miss (D.mark i) x * miss (D.mark kk) x *
      ind (D.mark i ∉ D.LR ok x s (D.ht kk)) * ind (D.mark kk ∉ D.LR ok x s (D.ht kk)) *
      D.cnt (D.LR ok x s (D.ht kk)) r i kk := by
  have h1 := (flipEquiv i).sum_comp (fun s => ind (D.FallsR ok x s r))
  have h2 := (flipEquiv kk).sum_comp (fun s => ind (D.FallsR ok x s r))
  have h3 := ((flipEquiv kk).trans (flipEquiv i)).sum_comp (fun s => ind (D.FallsR ok x s r))
  change (∑ s, ind (D.FallsR ok x (flip i s) r)) = _ at h1
  change (∑ s, ind (D.FallsR ok x (flip kk s) r)) = _ at h2
  change (∑ s, ind (D.FallsR ok x (flip i (flip kk s)) r)) = _ at h3
  have h4 : 4 * D.massR ok x r = ∑ s : J → Bool, (ind (D.FallsR ok x s r) +
      ind (D.FallsR ok x (flip i s) r) + ind (D.FallsR ok x (flip kk s) r) +
      ind (D.FallsR ok x (flip i (flip kk s)) r)) := by
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,h1,h2,h3,massR]
    ring
  rw [h4]
  exact sum_le_sum fun s _ => D.expose_fourR ok hik hr hrk x s

theorem mass_four_eq (i kk : J) {r : A} (x : Mask A) :
    4 * D.massR ok x r = ∑ s : J → Bool, (ind (D.FallsR ok x s r) +
      ind (D.FallsR ok x (flip i s) r) + ind (D.FallsR ok x (flip kk s) r) +
      ind (D.FallsR ok x (flip i (flip kk s)) r)) := by
  have h1 := (flipEquiv i).sum_comp (fun s => ind (D.FallsR ok x s r))
  have h2 := (flipEquiv kk).sum_comp (fun s => ind (D.FallsR ok x s r))
  have h3 := ((flipEquiv kk).trans (flipEquiv i)).sum_comp (fun s => ind (D.FallsR ok x s r))
  change (∑ s, ind (D.FallsR ok x (flip i s) r)) = _ at h1
  change (∑ s, ind (D.FallsR ok x (flip kk s) r)) = _ at h2
  change (∑ s, ind (D.FallsR ok x (flip i (flip kk s)) r)) = _ at h3
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,h1,h2,h3,massR]
  ring

/-- If the four coin vectors together collapse `r` at most `miss_i miss_kk` times, the collapse
mean is at most `1/16`. -/
theorem mass_of_four (hh : D.Distinct) (complete : D.Coordinates) {i kk : J}
    (hik : D.ht kk < D.ht i) {r : A}
    (h : ∀ x s, ind (D.FallsR ok x s r) + ind (D.FallsR ok x (flip i s) r) +
      ind (D.FallsR ok x (flip kk s) r) + ind (D.FallsR ok x (flip i (flip kk s)) r) ≤
        miss (D.mark i) x * miss (D.mark kk) x) :
    16 * D.E 0 (fun x => D.massR ok x r) ≤ samples J := by
  have he : D.E 0 (fun x => 4 * D.massR ok x r) ≤
      D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * samples J) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [D.mass_four_eq ok i kk x]
    calc ∑ s : J → Bool, (ind (D.FallsR ok x s r) + ind (D.FallsR ok x (flip i s) r) +
          ind (D.FallsR ok x (flip kk s) r) + ind (D.FallsR ok x (flip i (flip kk s)) r))
        ≤ ∑ _s : J → Bool, miss (D.mark i) x * miss (D.mark kk) x :=
          sum_le_sum fun s _ => h x s
      _ = miss (D.mark i) x * miss (D.mark kk) x * samples J := by
          rw [sum_const,card_univ,nsmul_eq_mul,samples,mul_comm]
  rw [D.E_mul,D.E_mul',D.fair_two hh complete (fun e => hik.ne (congrArg D.ht e.symm))] at he
  linarith only [he]

omit [Fintype J] in
theorem T_le (x : Mask A) (L : Submodule F A) (r : A) (i kk : J)
    (h : D.mark i ∉ L → D.mark kk ∉ L → D.cnt L r i kk ≤ 1) :
    miss (D.mark i) x * miss (D.mark kk) x * ind (D.mark i ∉ L) * ind (D.mark kk ∉ L) *
      D.cnt L r i kk ≤ miss (D.mark i) x * miss (D.mark kk) x := by
  have hm : 0 ≤ miss (D.mark i) x * miss (D.mark kk) x :=
    mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
  by_cases hi : D.mark i ∉ L
  · by_cases hk : D.mark kk ∉ L
    · rw [show ind (D.mark i ∉ L) = 1 by simp [ind,hi],
        show ind (D.mark kk ∉ L) = 1 by simp [ind,hk],mul_one,mul_one]
      exact mul_le_of_le_one_right hm (h hi hk)
    · rw [show ind (D.mark kk ∉ L) = 0 by simp [ind,hk]]
      simpa using hm
  · rw [show ind (D.mark i ∉ L) = 0 by simp [ind,hi]]
    simpa using hm

omit [Fintype J] in
theorem hlk_of (i kk ll : J) {r : A} {b₀ c₀ d₀ : Bool} (hrk : D.Top (D.ht kk) (r + D.value i b₀))
    (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀) : D.ht ll < D.ht kk :=
  D.lower_top (D.top ll d₀) (hP ▸ D.translate kk hrk c₀)

/-- Exceptional slot point, `l > m`. -/
theorem exc_highR (hh : D.Distinct) (complete : D.Coordinates) {i kk ll : J}
    (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) {b₀ c₀ d₀ : Bool}
    (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀)
    (hz : D.mark ll = D.mark i + D.mark kk) {m : ℕ} (hm : D.Top m (D.mark i))
    (hml : m < D.ht ll) :
    16 * D.E 0 (fun x => D.massR ok x r) ≤ samples J := by
  have hlk := D.hlk_of i kk ll (hrk b₀) hP
  have hbi : D.Below (D.ht ll) (D.mark i) := fun t ht => hm.1 t (by omega)
  have hQ : D.Top (D.ht ll) (D.value ll d₀ + D.mark i) := by
    constructor
    · intro t ht
      rw [map_add,(D.top ll d₀).1 t ht,hbi t (by omega),add_zero]
    · rw [map_add,(D.top ll d₀).2,hbi _ le_rfl,add_zero]
  refine D.mass_of_four ok hh complete hik (fun x s => ?_)
  refine (D.expose_fourR ok hik hr hrk x s).trans (D.T_le x _ r i kk (fun hi hk => ?_))
  by_cases hzL : D.mark ll ∈ D.LR ok x s (D.ht kk)
  · have h2 := D.cnt_exc ok x s hlk hP hz hzL
    have hQo := D.out_of_skippedR ok x s ll hlk hzL hQ
    rw [show ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) = 0 by simp [ind,hQo]] at h2
    linarith only [h2]
  · exact D.cnt_le_one _ r i kk hi hk (hz ▸ hzL)

/-- Exceptional slot point, `l = m`, with the paper's test `{h_m, h_i + e_m}` in `R_i`
(Draft 8204–8205, 8321–8322), `e_m = v_m(true)`. -/
theorem exc_eqP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    {i kk ll : J} (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) {b₀ c₀ d₀ : Bool}
    (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀)
    (hz : D.mark ll = D.mark i + D.mark kk)
    (hR : ({D.mark ll, D.mark i + D.value ll true} : Finset A) ∈ T.excl i) :
    16 * D.E 0 (fun x => D.massR (D.paperRule T) x r) ≤ samples J := by
  have hlk := D.hlk_of i kk ll (hrk b₀) hP
  have hne : i ≠ kk := fun e => by rw [e] at hik; exact lt_irrefl _ hik
  refine D.mass_of_four _ hh complete hik (fun x s => ?_)
  set L := D.LR (D.paperRule T) x s (D.ht kk)
  by_cases hbad : D.mark ll ∈ L ∧ D.value ll d₀ + D.mark i ∈ L
  · -- every coin vector is excluded by `R_i`
    have hmi : D.mark i + D.value ll true ∈ L := by
      cases d₀
      · have := L.add_mem hbad.2 hbad.1
        rwa [show D.value ll false + D.mark i + D.mark ll = D.mark i + D.value ll true by
          rw [← D.partner ll false]
          calc D.value ll false + D.mark i + (D.value ll false + D.value ll (!false))
              = D.mark i + D.value ll (!false) + (D.value ll false + D.value ll false) := by abel
            _ = D.mark i + D.value ll true := by rw [double_zero,add_zero]; rfl] at this
      · rw [add_comm]
        exact hbad.2
    have blocked : ∀ s', D.LR (D.paperRule T) x s' (D.ht kk) = L →
        ¬D.FallsR (D.paperRule T) x s' r := by
      intro s' hs' hF
      obtain ⟨⟨-,-,hrule⟩,-⟩ := (D.entryR _ x s' i hr).mp hF
      apply hrule.1 _ hR
      intro v hv
      simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl|rfl
      · exact D.LR_mono _ x s' hik.le (hs' ▸ hbad.1)
      · exact D.LR_mono _ x s' hik.le (hs' ▸ hmi)
    have L1 := D.LR_flip_le (D.paperRule T) x s i hik.le
    have L2 := D.LR_flip_le (D.paperRule T) x s kk le_rfl
    have L3 : D.LR (D.paperRule T) x (flip i (flip kk s)) (D.ht kk) = L := by
      rw [D.LR_flip_le _ x _ i hik.le,L2]
    rw [show ind (D.FallsR (D.paperRule T) x s r) = 0 by simp [ind,blocked s rfl],
      show ind (D.FallsR (D.paperRule T) x (flip i s) r) = 0 by simp [ind,blocked _ L1],
      show ind (D.FallsR (D.paperRule T) x (flip kk s) r) = 0 by simp [ind,blocked _ L2],
      show ind (D.FallsR (D.paperRule T) x (flip i (flip kk s)) r) = 0 by
        simp [ind,blocked _ L3]]
    norm_num
    exact mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
  · refine (D.expose_fourR _ hik hr hrk x s).trans (D.T_le x _ r i kk (fun hi hk => ?_))
    by_cases hzL : D.mark ll ∈ L
    · have h2 := D.cnt_exc _ x s hlk hP hz hzL
      have hQo : D.value ll d₀ + D.mark i ∉ D.LR (D.paperRule T) x s (D.ht kk) :=
        fun h => hbad ⟨hzL,h⟩
      rw [show ind (D.value ll d₀ + D.mark i ∈ D.LR (D.paperRule T) x s (D.ht kk)) = 0 by
        simp [ind,hQo]] at h2
      linarith only [h2]
    · exact D.cnt_le_one _ r i kk hi hk (hz ▸ hzL)

omit [Fintype J] in
theorem cnt_nonneg (L : Submodule F A) (r : A) (i kk : J) : 0 ≤ D.cnt L r i kk := by
  unfold cnt
  linarith only [ind_nonneg (r + D.value i true + D.value kk true ∈ L),
    ind_nonneg (r + D.value i true + D.value kk false ∈ L),
    ind_nonneg (r + D.value i false + D.value kk true ∈ L),
    ind_nonneg (r + D.value i false + D.value kk false ∈ L)]

omit [Fintype J] in
theorem T_le_cnt (x : Mask A) (L : Submodule F A) (r : A) (i kk : J) :
    miss (D.mark i) x * miss (D.mark kk) x * ind (D.mark i ∉ L) * ind (D.mark kk ∉ L) *
      D.cnt L r i kk ≤ miss (D.mark i) x * miss (D.mark kk) x * D.cnt L r i kk := by
  have hm : 0 ≤ miss (D.mark i) x * miss (D.mark kk) x :=
    mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
  have hc := D.cnt_nonneg L r i kk
  have a1 := ind_le_one (D.mark i ∉ L)
  have a2 := ind_le_one (D.mark kk ∉ L)
  have b1 := ind_nonneg (D.mark i ∉ L)
  have b2 := ind_nonneg (D.mark kk ∉ L)
  have hab : ind (D.mark i ∉ L) * ind (D.mark kk ∉ L) ≤ 1 := by nlinarith
  calc miss (D.mark i) x * miss (D.mark kk) x * ind (D.mark i ∉ L) * ind (D.mark kk ∉ L) *
        D.cnt L r i kk
      = (miss (D.mark i) x * miss (D.mark kk) x * D.cnt L r i kk) *
          (ind (D.mark i ∉ L) * ind (D.mark kk ∉ L)) := by ring
    _ ≤ (miss (D.mark i) x * miss (D.mark kk) x * D.cnt L r i kk) * 1 :=
        mul_le_mul_of_nonneg_left hab (mul_nonneg hm hc)
    _ = _ := mul_one _

omit [Fintype J] in
theorem earlier_runR_le (m k : ℕ) (hk : k ≤ m + 1) (l : ℕ) (hl : m ≤ l) (x : Mask A)
    (s : J → Bool) : D.runR ok (x + D.test l) s k = D.runR ok x s k := by
  apply D.agreeR
  · intro j hj
    rw [LinearMap.add_apply,D.mark_lower j l (by omega),add_zero]
  · exact fun _ _ => rfl

omit [Fintype J] in
/-- Two mark bits of the same fresh top `m` average to the bit of their sum. -/
theorem fair_pair_draw {m : ℕ} {a b : A} (ha : D.Top m a) (hb : D.Top m b) (hm : m < D.n)
    {f : Mask A → ℝ} (hf : D.Earlier m f) :
    D.E 0 (fun x => miss a x * miss b x * f x) = D.E 0 (fun x => miss (a + b) x * f x) / 2 := by
  have hab : D.Below m (a + b) := by
    intro t ht
    rcases ht.eq_or_lt with rfl|h
    · rw [map_add,ha.2,hb.2,double_zero]
    · rw [map_add,ha.1 t h,hb.1 t h,add_zero]
  have hpt : ∀ x, miss a x * miss b x * f x = miss a x * (miss (a + b) x * f x) := by
    intro x
    by_cases h : x a = 0
    · have e : x (a + b) = x b := by rw [map_add,h,zero_add]
      simp only [miss,e]
      ring
    · simp [miss,ind,h]
  rw [funext hpt]
  refine D.fair_draw ha hm (fun l hl x => ?_)
  rw [hf l hl x]
  congr 1
  simp only [miss,LinearMap.add_apply,hab l hl,add_zero]

/-- The bound used at `l < m`: `ind (z ∉ L) + 2 ind (z ∈ L) ind (Q ∈ L')`. -/
def gexc (x : Mask A) (s : J → Bool) (ll : J) (Q : A) (k : ℕ) : ℝ :=
  ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) +
    2 * ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) * ind (Q ∈ D.LR ok x s k)

/-- Exceptional slot point, `l < m` (Draft 8323–8326). -/
theorem exc_lowR (hh : D.Distinct) (complete : D.Coordinates) {i kk ll : J}
    (hik : D.ht kk < D.ht i) {r : A} (hr : D.Top (D.ht i) r)
    (hrk : ∀ b, D.Top (D.ht kk) (r + D.value i b)) {b₀ c₀ d₀ : Bool}
    (hP : r + D.value i b₀ + D.value kk c₀ = D.value ll d₀)
    (hz : D.mark ll = D.mark i + D.mark kk) {m : ℕ} (hm : D.Top m (D.mark i))
    (hlm : D.ht ll < m) :
    16 * D.E 0 (fun x => D.massR ok x r) ≤ samples J := by
  have hlk := D.hlk_of i kk ll (hrk b₀) hP
  have hbl : D.Below m (D.mark ll) := fun t ht => D.mark_lower ll t (by omega)
  have ekk : D.mark kk = D.mark i + D.mark ll := by
    rw [hz]
    calc D.mark kk = D.mark kk + (D.mark i + D.mark i) := by rw [double_zero,add_zero]
      _ = D.mark i + (D.mark i + D.mark kk) := by abel
  have hkk : D.Top m (D.mark kk) := by
    rw [ekk]
    constructor
    · intro t ht
      rw [map_add,hm.1 t ht,hbl t (by omega),add_zero]
    · rw [map_add,hm.2,hbl m le_rfl,add_zero]
  have hbv : D.Below m (D.value ll d₀) := fun t ht => (D.top ll d₀).1 t (by omega)
  have hQ : D.Top m (D.value ll d₀ + D.mark i) := by
    constructor
    · intro t ht
      rw [map_add,hbv t (by omega),hm.1 t ht,add_zero]
    · rw [map_add,hbv m le_rfl,hm.2,zero_add]
  have hmk : m < D.ht kk := D.lower_top hkk (D.mark_lower kk)
  have hmn : m < D.n := lt_trans hmk (D.bound kk)
  cases ho : D.owner m with
  | none =>
    refine D.mass_of_four ok hh complete hik (fun x s => ?_)
    refine (D.expose_fourR ok hik hr hrk x s).trans (D.T_le x _ r i kk (fun hi hk => ?_))
    by_cases hzL : D.mark ll ∈ D.LR ok x s (D.ht kk)
    · have h2 := D.cnt_exc ok x s hlk hP hz hzL
      have hQo : D.value ll d₀ + D.mark i ∉ D.LR ok x s (D.ht kk) := fun h =>
        D.outsideR ok x s hQ ho ((D.stableR ok x s hQ.1 (by omega)).mpr
          ((D.stableR ok x s hQ.1 (by omega)).mp h))
      rw [show ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) = 0 by
        simp [ind,hQo]] at h2
      linarith only [h2]
    · exact D.cnt_le_one _ r i kk hi hk (hz ▸ hzL)
  | some mm =>
    obtain rfl := (D.owner_eq _ _).mp ho
    -- pointwise bound by `gexc`
    have hpt : ∀ x s, ind (D.FallsR ok x s r) + ind (D.FallsR ok x (flip i s) r) +
        ind (D.FallsR ok x (flip kk s) r) + ind (D.FallsR ok x (flip i (flip kk s)) r) ≤
        miss (D.mark i) x * miss (D.mark kk) x *
          D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) := by
      intro x s
      refine (D.expose_fourR ok hik hr hrk x s).trans ?_
      have hz1 : (D.mark ll ∈ D.LR ok x s (D.ht kk)) ↔ (D.mark ll ∈ D.LR ok x s (D.ht ll)) :=
        D.stableR ok x s (D.mark_lower ll) hlk.le
      have hQ1 : (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) ↔
          (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) :=
        D.stableR ok x s hQ.1 (by omega)
      have hm0 : 0 ≤ miss (D.mark i) x * miss (D.mark kk) x :=
        mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
      by_cases hzL : D.mark ll ∈ D.LR ok x s (D.ht kk)
      · have h2 := D.cnt_exc ok x s hlk hP hz hzL
        have hzl := hz1.mp hzL
        have hg : D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) =
            2 * ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht kk)) := by
          unfold gexc
          rw [show ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) = 0 by simp [ind,hzl],
            show ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) = 1 by simp [ind,hzl],← propext hQ1]
          ring
        rw [hg]
        exact (D.T_le_cnt x _ r i kk).trans (mul_le_mul_of_nonneg_left h2 hm0)
      · have hzl : D.mark ll ∉ D.LR ok x s (D.ht ll) := fun h => hzL (hz1.mpr h)
        have hg : D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) = 1 := by
          unfold gexc
          simp [ind,hzl]
        rw [hg,mul_one]
        exact D.T_le x _ r i kk (fun hi hk => D.cnt_le_one _ r i kk hi hk (hz ▸ hzL))
    -- the coin sum of `gexc` is Earlier `m` and at most `samples`
    have hGe : D.Earlier (D.ht mm) (fun x => ∑ s : J → Bool,
        D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1)) := by
      intro l hl x
      refine sum_congr rfl fun s _ => ?_
      unfold gexc LR
      rw [D.earlier_runR_le ok (D.ht mm) (D.ht ll) (by omega) l hl x s,
        D.earlier_runR_le ok (D.ht mm) (D.ht mm + 1) le_rfl l hl x s]
    have hG : ∀ x, ∑ s : J → Bool, D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1)
        ≤ samples J := by
      intro x
      have hA : ∀ s, ind (D.mark ll ∈ D.LR ok x (flip mm s) (D.ht ll)) =
          ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) := fun s => by
        rw [D.LR_flip_le ok x s mm (by omega)]
      have hB : ∀ s, ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) +
          ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1)) ≤ 1 := fun s => by
        have e1 : (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) ↔
            D.FallsR ok x s (D.value ll d₀ + D.mark i) :=
          (D.stableR ok x s hQ.1 (by omega)).symm
        have e2 : (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1)) ↔
            D.FallsR ok x (flip mm s) (D.value ll d₀ + D.mark i) :=
          (D.stableR ok x (flip mm s) hQ.1 (by omega)).symm
        rw [propext e1,propext e2]
        exact (D.pair_capR ok x s mm hQ).trans (ind_le_one _)
      have hflip := (flipEquiv mm).sum_comp (fun s =>
        ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) *
          ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)))
      change (∑ s, ind (D.mark ll ∈ D.LR ok x (flip mm s) (D.ht ll)) *
          ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1))) = _ at hflip
      simp only [hA] at hflip
      have hsplit : ∑ s : J → Bool, D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1) =
          ∑ s : J → Bool, (ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) +
            ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) *
              (ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) +
               ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1)))) := by
        unfold gexc
        rw [sum_add_distrib,sum_add_distrib]
        congr 1
        simp only [mul_add,sum_add_distrib]
        rw [hflip]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ => ?_
        ring
      rw [hsplit]
      calc ∑ s : J → Bool, (ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) +
            ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) *
              (ind (D.value ll d₀ + D.mark i ∈ D.LR ok x s (D.ht mm + 1)) +
               ind (D.value ll d₀ + D.mark i ∈ D.LR ok x (flip mm s) (D.ht mm + 1))))
          ≤ ∑ _s : J → Bool, (1 : ℝ) := sum_le_sum fun s _ => by
            have h1 := hB s
            have h0 := ind_nonneg (D.mark ll ∈ D.LR ok x s (D.ht ll))
            have hc : ind (D.mark ll ∉ D.LR ok x s (D.ht ll)) +
                ind (D.mark ll ∈ D.LR ok x s (D.ht ll)) = 1 := by
              by_cases h : D.mark ll ∈ D.LR ok x s (D.ht ll) <;> simp [ind,h]
            nlinarith
        _ = samples J := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one,samples]
    -- expectations
    have he : D.E 0 (fun x => 4 * D.massR ok x r) ≤ D.E 0 (fun x =>
        miss (D.mark i) x * miss (D.mark kk) x * ∑ s : J → Bool,
          D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1)) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      rw [D.mass_four_eq ok i kk x,mul_sum]
      exact sum_le_sum fun s _ => hpt x s
    rw [D.E_mul,D.fair_pair_draw hm hkk hmn hGe,← hz] at he
    have he2 : D.E 0 (fun x => miss (D.mark ll) x * ∑ s : J → Bool,
        D.gexc ok x s ll (D.value ll d₀ + D.mark i) (D.ht mm + 1)) ≤
        D.E 0 (fun x => miss (D.mark ll) x * samples J) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      exact mul_le_mul_of_nonneg_left (hG x) (miss_bounds _ x).1
    rw [D.E_mul',D.miss_mean,D.fair_mark hh complete ll] at he2
    linarith only [he,he2]

/-- Lemma sig:collapse, third claim, **in full** for the paper's rule (discharges `hex` of
`unrep_sixteenthR`). It needs the test `{h_m, h_i + e_m}` of `R_i` at the marked top `m` of each
mark (Draft 8204–8205), with `e_m = v_m(true)`. -/
theorem unrep_sixteenthP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (i : J) {r : A} (hr : D.Top (D.ht i) r) (hs : D.Nonslot r) (hu : ¬D.Represented r) :
    16 * D.E 0 (fun x => D.massR (D.paperRule T) x r) ≤ samples J := by
  by_cases hex : ∀ (kk ll : J) (b c d : Bool), D.Top (D.ht kk) (r + D.value i b) →
      r + D.value i b + D.value kk c = D.value ll d → D.mark ll ≠ D.mark i + D.mark kk
  · exact D.unrep_sixteenthR _ hh complete i hr hs hu hex
  simp only [not_forall,not_not] at hex
  obtain ⟨kk,ll,b₀,c₀,d₀,hk0,hP,hz⟩ := hex
  have hne (b : Bool) : r + D.value i b ≠ 0 := D.translate_ne hs i b
  have hbl (b : Bool) : D.Below (D.ht i) (r + D.value i b) := D.translate i hr b
  have hns (b : Bool) : D.Nonslot (r + D.value i b) := by
    intro k c e
    apply hu
    have hk : D.ht k < D.ht i := D.lower_top (D.top k c) (e ▸ hbl b)
    refine ⟨i,k,b,c,hk,?_⟩
    calc r = r + D.value i b + D.value i b := by rw [add_assoc,double_zero,add_zero]
      _ = D.value k c + D.value i b := by rw [e]
      _ = D.value i b + D.value k c := add_comm _ _
  obtain ⟨m,hm⟩ := complete _ (hh.nz i)
  obtain ⟨t₁,ht₁⟩ := complete _ (hne true)
  obtain ⟨t₂,ht₂⟩ := complete _ (hne false)
  have hsum : (r + D.value i true) + (r + D.value i false) = D.mark i := by
    rw [add_add_add_comm,double_zero,zero_add]
    exact D.partner i true
  have hsum' : (r + D.value i false) + (r + D.value i true) = D.mark i := by
    rw [add_comm]; exact hsum
  by_cases hA : t₁ ≤ m ∧ t₂ ≤ m
  · have hrec : D.E 0 (fun x => 2 * D.massR (D.paperRule T) x r) ≤ D.E 0 (fun x =>
        miss (D.mark i) x * D.massR (D.paperRule T) x (r + D.value i true) +
        miss (D.mark i) x * D.massR (D.paperRule T) x (r + D.value i false)) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      rw [← mul_add]
      exact D.recurrenceR _ x i hr
    rw [D.E_mul,D.E_add] at hrec
    have c1 := D.fresh_childR (D.paperRule T) hh complete i hm (hne true) (hns true)
      (fun t ht => (D.unique_top ht ht₁) ▸ hA.1)
    have c2 := D.fresh_childR (D.paperRule T) hh complete i hm (hne false) (hns false)
      (fun t ht => (D.unique_top ht ht₂) ▸ hA.2)
    linarith only [hrec,c1,c2]
  · have heq : t₁ = t₂ := by
      by_contra hne'
      apply hA
      rcases Nat.lt_or_gt_of_ne hne' with h|h
      · have := D.unique_top (hsum ▸ D.top_add_lt ht₁ ht₂ h) hm
        exact ⟨by omega,by omega⟩
      · have := D.unique_top (hsum' ▸ D.top_add_lt ht₂ ht₁ h) hm
        exact ⟨by omega,by omega⟩
    subst heq
    have hkt : t₁ = D.ht kk := by
      cases b₀
      · exact D.unique_top ht₂ hk0
      · exact D.unique_top ht₁ hk0
    have htb : ∀ b, D.Top (D.ht kk) (r + D.value i b) := fun b => by
      cases b
      · rw [← hkt]; exact ht₂
      · rw [← hkt]; exact ht₁
    have hki : D.ht kk < D.ht i := D.lower_top (htb true) (hbl true)
    rcases lt_trichotomy m (D.ht ll) with h|h|h
    · exact D.exc_highR _ hh complete hki hr htb hP hz hm h
    · exact D.exc_eqP hh complete T hki hr htb hP hz (hR i ll (h ▸ hm))
    · exact D.exc_lowR _ hh complete hki hr htb hP hz hm h

/-- The type-0 rate `c = 1/16` (Draft 8726, 8748–8751) for the paper's rule, unconditionally
(given the `R_i` tests). -/
theorem type0_collapseP (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (hR : ∀ i mm : J, D.Top (D.ht mm) (D.mark i) →
      ({D.mark mm, D.mark i + D.value mm true} : Finset A) ∈ T.excl i)
    (j : J) (hu : ¬D.Represented (D.mark j)) :
    D.collapseR (D.paperRule T) j ≤ 1/16 := by
  obtain ⟨t,ht⟩ := complete _ (hh.nz j)
  have hS := samples_pos (J := J)
  cases ho : D.owner t with
  | none =>
    unfold collapseR lossR
    norm_num [D.massR_zero_of_unowned _ ht ho,D.E_const]
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have h16 := D.unrep_sixteenthP hh complete T hR i ht (hh.sep j) hu
    unfold collapseR lossR
    rw [D.fair_draw ht (D.bound i) (D.earlier_massR _ i ht)]
    rw [show 2 * ((D.E 0 fun x => D.massR (D.paperRule T) x (D.mark j)) / 2 / samples J) =
        (D.E 0 fun x => D.massR (D.paperRule T) x (D.mark j)) / samples J by ring,
      div_le_iff₀ hS]
    linarith only [h16]

end System
end Reservations.Selection
