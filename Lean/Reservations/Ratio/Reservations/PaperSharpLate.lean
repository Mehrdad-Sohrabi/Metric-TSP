import Reservations.PaperSharpCounts

/-!
# The 5/512 postponed-test charge in §13, away from witness tops

For a translated row whose top differs from the two witnesses,
both designation coins can be kept in the collapse bound. Their
joint avoidance probability is at most 1 − 3(I₁ + I₂)/8.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2400000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable (ok : J → Bool → Finset I → Prop) [Fintype J]

theorem high_opp_two (hh : D.Distinct) (complete : D.Coordinates) {j t so sa : J} {m : ℕ}
    (hm : D.Top m (D.mark j)) (hmt : m < D.ht t) (htj : D.ht t < D.ht j) (e bs ba : Bool) (ne : so ≠ sa)
    (hat : sa ≠ t) (hal : ∀ l, D.Top (D.ht l) (D.mark j + D.mark t) → sa ≠ l)
    (hst : so ≠ t) (hsl : ∀ l, D.Top (D.ht l) (D.mark j + D.mark t) → so ≠ l) :
    256 * D.E 0 (fun x => miss (D.mark j) x * ∑ s : J → Bool,
      ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
        D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.designPair so sa bs ba x s)) ≤
          5 * samples J := by
  have hbj : D.Below (D.ht t) (D.mark j) := fun l hl => hm.1 l (by omega)
  have hw : D.Top (D.ht t) (D.mark j + D.value t e) := by
    constructor
    · intro l hl
      rw [map_add,hbj l (by omega),(D.top t e).1 l hl,add_zero]
    · rw [map_add,hbj _ le_rfl,(D.top t e).2,zero_add]
  have hjt : j ≠ t := fun h => by rw [h] at htj; exact lt_irrefl _ htj
  have hz0 : D.mark j + D.mark t ≠ 0 :=
    fun e' => hjt (hh.inj (add_right_cancel (e'.trans (double_zero _).symm)))
  have hzb : D.Below (D.ht t) (D.mark j + D.mark t) := D.below_add hbj (D.mark_lower t)
  have hwe : D.mark j + D.value t e + D.value t e = D.mark j := by
    rw [add_assoc,double_zero,add_zero]
  have hwz : D.mark j + D.value t e + D.value t (!e) = D.mark j + D.mark t := by
    rw [add_assoc,D.partner]
  let K : Mask A → (J → Bool) → ℝ :=
    fun x s => ind (¬D.designPair so sa bs ba x s)
  have hK0 : ∀ x s, 0 ≤ K x s := fun _ _ => ind_nonneg _
  have hKind : ∀ x s, ind (¬D.designPair so sa bs ba x s) = K x s := fun _ _ => rfl
  -- pointwise in the coins
  have hs : ∀ x s, ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
      D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.designPair so sa bs ba x s) ≤
      miss (D.mark t) x * ind (s t = !e) *
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s := by
    intro x s
    rw [ind_and,hKind]
    have hK1 := hK0 x s
    by_cases h1 : D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧ D.mark j ∉ D.LR ok x s (D.ht j)
    · obtain ⟨hw1,hw2⟩ := h1
      obtain ⟨hal,hmem⟩ := (D.entryR ok x s t hw).mp (D.LR_mono ok x s (D.bound j).le hw1)
      have hst' : s t = !e := by
        by_contra hne
        have h' : s t = e := by cases h : s t <;> cases e <;> simp_all
        rw [h',hwe] at hmem
        exact hw2 (D.LR_mono ok x s htj.le hmem)
      rw [hst',hwz] at hmem
      have : ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) = 1 := by simp [ind,hw1,hw2]
      rw [this]
      simp [ind,miss,hal.1,hst',hmem]
    · rw [show ind (D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) = 0 by simp [ind,h1],zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (miss_bounds _ x).1 (ind_nonneg _))
        (ind_nonneg _)) hK1
  -- average over the designation at `t`
  have hhalf : ∀ x, ∑ s : J → Bool, ind (s t = !e) *
      (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) =
        (∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) / 2 := by
    intro x
    have hG : ∀ s, ind (D.mark j + D.mark t ∈ D.LR ok x (flip t s) (D.ht t)) * K x (flip t s) =
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s := fun s => by
      rw [D.LR_flip_le ok x s t le_rfl]
      simp only [K,designPair,flip,hst,hat,↓reduceIte]
    have hflip := (flipEquiv t).sum_comp (fun s => ind (s t = !e) *
      (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s))
    change (∑ s, ind ((flip t s) t = !e) *
      (ind (D.mark j + D.mark t ∈ D.LR ok x (flip t s) (D.ht t)) * K x (flip t s))) = _ at hflip
    have hft : ∀ s, (flip t s) t = !(s t) := fun s => by simp [flip]
    simp only [hG,hft] at hflip
    have hone : ∀ s : J → Bool, ind (s t = !e) + ind ((!s t) = !e) = 1 := fun s => by
      cases h : s t <;> cases e <;> simp [ind]
    have h2 : 2 * ∑ s : J → Bool, ind (s t = !e) *
        (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) =
        ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s := by
      rw [two_mul]
      nth_rewrite 2 [← hflip]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← add_mul,hone s,one_mul]
    linarith only [h2]
  obtain ⟨l,hl⟩ := complete _ hz0
  have hlt : l < D.ht t := D.lower_top hl hzb
  have hFz : ∀ x s, (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) ↔
      D.FallsR ok x s (D.mark j + D.mark t) := fun x s =>
    (D.stableR ok x s hzb (D.bound t).le).symm
  cases ho : D.owner l with
  | none =>
    have hzero : ∀ x, miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.designPair so sa bs ba x s) ≤ 0 := by
      intro x
      have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hs x s
      have hz : ∀ s, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) = 0 := fun s => by
        simp [ind,hFz x s,D.outsideR ok x s hl ho]
      simp only [hz,mul_zero,zero_mul,sum_const_zero] at hsum
      exact mul_nonpos_of_nonneg_of_nonpos (miss_bounds _ x).1 hsum
    have hE := D.ev_mono 0 (fun _ => fair) D.n hzero
    change D.E 0 _ ≤ D.E 0 (fun _ => (0:ℝ)) at hE
    rw [D.E_const] at hE
    linarith only [hE,samples_pos (J := J)]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hsl' : so ≠ ll := hsl ll hl
    have hal' : sa ≠ ll := hal ll hl
    have hjl : j ≠ ll := fun h => by rw [h] at htj; omega
    have htl : t ≠ ll := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hx : D.mark ll ≠ D.mark j + D.mark t := by
      intro h
      have h1 := hl.2
      rw [← h,D.mark_lower ll _ le_rfl] at h1
      exact zero_ne_one h1
    -- pair over the designation at `ll`
    have hpair : ∀ x, ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s ≤
        miss (D.mark ll) x * (samples J - 3*samples J/8 * (miss (D.mark so) x + miss (D.mark sa) x)) / 2 := by
      intro x
      have hKl : ∀ s, K x (flip ll s) = K x s := fun s => by
        simp only [K,designPair,flip,hsl',hal' ,↓reduceIte]
      have hflip := (flipEquiv ll).sum_comp (fun s =>
        ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s)
      change (∑ s, ind (D.mark j + D.mark t ∈ D.LR ok x (flip ll s) (D.ht t)) *
        K x (flip ll s)) = _ at hflip
      simp only [hKl] at hflip
      have h2 : 2 * ∑ s : J → Bool, ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s =
          ∑ s : J → Bool, (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) +
            ind (D.mark j + D.mark t ∈ D.LR ok x (flip ll s) (D.ht t))) * K x s := by
        rw [two_mul]
        nth_rewrite 2 [← hflip]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun s _ => by ring
      have h3 : ∀ s, (ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) +
          ind (D.mark j + D.mark t ∈ D.LR ok x (flip ll s) (D.ht t))) * K x s ≤
          miss (D.mark ll) x * K x s := fun s => by
        rw [propext (hFz x s),propext (hFz x (flip ll s))]
        exact mul_le_mul_of_nonneg_right (D.pair_capR ok x s ll hl) (hK0 x s)
      have h4 : ∑ s : J → Bool, K x s ≤
          samples J - 3*samples J/8 * (miss (D.mark so) x + miss (D.mark sa) x) := by
        have pt (s : J → Bool) : K x s = 1 - ind (D.designPair so sa bs ba x s) := by
          by_cases h : D.designPair so sa bs ba x s <;> simp [K,h,ind]
        rw [sum_congr rfl (fun s _ => pt s),sum_sub_distrib,sum_oneP,D.design_xor ne]
        have bound := mul_nonneg (samples_pos (J:=J)).le
          (sub_nonneg.mpr (miss_bounds (D.mark so + D.mark sa) x).2)
        linarith only [bound]
      have h5 := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => h3 s
      rw [← mul_sum] at h5
      linarith only [h2,h5,mul_le_mul_of_nonneg_left h4 (miss_bounds (D.mark ll) x).1]
    have he : D.E 0 (fun x => 256 * (miss (D.mark j) x * ∑ s : J → Bool,
        ind ((D.mark j + D.value t e ∈ D.LR ok x s (D.ht j) ∧
          D.mark j ∉ D.LR ok x s (D.ht j)) ∧ ¬D.designPair so sa bs ba x s))) ≤
        D.E 0 (fun x => 64 * samples J * (miss (D.mark j) x * miss (D.mark t) x *
          miss (D.mark ll) x) - 24 * samples J * (miss (D.mark j) x * miss (D.mark t) x *
            miss (D.mark ll) x * miss (D.mark so) x) - 24 * samples J * (miss (D.mark j) x *
              miss (D.mark t) x * miss (D.mark ll) x * miss (D.mark sa) x)) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have hsum := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => hs x s
      have hrw : ∑ s : J → Bool, miss (D.mark t) x * ind (s t = !e) *
          ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s =
          miss (D.mark t) x * ((∑ s : J → Bool,
            ind (D.mark j + D.mark t ∈ D.LR ok x s (D.ht t)) * K x s) / 2) := by
        rw [← hhalf x,mul_sum]
        exact sum_congr rfl fun s _ => by ring
      rw [hrw] at hsum
      have hp := hpair x
      have mj := (miss_bounds (D.mark j) x).1
      have mt := (miss_bounds (D.mark t) x).1
      have h3 := mul_le_mul_of_nonneg_left hsum mj
      have h4 := mul_le_mul_of_nonneg_left hp (mul_nonneg mj mt)
      linarith only [h3,h4]
    rw [D.E_mul,D.E_sub,D.E_sub,D.E_mul,D.E_mul,D.E_mul,D.fair_three hh complete hjt hjl htl hx] at he
    have hh4 := D.E_halving_three complete (D.mark_below j) (D.mark_below t) (D.mark_below ll)
      (D.mark_below so)
    have hh5 := D.E_halving_three complete (D.mark_below j) (D.mark_below t) (D.mark_below ll)
      (D.mark_below sa)
    rw [D.fair_three hh complete hjt hjl htl hx] at hh4 hh5
    have hS := samples_pos (J := J)
    linarith only [he,mul_le_mul_of_nonneg_left hh4 hS.le,mul_le_mul_of_nonneg_left hh5 hS.le]

end Reservations.Selection.System
