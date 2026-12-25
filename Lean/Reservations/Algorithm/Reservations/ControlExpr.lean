import Reservations.Packed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Interval arithmetic for the regional expressions

All regular intervals use the paper's left-open convention. The
strict comparisons at 0.50, 0.70 and 0.86 also receive a separate
one-point test. This allows overlapping or redundant intervals.
-/
noncomputable section
namespace Reservations.Exterior.Controls
open Packed
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048

def scale : ℕ := 576934717949700000000000000000000

theorem scale_pos : 0 < scale := by decide +kernel

structure Cell where
  lo : ℕ
  hi : ℕ

def Cell.arg (q : Cell) : Packed := interval q.lo q.hi scale

def special (j : ℕ) := (j = 500 ∨ j = 700 ∨ j = 860)

def OpenPoint (b : ℝ) := ∀ j : ℕ, special j → b ≠ (j:ℝ)/1000

def Cell.Covers (q : Cell) (b : ℝ) : Prop :=
  ((q.lo:ℝ) < scale*b ∧ scale*b ≤ q.hi ∧ OpenPoint b) ∨
    ((q.lo:ℝ) = scale*b ∧ scale*b = q.hi)

structure Cell.Valid (q : Cell) (b t : ℝ) : Prop where
  covers : q.Covers b
  nonneg : 0 ≤ t
  at_b : ((q.hi:ℝ)+q.lo*t)/(scale*(1+t)) = b

theorem Cell.exists_valid {q : Cell} {b : ℝ} (h : q.Covers b) : ∃ t, q.Valid b t := by
  have dp : (0:ℝ) < scale := by exact_mod_cast scale_pos
  rcases h with a|a
  · let t := ((q.hi:ℝ)-scale*b)/(scale*b-q.lo)
    have le : 0 ≤ t := div_nonneg (sub_nonneg.mpr a.2.1) (sub_nonneg.mpr a.1.le)
    refine ⟨t,.inl a,le,?_⟩
    rw [div_eq_iff (by positivity)]
    have ht : t*(scale*b-q.lo) = (q.hi:ℝ)-scale*b := div_mul_cancel₀ _ (sub_pos.mpr a.1).ne'
    linarith only [ht]
  · refine ⟨0,.inr a,le_rfl,?_⟩
    rw [mul_zero,add_zero,add_zero,mul_one,div_eq_iff dp.ne']
    linarith only [a.2]

theorem Cell.bounds {q : Cell} {b : ℝ} (h : q.Covers b) :
    (q.lo:ℝ) ≤ scale*b ∧ scale*b ≤ q.hi :=
  h.elim (fun a => ⟨a.1.le,a.2.1⟩) (fun a => ⟨a.1.le,a.2.le⟩)

def invalid : Packed := ⟨0,0,0,0,0,false⟩

structure Expr where
  val : ℝ → ℝ
  run : Cell → Packed
  cert : ∀ {q : Cell} {b t : ℝ}, q.Valid b t → Encodes t (run q) (val b)

namespace Expr

def arg : Expr := ⟨id,Cell.arg,fun h =>
  h.at_b ▸ interval_spec h.nonneg⟩

def const (a d : ℕ) : Expr := ⟨fun _ => (a:ℝ)/d,fun _ => frac a d,fun _ => frac_spec _ _ _⟩

instance (n : ℕ) : OfNat Expr n := ⟨const n 1⟩
instance : Add Expr := ⟨fun x y => ⟨fun b => x.val b + y.val b,
  fun q => x.run q+y.run q, fun h => (x.cert h).plus (y.cert h)⟩⟩
instance : Mul Expr := ⟨fun x y => ⟨fun b => x.val b * y.val b,
  fun q => x.run q*y.run q, fun h => (x.cert h).times (y.cert h)⟩⟩
instance : Neg Expr := ⟨fun x => ⟨fun b => -x.val b,
  fun q => -(x.run q),fun h => (x.cert h).opp⟩⟩
instance : Sub Expr := ⟨fun x y => ⟨fun b => x.val b - y.val b,
  fun q => x.run q-y.run q,fun h => (x.cert h).sub (y.cert h)⟩⟩

def pos (x : Expr) : Expr :=
  ⟨fun b => max 0 (x.val b),fun q => (x.run q).absPos,
    fun h => (x.cert h).absPos h.nonneg⟩

theorem upper {q : Cell} {b : ℝ} (h : q.Covers b) {j : ℕ}
    (a : q.hi*1000 ≤ scale*j) : b ≤ (j:ℝ)/1000 := by
  have p : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have aa : (q.hi:ℝ)*1000 ≤ (scale:ℝ)*j := by exact_mod_cast a
  apply le_of_mul_le_mul_left _ p
  linarith only [aa,(Cell.bounds h).2]

theorem higher {q : Cell} {b : ℝ} (h : q.Covers b) {j : ℕ}
    (a : scale*j ≤ q.lo*1000) (c : ¬q.hi*1000 ≤ scale*j) : (j:ℝ)/1000 < b := by
  have p : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have aa : (scale:ℝ)*j ≤ (q.lo:ℝ)*1000 := by exact_mod_cast a
  have cc : (scale:ℝ)*j < (q.hi:ℝ)*1000 := by exact_mod_cast lt_of_not_ge c
  apply lt_of_mul_lt_mul_left _ p.le
  rcases h with h|h
  · linarith only [aa,h.1]
  · linarith only [cc,h.2]

def byUpper (j : ℕ) (x y : Expr) : Expr where
  val b := if b ≤ (j:ℝ)/1000 then x.val b else y.val b
  run q := if q.hi*1000 ≤ scale*j then x.run q else
    if scale*j ≤ q.lo*1000 then y.run q else invalid
  cert := by
    intro q b t h
    split
    · rename_i a
      rw [ite_eq_left (upper h.covers a)]
      exact x.cert h
    · rename_i a
      split
      · rename_i k
        rw [ite_eq_right (not_le_of_gt (higher h.covers k a))]
        exact y.cert h
      · intro n; contradiction

def byStrict (j : ℕ) (hj : special j) (x y : Expr) : Expr where
  val b := if b < (j:ℝ)/1000 then x.val b else y.val b
  run q := if scale*j ≤ q.lo*1000 then y.run q else
    if q.hi*1000 ≤ scale*j then x.run q else invalid
  cert := by
    intro q b t h
    have p : (0:ℝ) < scale := by exact_mod_cast scale_pos
    split
    · rename_i a
      have aa : (scale:ℝ)*j ≤ (q.lo:ℝ)*1000 := by exact_mod_cast a
      have hh : (j:ℝ)/1000 ≤ b := by
        apply le_of_mul_le_mul_left _ p
        linarith only [aa,(Cell.bounds h.covers).1]
      rw [ite_eq_right (not_lt_of_ge hh)]
      exact y.cert h
    · rename_i a
      split
      · rename_i k
        have hh : b < (j:ℝ)/1000 := by
          apply lt_of_le_of_ne (upper h.covers k)
          rcases h.covers with h|h
          · exact h.2.2 j hj
          have aa : (q.lo:ℝ)*1000 < (scale:ℝ)*j := by exact_mod_cast lt_of_not_ge a
          intro e
          linarith only [h.1,aa,congrArg ((scale:ℝ)*·) e]
        rw [ite_eq_left hh]
        exact x.cert h
      · intro n; contradiction

theorem sound {x : Expr} {q : Cell} {b : ℝ} (a : q.Covers b) (h : (x.run q).passes = true) :
    0 ≤ x.val b := by
  obtain ⟨_,t⟩ := Cell.exists_valid a
  exact (x.cert t).sound t.nonneg h

end Expr
end Reservations.Exterior.Controls

namespace Reservations.Exterior.Controls
open Expr
set_option maxHeartbeats 700000

def allCells (f : Cell → Bool) (lo : ℕ) : List ℕ → Bool
  | [] => decide (scale ≤ lo)
  | h::l => f ⟨lo,h⟩ && allCells f h l

theorem allCells_spec {f : Cell → Bool} {l : List ℕ} {lo : ℕ}
    (h : allCells f lo l = true) {b : ℝ} (a : (lo:ℝ) < scale*b)
    (c : b ≤ 1) (op : OpenPoint b) : ∃ q : Cell, q.Covers b ∧ f q = true := by
  induction l generalizing lo with
  | nil =>
    rw [allCells,decide_eq_true_eq] at h
    have h' : (scale:ℝ) ≤ lo := by exact_mod_cast h
    linarith only [a,h',mul_le_mul_of_nonneg_left c (Nat.cast_nonneg scale : (0:ℝ) ≤ scale)]
  | cons k l ih =>
    rw [allCells,Bool.and_eq_true] at h
    by_cases t : scale*b ≤ k
    · exact ⟨⟨lo,k⟩,.inl ⟨a,t,op⟩,h.1⟩
    · exact ih h.2 (lt_of_not_ge t)

def point (j : ℕ) : Cell := ⟨scale/1000*j,scale/1000*j⟩
def grid (l : List ℕ) (f : Cell → Bool) :=
  allCells f 0 l && f (point 500) && f (point 700) && f (point 860)

theorem point_spec (j : ℕ) : (point j).Covers ((j:ℝ)/1000) := by
  have hh : ((scale/1000:ℕ):ℝ)*1000 = scale := by norm_num [scale]
  have h : (((scale/1000*j:ℕ)):ℝ) = (scale:ℝ)*(j/1000) := by
    rw [Nat.cast_mul]
    linarith only [congrArg (· * (j:ℝ)) hh]
  exact .inr ⟨h,h.symm⟩

theorem grid_spec {f : Cell → Bool} {l : List ℕ} {b : ℝ}
    (h : grid l f = true) (a : 0 < b) (c : b ≤ 1) :
    ∃ q : Cell, q.Covers b ∧ f q = true := by
  simp only [grid,Bool.and_eq_true] at h
  by_cases op : OpenPoint b
  · have h0 : (0:ℝ) < scale := by exact_mod_cast scale_pos
    exact allCells_spec h.1.1.1 (by simpa using mul_pos h0 a) c op
  unfold OpenPoint at op
  push Not at op
  obtain ⟨j,k,rfl⟩ := op
  rcases k with rfl|rfl|rfl
  · exact ⟨_,point_spec _,h.1.1.2⟩
  · exact ⟨_,point_spec _,h.1.2⟩
  · exact ⟨_,point_spec _,h.2⟩

end Reservations.Exterior.Controls
