import Reservations.Heads

/-!
# Applying restoration purchases in order and stopping at equality

An event tests an available directed portion against the deficit of
one row. A portion can be considered many times. Each purchase is
subtracted from its capacity at all later events, and contributes to
every test entered by that label.
-/
noncomputable section
namespace Reservations.Heads
open Finset Classical
set_option maxHeartbeats 1800000

structure Scan (T X B : Type) where
  row : T → X
  atom : T → B
  enters : X → B → Prop
  hit : ∀ t, enters (row t) (atom t)
  capacity : B → ℝ
  nn : ∀ b, 0 ≤ capacity b
  initial : X → ℝ

namespace Scan
variable {T X B : Type} [LinearOrder T] [Fintype T] (S : Scan T X B)

def before (w : T → ℝ) (t : T) (p : B → Prop) :=
  ∑ u, if u < t ∧ p (S.atom u) then w u else 0

def through (w : T → ℝ) (t : T) (p : B → Prop) :=
  ∑ u, if u ≤ t ∧ p (S.atom u) then w u else 0

def total (w : T → ℝ) (p : B → Prop) :=
  ∑ u, if p (S.atom u) then w u else 0

def rule (t : T) (prior : (u : T) → u < t → ℝ) : ℝ :=
  let spent (p : B → Prop) :=
    ∑ u, if h : u < t then (if p (S.atom u) then prior u h else 0) else 0
  max 0 (min (S.capacity (S.atom t) - spent (· = S.atom t))
    (1 - S.initial (S.row t) - spent (S.enters (S.row t))))

def buy : T → ℝ := (wellFounded_lt (α := T)).fix S.rule

theorem purchase (t : T) :
    S.buy t = max 0 (min
      (S.capacity (S.atom t) - S.before S.buy t (· = S.atom t))
      (1 - S.initial (S.row t) - S.before S.buy t (S.enters (S.row t)))) := by
  conv => lhs; unfold buy; rw [WellFounded.fix_eq]
  have h (p : B → Prop) :
      (∑ u, if _ : u < t then (if p (S.atom u) then S.buy u else 0) else 0) =
        S.before S.buy t p := by
    apply sum_congr rfl
    intro u _
    split_ifs <;> simp_all
  change max 0 (min (S.capacity (S.atom t) -
    ∑ u, if _ : u < t then (if S.atom u = S.atom t then S.buy u else 0) else 0)
      (1-S.initial (S.row t) -
    ∑ u, if _ : u < t then (if S.enters (S.row t) (S.atom u) then S.buy u else 0) else 0)) = _
  rw [h (· = S.atom t),h (S.enters (S.row t))]

theorem nonneg (t : T) : 0 ≤ S.buy t := by rw [S.purchase]; exact le_max_left _ _

theorem increment {t : T} {p : B → Prop} (hit : p (S.atom t)) :
    S.through S.buy t p = S.before S.buy t p + S.buy t := by
  have delta : S.buy t = ∑ u, if u = t then S.buy u else 0 := by simp
  unfold before through
  conv => rhs; rhs; rw [delta]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rcases lt_trichotomy u t with h|rfl|h
  · simp [h,h.le,h.ne]
  · simp [hit]
  · simp [h.not_ge,h.not_gt,h.ne']

theorem stop {t : T} (h : 0 < S.buy t) :
    S.initial (S.row t) + S.through S.buy t (S.enters (S.row t)) ≤ 1 := by
  rw [S.increment (S.hit t)]
  have hi := S.purchase t
  have pos := lt_of_lt_of_eq h hi
  rw [lt_max_iff] at pos
  rw [max_eq_right (pos.resolve_left (lt_irrefl _)).le] at hi
  have hn := hi.trans_le (min_le_right _ _)
  linarith only [hn]

theorem cap_event {t : T} (h : 0 < S.buy t) :
    S.through S.buy t (· = S.atom t) ≤ S.capacity (S.atom t) := by
  rw [S.increment (p := (· = S.atom t)) rfl]
  have hi := S.purchase t
  have pos := lt_of_lt_of_eq h hi
  rw [lt_max_iff] at pos
  rw [max_eq_right (pos.resolve_left (lt_irrefl _)).le] at hi
  have hn := hi.trans_le (min_le_left _ _)
  linarith only [hn]

theorem once (b : B) : S.total S.buy (· = b) ≤ S.capacity b := by
  let paid := univ.filter fun t => S.atom t = b ∧ 0 < S.buy t
  by_cases hn : paid.Nonempty
  · let t := paid.max' hn
    have ht := (mem_filter.mp (paid.max'_mem hn)).2
    have eq : S.total S.buy (· = b) = S.through S.buy t (· = b) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hb : S.atom u = b
      · by_cases hu : 0 < S.buy u
        · have hle : u ≤ t := le_max' paid u (mem_filter.mpr ⟨mem_univ _,hb,hu⟩)
          simp [hb,hle]
        simp [le_antisymm (le_of_not_gt hu) (S.nonneg u)]
      simp [hb]
    rw [eq,← ht.1]
    exact S.cap_event ht.2
  · apply le_trans _ (S.nn b)
    refine sum_nonpos fun t _ => ?_
    split
    · rename_i ht
      exact le_of_not_gt (fun h => hn ⟨t,mem_filter.mpr ⟨mem_univ _,ht,h⟩⟩)
    exact le_rfl

theorem upper (p : B → Prop) (t : T) :
    S.through S.buy t p ≤ S.total S.buy p := by
  refine sum_le_sum fun u _ => ?_
  by_cases h : u ≤ t
  · simp [h]
  simp [h,ite_nonneg (S.nonneg u) (le_refl 0)]

theorem alternative (t : T) :
    1 ≤ S.initial (S.row t) + S.through S.buy t (S.enters (S.row t)) ∨
    S.capacity (S.atom t) ≤ S.through S.buy t (· = S.atom t) := by
  rw [S.increment (S.hit t),S.increment (p := (· = S.atom t)) rfl]
  have hh := (le_max_right _ _).trans_eq (S.purchase t).symm
  rcases min_le_iff.mp hh with h|h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

def filled (x : X) := S.initial x + S.total S.buy (S.enters x)

theorem exhausted {x : X} (h : S.filled x < 1) {t : T} (hr : S.row t = x) :
    S.total S.buy (· = S.atom t) = S.capacity (S.atom t) := by
  subst x
  refine le_antisymm (S.once _) ?_
  rcases S.alternative t with ge|ge
  · exact (h.not_ge (ge.trans (add_le_add le_rfl (S.upper _ t)))).elim
  exact ge.trans (S.upper _ t)

variable [Fintype B]

omit [LinearOrder T] in
theorem count (w : T → ℝ) (p : B → Prop) :
    S.total w p = ∑ b, if p b then S.total w (· = b) else 0 := by
  unfold total
  simp only [ite_sum_zero]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (S.atom t)]
  · simp
  · intro b _ ne
    simp [Ne.symm ne]
  · simp

theorem enough (x : X) (list : ∀ b, S.enters x b → ∃ t, S.row t = x ∧ S.atom t = b)
    (budget : 1 ≤ S.initial x + ∑ b, if S.enters x b then S.capacity b else 0) :
    1 ≤ S.filled x := by
  by_contra! h
  apply h.not_ge
  rw [filled,S.count]
  refine budget.trans (add_le_add le_rfl (sum_le_sum fun b _ => ?_))
  by_cases hb : S.enters x b
  · obtain ⟨t,hr,ha⟩ := list b hb
    rw [ite_eq_left hb,ite_eq_left hb,← ha,S.exhausted h hr]
  simp [hb]

end Scan
end Reservations.Heads
