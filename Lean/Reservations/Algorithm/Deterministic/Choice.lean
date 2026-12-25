module

public import Deterministic.Rounding
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

/-!
## Selecting the cheapest completed tour

The edge lists may come from different construction procedures. They are
shortcutted first. We add the tour in city order to handle zero-cost inputs
and compare the completed tours in the unmodified costs. Ties are resolved
by the stable insertion order.
-/

@[expose] public section

namespace Reservations
open MetricTSP

abbrev Menu := List Edges
abbrev Generator := List ℕ × List ℚ → Menu

def lookup (p : List ℕ) (e : ℕ × ℕ) : ℕ :=
  p.getD (1 + e.1 * p.headD 0 + e.2) 0

def price (p t : List ℕ) : ℕ :=
  ((t.zip (t.drop 1 ++ t.take 1)).map (lookup p)).sum

def choose (p : List ℕ) (ts : List (List ℕ)) : List ℕ :=
  (ts.insertionSort (fun a b => price p a ≤ price p b)).headD []

def baseline (p : List ℕ) : List ℕ := List.range (min p.length (p.headD 0))

def options (p : List ℕ) (m : Menu) : List (List ℕ) :=
  baseline p :: m.map (eulerShortcut (p.headD 0))

def best (p : List ℕ) (m : Menu) : List ℕ := choose p (options p m)

/-- The selector is stable on equal prices. This proof needs only minimality. -/
theorem choose_min (p : List ℕ) (ts : List (List ℕ)) (hne : ts ≠ []) :
    choose p ts ∈ ts ∧ ∀ t ∈ ts, price p (choose p ts) ≤ price p t := by
  let r := fun a b => price p a ≤ price p b
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans (List ℕ) r := ⟨fun _ _ _ => le_trans⟩
  have hp := List.perm_insertionSort r ts
  have hs := List.pairwise_insertionSort r ts
  change (ts.insertionSort r).headD [] ∈ ts ∧
    ∀ t ∈ ts, price p ((ts.insertionSort r).headD []) ≤ price p t
  cases he : ts.insertionSort r with
  | nil =>
    rw [he] at hp
    exact (hne hp.symm.eq_nil).elim
  | cons x xs =>
    rw [he] at hp hs
    refine ⟨hp.mem_iff.mp (List.mem_cons_self ..), ?_⟩
    intro t ht
    rcases List.mem_cons.mp (hp.mem_iff.mpr ht) with rfl | hm
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 t hm

theorem price_correct {n : ℕ} {c : Fin n → Fin n → ℕ}
    (hentry : ∀ u v : Fin n, (instanceList c).getD (1 + u.val * n + v.val) 0 = c u v)
    {t : List ℕ} (ht : IsTour n t) :
    price (instanceList c) t = tourCost c t := by
  have hrot : t.drop 1 ++ t.take 1 = t.rotate 1 := by
    cases t with
    | nil => rfl
    | cons _ _ => exact (List.rotate_eq_drop_append_take (by simp)).symm
  unfold price tourCost
  rw [hrot]
  apply congrArg List.sum
  refine List.map_congr_left ?_
  rintro ⟨i, j⟩ he
  obtain ⟨hi, hj⟩ := List.of_mem_zip he
  have hi' := ht.mem_lt hi
  have hj' := ht.mem_lt (List.mem_rotate.mp hj)
  rw [MetricTSP.dist, dite_eq_left ⟨hi', hj'⟩]
  exact hentry ⟨i, hi'⟩ ⟨j, hj'⟩

def Valid (n : ℕ) (m : Menu) : Prop :=
  ∀ edges ∈ m, ∃ M : Multiset (Sym2 (Fin n)), Repaired edges M

theorem best_spec {n : ℕ} (hn : 3 ≤ n) (c : Fin n → Fin n → ℕ) (hc : IsMetric c)
    (hentry : ∀ u v : Fin n, (instanceList c).getD (1 + u.val * n + v.val) 0 = c u v)
    (hlen : n ≤ (instanceList c).length) {m : Menu} (hv : Valid n m) :
    IsTour n (best (instanceList c) m) ∧
    ∀ t ∈ options (instanceList c) m, tourCost c (best (instanceList c) m) ≤ tourCost c t := by
  have ha : ∀ t ∈ options (instanceList c) m, IsTour n t := by
    intro t ht
    rcases List.mem_cons.mp ht with he | hm
    · rw [he]
      change (List.range (min (instanceList c).length n)).Perm (List.range n)
      rw [Nat.min_eq_right hlen]
    · obtain ⟨edges, he, rfl⟩ := List.mem_map.mp hm
      obtain ⟨M, hr⟩ := hv edges he
      exact (shortcut_repaired (by omega : 2 ≤ n) hc hr).1
  obtain ⟨hb, hmin⟩ := choose_min (instanceList c) (options (instanceList c) m)
    (List.cons_ne_nil _ _)
  refine ⟨ha _ hb, fun t ht => ?_⟩
  have hh := hmin t ht
  rw [price_correct hentry (ha _ hb), price_correct hentry (ha t ht)] at hh
  exact hh

/-- A zero-cost LP solution forces zero cost on every edge in a pseudometric. -/
theorem zero_metric {n : ℕ} {d : Sym2 (Fin n) → ℝ} (hd : IsMetricCost d)
    {x : Sym2 (Fin n) → ℝ} (hx : IsHeldKarpFeasible x) (hzero : lpCost d x = 0)
    {i j : Fin n} (hii : d s(i,i) = 0) : d s(i,j) = 0 := by
  classical
  by_contra hne
  let S := Finset.univ.filter fun u => d s(i,u) = 0
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii⟩
  have hs : S ≠ Finset.univ := by
    intro he
    have hj : j ∈ S := he.symm ▸ Finset.mem_univ j
    exact hne (Finset.mem_filter.mp hj).2
  have hcut := hx.2.1 S ⟨i, hi⟩ hs
  have hxs : ∀ e ∈ completeEdges (Fin n), x e * d e = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_nonneg (hx.2.2.1 e) (hd.1 e))).mp hzero
  have hcross : ∀ u v, u ∈ S → v ∉ S → 0 < d s(u,v) := by
    intro u v hu hv
    apply lt_of_le_of_ne (hd.1 _)
    intro h
    have htri := hd.2 i u v
    rw [(Finset.mem_filter.mp hu).2, ← h, zero_add] at htri
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm htri (hd.1 _)⟩)
  have he : ∑ e ∈ cut (completeEdges (Fin n)) S, x e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hm, h⟩ := mem_cut.mp he
      apply (mul_eq_zero.mp (hxs _ hm)).resolve_right
      rcases h with h | h
      · exact (hcross u v h.1 h.2).ne'
      · rw [Sym2.eq_swap]
        exact (hcross v u h.1 h.2).ne'
  rw [he] at hcut
  norm_num at hcut

/-- The sufficient condition for a menu. An empty menu is allowed at zero
LP cost. At positive cost it suffices for one of the repairs to be cheap. -/
def GoodMenu {n : ℕ} (c : Fin n → Fin n → ℕ) (x : Sym2 (Fin n) → ℝ) (m : Menu) : Prop :=
  Valid n m ∧ (0 < lpCost (symCost c) x →
    ∃ edges ∈ m, ∃ M : Multiset (Sym2 (Fin n)), Repaired edges M ∧
      (M.map (symCost c)).sum ≤ margin * lpCost (symCost c) x)

theorem best_bound {n : ℕ} (hn : 3 ≤ n) (c : Fin n → Fin n → ℕ) (hc : IsMetric c)
    (hentry : ∀ u v : Fin n, (instanceList c).getD (1 + u.val * n + v.val) 0 = c u v)
    (hlen : n ≤ (instanceList c).length)
    {x : Sym2 (Fin n) → ℝ} (hx : IsHeldKarpFeasible x)
    {m : Menu} (hm : GoodMenu c x m) :
    IsTour n (best (instanceList c) m) ∧
    (tourCost c (best (instanceList c) m) : ℝ) ≤ margin * lpCost (symCost c) x := by
  obtain ⟨ht, hchoice⟩ := best_spec hn c hc hentry hlen hm.1
  refine ⟨ht, ?_⟩
  have hp : 0 ≤ lpCost (symCost c) x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hx.2.2.1 e) (symCost_nonneg _ _)
  rcases hp.eq_or_lt with hz | hpos
  · rw [← sum_symCost_cycleEdges_tourEquiv hn hc.1 ht, ← hz, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun e _ => ?_)
    induction e using Sym2.ind with
    | _ i j => exact zero_metric (isMetricCost_symCost hc) hx hz.symm (symCost_diag c i)
  · obtain ⟨edges, he, M, hr, hb⟩ := hm.2 hpos
    have hmenu : eulerShortcut n edges ∈ options (instanceList c) m :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨edges, he, rfl⟩)
    exact (Nat.cast_le.mpr (hchoice _ hmenu)).trans
      ((shortcut_repaired (by omega : 2 ≤ n) hc hr).2.trans hb)

end Reservations
