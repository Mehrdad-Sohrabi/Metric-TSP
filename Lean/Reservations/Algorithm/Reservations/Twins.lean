import TSPGap.Split
import RecursiveTSP.Pricing

/-!
# Splitting and identifying a root vertex

This file implements the opening reduction of Section 7 on the undirected
Held–Karp relaxation. It uses the split maps and cost identity in Troy Lee's
TSPGap.Split. It uses the multigraph model and Euler shortcut result in
RecursiveTSP.Pricing.

For Section 8 this file constructs the scaled directed extras, books the
surviving primary portions, completes each direction with an admissible
label and proves the corresponding price and coverage statements.
A separate counting argument proves laminarity of deficient shores and
the two chain budgets used in the third special-wall rule.

A new vertex is added as the last element of Fin (n + 1). The distinguished
edge carries one unit at zero cost. The two copies of every other incident
edge each carry half its original mass. Non-incident edges are unchanged.

All statements allow arbitrary nonnegative diagonal entries in the input.
The diagonal costs are normalized to zero before pulling back the metric,
since the two copies of the root merge to the same old vertex.
-/

noncomputable section
namespace Reservations.Twins
open Finset TSPGap RecursiveTSP.Pricing

variable {n : ℕ}
abbrev Labels (n : ℕ) := Sym2 (Fin n) → ℝ

/-- Set the cost of a loop to zero. -/
def normalized (c : Labels n) : Labels n := fun e => if e.IsDiag then 0 else c e

@[simp] theorem normalized_diag (c : Labels n) (v : Fin n) : normalized c s(v,v) = 0 := by
  simp [normalized]

theorem normalized_off (c : Labels n) {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) :
    normalized c e = c e := by simp [normalized, he]

theorem normalized_nonneg {c : Labels n} (hc : IsMetric c) (e : Sym2 (Fin n)) :
    0 ≤ normalized c e := by
  unfold normalized
  split
  · exact le_rfl
  · exact hc.nonneg e

theorem normalized_metric {c : Labels n} (hc : IsMetric c) : IsMetric (normalized c) := by
  refine ⟨normalized_nonneg hc, fun u v w => ?_⟩
  by_cases he : u = w
  · subst w
    rw [normalized_diag]
    exact add_nonneg (normalized_nonneg hc _) (normalized_nonneg hc _)
  by_cases huv : u = v
  · subst v
    rw [normalized_diag, zero_add]
  by_cases hvw : v = w
  · subst w
    rw [normalized_diag, add_zero]
  simpa [normalized, Sym2.mk_isDiag_iff, huv, hvw, he] using hc.triangle u v w

theorem normalized_cost (c x : Labels n) : lpCost (normalized c) x = lpCost c x := by
  apply sum_congr rfl
  intro e he
  rw [normalized_off c (mem_filter.mp he).2]

def twinCost (c : Labels n) (r : Fin n) : Labels (n+1) := splitCost (normalized c) r

theorem twin_metric {c : Labels n} (hc : IsMetric c) (r : Fin n) : IsMetric (twinCost c r) :=
  isMetric_splitCost (normalized_metric hc) r

theorem twin_cost (c x : Labels n) (r : Fin n) :
    lpCost (twinCost c r) (splitPoint x r) = lpCost c x :=
  (lpCost_splitCost (normalized_diag c) r).trans (normalized_cost c x)

theorem twin_link (c x : Labels n) (r : Fin n) :
    splitPoint x r s(r.castSucc, Fin.last n) = 1 ∧
    twinCost c r s(r.castSucc, Fin.last n) = 0 :=
  ⟨splitPoint_root x r, splitCost_root r (normalized_diag c r)⟩

theorem incident (c x : Labels n) (r v : Fin n) (hv : v ≠ r) :
    splitPoint x r s(v.castSucc,r.castSucc) = x s(v,r)/2 ∧
    splitPoint x r s(v.castSucc,Fin.last n) = x s(v,r)/2 ∧
    twinCost c r s(v.castSucc,r.castSucc) = c s(v,r) ∧
    twinCost c r s(v.castSucc,Fin.last n) = c s(v,r) := by
  rw [splitPoint_castSucc_castSucc x r v r hv, splitPoint_castSucc_last x r v hv]
  simp [twinCost, splitCost, normalized, Sym2.mk_isDiag_iff, hv]

theorem unchanged (c x : Labels n) (r u v : Fin n) (hu : u ≠ r) (hv : v ≠ r)
    (hne : u ≠ v) :
    splitPoint x r s(u.castSucc,v.castSucc) = x s(u,v) ∧
    twinCost c r s(u.castSucc,v.castSucc) = c s(u,v) := by
  rw [splitPoint_castSucc_castSucc x r u v hne]
  simp [twinCost, splitCost, normalized, Sym2.mk_isDiag_iff, hu, hv, hne]

/-! ## Pullback of cuts and other label prices -/

def pull (r : Fin n) (A : Finset (Fin n)) : Finset (Fin (n+1)) :=
  univ.filter fun v => mergeMap r v ∈ A

@[simp] theorem mem_pull {r : Fin n} {A : Finset (Fin n)} {i : Fin (n+1)} :
    i ∈ pull r A ↔ mergeMap r i ∈ A := by simp [pull]

theorem crossing_iff {S : Finset (Fin n)} {u v : Fin n} :
    s(u,v) ∈ cutEdges S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  rw [mem_cutEdges_iff']
  constructor
  · rintro ⟨a,ha,b,hb,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨ha,hb⟩
    · exact .inr ⟨ha,hb⟩
  · rintro (⟨h,k⟩ | ⟨h,k⟩)
    · exact ⟨u,h,v,k,rfl⟩
    · exact ⟨v,h,u,k,Sym2.eq_swap⟩

theorem crossing_nondiag {S : Finset (Fin n)} {e : Sym2 (Fin n)}
    (h : e ∈ cutEdges S) : ¬e.IsDiag := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff'.mp h
  exact fun he => hv ((Sym2.mk_isDiag_iff.mp he) ▸ hu)

theorem pull_crossing (r : Fin n) (A : Finset (Fin n)) (e : Sym2 (Fin (n+1))) :
    e ∈ cutEdges (pull r A) ↔ Sym2.map (mergeMap r) e ∈ cutEdges A := by
  induction e using Sym2.inductionOn with
  | _ u v => simp only [Sym2.map_mk, crossing_iff, mem_pull]

def cutLabel (A : Finset (Fin n)) : Labels n := fun e => if e ∈ cutEdges A then 1 else 0

@[simp] theorem cutLabel_diag (A : Finset (Fin n)) (v : Fin n) :
    cutLabel A s(v,v) = 0 := by simp [cutLabel, crossing_iff]

theorem cut_cost (x : Labels n) (A : Finset (Fin n)) :
    lpCost (cutLabel A) x = cutSum x A := by
  have hs : cutEdges A ⊆ edgeFinset n := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, crossing_nondiag he⟩
  simp only [lpCost, cutSum, cutLabel, ite_mul, one_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, inter_eq_right.mpr hs]

theorem cutLabel_pull (r : Fin n) (A : Finset (Fin n)) :
    cutLabel (pull r A) = splitCost (cutLabel A) r := by
  funext e
  simp only [cutLabel, splitCost, pull_crossing]

/-- A cut that keeps both copies together has exactly the same mass. -/
theorem pull_cut (x : Labels n) (r : Fin n) (A : Finset (Fin n)) :
    cutSum (splitPoint x r) (pull r A) = cutSum x A := by
  rw [← cut_cost, cutLabel_pull, lpCost_splitCost (cutLabel_diag A), cut_cost]

theorem pull_pair (x : Labels n) (r : Fin n) (A B : Finset (Fin n))
    (hd : Disjoint A B) :
    pairSum (splitPoint x r) (pull r A) (pull r B) = pairSum x A B := by
  have hd' : Disjoint (pull r A) (pull r B) :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp hd (mem_pull.mp ha) (mem_pull.mp hb)
  have hun : pull r A ∪ pull r B = pull r (A ∪ B) := by ext; simp
  have he := cutSum_add_cutSum_of_disjoint (splitPoint x r) hd'
  rw [hun, pull_cut, pull_cut, pull_cut] at he
  linarith only [he,cutSum_add_cutSum_of_disjoint x hd]

/-! ## Exact identity for cuts separating the copies -/

theorem pull_away {r : Fin n} {A : Finset (Fin n)} (h : r ∉ A) :
    pull r A = A.image Fin.castSucc := by
  ext i
  rcases eq_castSucc_or_eq_last i with ⟨u,rfl⟩ | rfl
  · simp
  · simp [h]

theorem half_pair (x : Labels n) {r : Fin n} {A : Finset (Fin n)}
    (hr : r ∉ A) {v : Fin (n+1)} (hv : v = r.castSucc ∨ v = Fin.last n) :
    pairSum (splitPoint x r) (pull r A) {v} = pairSum x A {r} / 2 := by
  simp only [pairSum, sum_singleton, pull_away hr, sum_image (Fin.castSucc_injective n).injOn,
    sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hne : i ≠ r := fun he => hr (he ▸ hi)
  rcases hv with rfl | rfl
  · exact (incident x x r i hne).1
  · exact (incident x x r i hne).2.1

/-- The weight of a separating cut is one plus the mean of the weights
    after placing the old root on either side. No degree assumption is needed. -/
theorem separate_cut (x : Labels n) {r : Fin n} {A : Finset (Fin n)}
    (hr : r ∉ A) {v : Fin (n+1)} (hv : v = r.castSucc ∨ v = Fin.last n) :
    cutSum (splitPoint x r) (pull r A ∪ {v}) =
      1 + (cutSum x A + cutSum x (A ∪ {r}))/2 := by
  have hvA : v ∉ pull r A := by rcases hv with rfl | rfl <;> simp [hr]
  have he := cutSum_add_cutSum_of_disjoint (splitPoint x r)
    (disjoint_singleton_right.mpr hvA)
  have hd : cutSum (splitPoint x r) {v} = 1/2 * cutSum x {r} + 1 := by
    rcases hv with rfl | rfl
    · exact cutSum_splitPoint_castSucc_self r
    · exact cutSum_splitPoint_last r
  rw [pull_cut, hd, half_pair x hr hv] at he
  linarith only [he,cutSum_add_cutSum_of_disjoint x (disjoint_singleton_right.mpr hr)]

/-- The unit twin link and half the old degree pay two. All other
    crossing weight is exactly the mass between the two root-free sides. -/
theorem separate_cut_excess {x : Labels n} (hx : x ∈ subtourLP n)
    {r : Fin n} {A : Finset (Fin n)} (hr : r ∉ A)
    {v : Fin (n+1)} (hv : v = r.castSucc ∨ v = Fin.last n) :
    cutSum (splitPoint x r) (pull r A ∪ {v}) =
      2 + pairSum x A (A ∪ {r})ᶜ := by
  have he : Aᶜ = {r} ∪ (A ∪ {r})ᶜ := by
    ext i
    by_cases h : i = r
    · simp [h,hr]
    · simp [h]
  have hdis : Disjoint ({r} : Finset (Fin n)) (A ∪ {r})ᶜ := by simp
  have hm := cutSum_eq_pairSum x A
  rw [he, pairSum_union_right x A hdis] at hm
  rw [separate_cut x hr hv]
  linarith only [hm,hx.2.1 r,cutSum_add_cutSum_of_disjoint x
    (disjoint_singleton_right.mpr hr)]

/-- If the separating cut has an old nonroot vertex on each side, its
    total weight is at least three. -/
theorem separate_cut_three {x : Labels n} (hx : x ∈ subtourLP n)
    {r : Fin n} {A : Finset (Fin n)} (hr : r ∉ A) (hA : A.Nonempty)
    (hB : A ∪ {r} ≠ univ) {v : Fin (n+1)}
    (hv : v = r.castSucc ∨ v = Fin.last n) :
    3 ≤ cutSum (splitPoint x r) (pull r A ∪ {v}) := by
  have hp : A ≠ univ := fun he => hr (he.symm ▸ mem_univ _)
  rw [separate_cut x hr hv]
  linarith only [hx.2.2 A hA hp,hx.2.2 _ (hA.mono subset_union_left) hB]

/-- Cut classification uses the actual set of old vertices that occur
    on the chosen side. -/
theorem classify (r : Fin n) (S : Finset (Fin (n+1))) :
    (∃ A, S = pull r A) ∨
    ∃ A : Finset (Fin n), r ∉ A ∧ ∃ v : Fin (n+1),
      (v = r.castSucc ∨ v = Fin.last n) ∧ S = pull r A ∪ {v} := by
  let A : Finset (Fin n) := univ.filter fun i => i ≠ r ∧ i.castSucc ∈ S
  have hr : r ∉ A := by simp [A]
  have expand : S = pull r A ∪
      (if r.castSucc ∈ S then {r.castSucc} else ∅) ∪
      (if Fin.last n ∈ S then {Fin.last n} else ∅) := by
    ext i
    rcases eq_castSucc_or_eq_last i with ⟨u,rfl⟩ | rfl
    · by_cases h : u = r
      · subst u
        split_ifs <;> simp_all [A]
      · split_ifs <;> simp [A,h]
    · have hne := (castSucc_ne_last r).symm
      split_ifs <;> simp_all [A]
  by_cases h₁ : r.castSucc ∈ S <;> by_cases h₂ : Fin.last n ∈ S
  · left
    refine ⟨A ∪ {r}, ?_⟩
    rw [expand, ite_eq_left h₁, ite_eq_left h₂]
    ext i
    rcases eq_castSucc_or_eq_last i with ⟨u,rfl⟩ | rfl
    · simp
    · simp
  · exact .inr ⟨A,hr,r.castSucc,.inl rfl,by simpa only [ite_eq_left h₁, ite_eq_right h₂, union_empty] using expand⟩
  · exact .inr ⟨A,hr,Fin.last n,.inr rfl,by simpa only [ite_eq_right h₁, ite_eq_left h₂, union_empty] using expand⟩
  · exact .inl ⟨A,by simpa only [ite_eq_right h₁, ite_eq_right h₂, union_empty] using expand⟩

/-- The full Held–Karp constraints hold after the split. The proof uses the
    cut classification above and allows nonzero input diagonal entries. -/
theorem split_feasible {x : Labels n} (hx : x ∈ subtourLP n) (r : Fin n) :
    splitPoint x r ∈ subtourLP (n+1) := by
  refine ⟨splitPoint_nonneg hx.1 r, cutSum_splitPoint_singleton hx.2.1 r, ?_⟩
  intro S hne hproper
  rcases classify r S with ⟨A,rfl⟩ | ⟨A,hr,v,hv,rfl⟩
  · rw [pull_cut]
    refine hx.2.2 A ?_ ?_
    · obtain ⟨i,hi⟩ := hne
      exact ⟨_,mem_pull.mp hi⟩
    · intro he
      exact hproper (by ext; simp [he])
  · rw [separate_cut_excess hx hr hv]
    exact le_add_of_nonneg_right (pairSum_nonneg hx.1 _ _)

theorem split_instance {c x : Labels n} (hc : IsMetric c) (hx : x ∈ subtourLP n) (r : Fin n) :
    IsMetric (twinCost c r) ∧ splitPoint x r ∈ subtourLP (n+1) ∧
    lpCost (twinCost c r) (splitPoint x r) = lpCost c x ∧
    twinCost c r (splitRoot r).edge = 0 ∧ splitPoint x r (splitRoot r).edge = 1 :=
  ⟨twin_metric hc r, split_feasible hx r, twin_cost c x r, (twin_link c x r).2, (twin_link c x r).1⟩


/-! ## Identifying the copies in physical occurrences -/

/-- Merge each occurrence separately and erase the resulting loops. -/
def merge (r : Fin n) (M : Edges (n+1)) : Edges n :=
  (M.map (Sym2.map (mergeMap r))).filter (fun e => ¬ e.IsDiag)

theorem merge_loopless (r : Fin n) (M : Edges (n+1)) :
    ∀ e ∈ merge r M, ¬e.IsDiag :=
  fun _ he => (Multiset.mem_filter.mp he).2

theorem filter_cost (c : Labels n) (M : Edges n) :
    cost c (M.filter fun e => ¬e.IsDiag) = cost (normalized c) M := by
  induction M using Multiset.induction_on with
  | empty => simp [cost]
  | cons e M ih =>
    rw [Multiset.filter_cons, cost_add, ih]
    by_cases hd : e.IsDiag
    · simp [hd, cost, normalized]
    · simp [hd, cost, normalized]

/-- Identification preserves every cost, even with several occurrences
    of the same label, and with an arbitrary cost on the old diagonal. -/
theorem merge_cost (c : Labels n) (r : Fin n) (M : Edges (n+1)) :
    cost c (merge r M) = cost (twinCost c r) M := by
  rw [merge, filter_cost, cost, Multiset.map_map]
  rfl

/-- An occurrence crosses an old cut after identification exactly when
    it crossed the corresponding cut of the split vertex set. -/
theorem merge_crossings (r : Fin n) (M : Edges (n+1)) (A : Finset (Fin n)) :
    crossings A (merge r M) = crossings (pull r A) M := by
  unfold crossings merge
  rw [Multiset.filter_filter, Multiset.filter_map, Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro e _
  rw [pull_crossing]
  exact ⟨fun h => h.1,fun h => ⟨h,crossing_nondiag h⟩⟩

theorem singleton_crossings (M : Edges n) (hM : ∀ e ∈ M, ¬e.IsDiag) (v : Fin n) :
    crossings {v} M = mdeg M v := by
  unfold crossings mdeg
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro e he
  rw [cutEdges_singleton_eq, mem_filter]
  exact and_iff_right (mem_filter.mpr ⟨mem_univ _, hM e he⟩)

/-- The degree parity at any city comes from the cut of its full fiber.
    In particular the old root receives the sum of both parities modulo two. -/
theorem merge_parity (r : Fin n) (M : Edges (n+1)) (hM : ∀ e ∈ M, ¬e.IsDiag)
    (v : Fin n) :
    mdeg (merge r M) v % 2 = (pull r {v} ∩ oddSet M).card % 2 := by
  rw [← singleton_crossings _ (merge_loopless r M), merge_crossings, oddSet_parity _ _ hM]

theorem merge_even (r : Fin n) (M : Edges (n+1)) (hM : ∀ e ∈ M, ¬e.IsDiag)
    (heven : ∀ v, Even (mdeg M v)) :
    ∀ v, Even (mdeg (merge r M) v) := by
  have he : oddSet M = ∅ := by
    ext i
    simp [oddSet, Nat.not_odd_iff_even.mpr (heven i)]
  intro v
  rw [Nat.even_iff, merge_parity r M hM, he]
  simp

theorem merge_step (r : Fin n) {M : Edges (n+1)} {u v : Fin (n+1)}
    (h : (support M).Adj u v) :
    (support (merge r M)).Reachable (mergeMap r u) (mergeMap r v) := by
  by_cases eq : mergeMap r u = mergeMap r v
  · rw [eq]
  have ha : (support (merge r M)).Adj (mergeMap r u) (mergeMap r v) := by
    refine ⟨Multiset.mem_filter.mpr ⟨?_,mt Sym2.mk_isDiag_iff.mp eq⟩,eq⟩
    exact Multiset.mem_map.mpr ⟨s(u,v),h.1,Sym2.map_mk _ _ _⟩
  exact ha.reachable

theorem merge_reachable (r : Fin n) {M : Edges (n+1)} {u v : Fin (n+1)}
    (h : (support M).Reachable u v) :
    (support (merge r M)).Reachable (mergeMap r u) (mergeMap r v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | cons step _ ih => exact (merge_step r step).trans ih

theorem merge_connected (r : Fin n) {M : Edges (n+1)}
    (h : (support M).Connected) : (support (merge r M)).Connected := by
  let : Nonempty (Fin n) := ⟨r⟩
  refine ⟨fun u v => ?_⟩
  simpa only [mergeMap_castSucc] using merge_reachable r (h.preconnected u.castSucc v.castSucc)

/-- Shortcut a connected even split multigraph on the old metric. The
    cost bound is still the price before identifying the twins. -/
theorem tour_of_split (hn : 3 ≤ n) {c : Labels n} (hc : IsMetric c)
    (r : Fin n) (M : Edges (n+1)) (hM : ∀ e ∈ M, ¬e.IsDiag)
    (heven : ∀ v, Even (mdeg M v)) (hconn : (support M).Connected) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ cost (twinCost c r) M := by
  rw [← merge_cost]
  exact euler_tour hn hc _ (merge_loopless r M) (merge_even r M hM heven) (merge_connected r hconn)

/-- The extra vertex need not be connected after parity repair. Paths
    between all the old vertices suffice, and can use either twin. -/
theorem merge_connected_on_old (r : Fin n) {M : Edges (n+1)}
    (h : ∀ u v : Fin n, (support M).Reachable u.castSucc v.castSucc) :
    (support (merge r M)).Connected := by
  let _ : Nonempty (Fin n) := ⟨r⟩
  refine ⟨fun u v => ?_⟩
  simpa only [mergeMap_castSucc] using merge_reachable r (h u v)

/-- Contract and shortcut the repaired occurrences on the original
    vertex set, transferring an arbitrary factor against the split LP. -/
theorem tour_of_repair (hn : 3 ≤ n) {c x : Labels n} (hc : IsMetric c)
    (r : Fin n) (M : Edges (n+1)) (hM : ∀ e ∈ M, ¬e.IsDiag)
    (heven : ∀ v, Even (mdeg M v))
    (hspan : ∀ u v : Fin n, (support M).Reachable u.castSucc v.castSucc)
    (ratio : ℝ) (hcost : cost (twinCost c r) M ≤ ratio * lpCost (twinCost c r) (splitPoint x r)) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ratio * lpCost c x := by
  obtain ⟨v,w,hw,hprice⟩ := euler_tour hn hc _ (merge_loopless r M)
    (merge_even r M hM heven) (merge_connected_on_old r hspan)
  rw [← merge_cost, twin_cost] at hcost
  exact ⟨v,w,hw,hprice.trans hcost⟩

/-! ## Initial directed extras for the cover comparison -/

/-- Directions are indexed by head and then tail. Only the added vertex
    is prohibited as a head. Loops have zero mass by construction. -/
def directed (x : Labels n) (r : Fin n) (scale : ℝ) (head tail : Fin (n+1)) : ℝ :=
  if head = Fin.last n then 0 else scale * splitPoint x r s(head,tail)

def directedPrice (c x : Labels n) (r : Fin n) (scale : ℝ) :=
  ∑ h : Fin (n+1), ∑ t : Fin (n+1), twinCost c r s(h,t) * directed x r scale h t

theorem directed_nonnegative {x : Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 0 ≤ scale) (head tail : Fin (n+1)) :
    0 ≤ directed x r scale head tail := by
  unfold directed
  split
  · exact le_rfl
  · exact mul_nonneg hs (splitPoint_nonneg hx.1 r _)

/-- Doubling the undirected price would pay for both orientations
    of every label. Prohibiting one head can only lower the price. -/
theorem directed_price {c x : Labels n} (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (r : Fin n) {scale : ℝ} (hs : 0 ≤ scale) :
    directedPrice c x r scale ≤ 2 * scale * lpCost c x := by
  let f : Labels (n+1) := fun e => twinCost c r e * splitPoint x r e
  have hrow (h : Fin (n+1)) :
      (∑ t : Fin (n+1), twinCost c r s(h,t) * directed x r scale h t) ≤
        scale * cutSum f {h} := by
    rw [cutSum_singleton, mul_sum]
    apply sum_le_sum
    intro t _
    by_cases he : t = h
    · subst t
      simp [directed,splitPoint_diag]
    rw [ite_eq_right he]
    unfold directed
    split
    · rw [mul_zero]
      exact mul_nonneg hs (mul_nonneg ((twin_metric hc r).nonneg _) (splitPoint_nonneg hx.1 r _))
    · unfold f
      exact le_of_eq (by ring)
  calc
    _ ≤ ∑ h, scale * cutSum f {h} := sum_le_sum (fun h _ => hrow h)
    _ = _ := by
      rw [← mul_sum, sum_cutSum_singleton]
      change scale * (2 * lpCost (twinCost c r) (splitPoint x r)) = _
      rw [twin_cost]
      ring

theorem initial_price {c x : Labels n} (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (r : Fin n) {scale p : ℝ} (hs : 0 ≤ scale) (hp : 0 ≤ p) (hc1 : lpCost c x = 1) :
    p * directedPrice c x r scale ≤ 2 * p * scale := by
  have h := mul_le_mul_of_nonneg_left (directed_price hc hx r hs) hp
  rw [hc1] at h
  exact h.trans_eq (by ring)

def incoming (x : Labels n) (r : Fin n) (scale : ℝ) (W O : Finset (Fin (n+1))) :=
  ∑ h ∈ W, ∑ t ∈ Oᶜ, directed x r scale h t

theorem incoming_eq (x : Labels n) (r : Fin n) (scale : ℝ)
    {W : Finset (Fin (n+1))} (hW : Fin.last n ∉ W) (O : Finset (Fin (n+1))) :
    incoming x r scale W O = scale * pairSum (splitPoint x r) W Oᶜ := by
  unfold incoming pairSum
  rw [mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have he : h ≠ Fin.last n := fun he => hW (he ▸ hh)
  simp [directed, he, mul_sum]

theorem full_test {x : Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 1 ≤ scale) {W : Finset (Fin (n+1))}
    (hne : W.Nonempty) (hW : Fin.last n ∉ W) :
    2 ≤ incoming x r scale W W := by
  rw [incoming_eq x r scale hW, ← cutSum_eq_pairSum]
  have hcut := (split_feasible hx r).2.2 W hne (by intro he; simp [he] at hW)
  exact hcut.trans (le_mul_of_one_le_left (by linarith only [hcut]) hs)

/-- A deficient wall test before reclassification avoids the old root.
    Otherwise its incoming unit on the twin link is already enough. -/
theorem deficient_avoids_root {x : Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 1 ≤ scale) {W O : Finset (Fin (n+1))}
    (hO : Fin.last n ∉ O) (hshort : incoming x r scale W O < 1) :
    r.castSucc ∉ W := by
  intro hr
  have hn := directed_nonnegative hx r (le_trans zero_le_one hs)
  apply hshort.not_ge
  calc
    1 ≤ directed x r scale r.castSucc (Fin.last n) := by
      simpa [directed, (twin_link x x r).1] using hs
    _ ≤ ∑ t ∈ Oᶜ, directed x r scale r.castSucc t :=
      single_le_sum (fun t _ => hn _ t) (mem_compl.mpr hO)
    _ ≤ incoming x r scale W O :=
      single_le_sum (fun h _ => sum_nonneg (fun t _ => hn h t)) hr

/-- For a root-free inner and wall the comparison with unscaled
    original data is exact. -/
theorem incoming_old (x : Labels n) {r : Fin n} (scale : ℝ)
    {W D : Finset (Fin n)} (hw : r ∉ W) (hd : r ∉ D) :
    incoming x r scale (W.image Fin.castSucc) ((W ∪ D).image Fin.castSucc) =
      scale * pairSum x W (W ∪ D)ᶜ := by
  have hwd : r ∉ W ∪ D := by simp [hw,hd]
  have he : (pull r (W ∪ D))ᶜ = pull r (W ∪ D)ᶜ := by ext i; simp
  rw [← pull_away hw, ← pull_away hwd, incoming_eq x r scale (by simp [hw]), he]
  rw [pull_pair x r _ _ (disjoint_left.mpr fun i hi hk =>
    mem_compl.mp hk (mem_union_left _ hi))]

/-! ## Laminarity of deficient shores at a special wall -/

theorem pair_right_mono {x : Labels n} (hx : ∀ e, 0 ≤ x e) (A : Finset (Fin n))
    {B C : Finset (Fin n)} (h : B ⊆ C) : pairSum x A B ≤ pairSum x A C :=
  sum_le_sum (fun _ _ => sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hx _))

theorem bisect (x : Labels n) (A B : Finset (Fin n)) :
    cutSum x (A ∩ B) + cutSum x (A \ B) =
      2 * pairSum x (A ∩ B) (A \ B) + cutSum x A := by
  have hd : Disjoint (A ∩ B) (A \ B) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  have hu : (A ∩ B) ∪ (A \ B) = A := by ext i; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  rw [cutSum_add_cutSum_of_disjoint x hd, hu]

/-- A pair of crossing cut shores in the graph induced by W partitions
    W into four nonempty parts. The old LP enforces this inequality
    before imposing either a wall bound or any deficiency threshold. -/
theorem four_parts {x : Labels n} (hx : x ∈ subtourLP n)
    {W A B : Finset (Fin n)} (ha : A ⊆ W) (hb : B ⊆ W)
    (hab : ¬ Disjoint A B) (hab' : ¬ A ⊆ B) (hba : ¬ B ⊆ A)
    (hout : ∃ r ∈ W, r ∉ A ∧ r ∉ B) :
    8 ≤ cutSum x W + 2 * pairSum x A (W \ A) + 2 * pairSum x B (W \ B) := by
  obtain ⟨r,hr,ra,rb⟩ := hout
  obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp hab
  obtain ⟨j,ja,jb⟩ := not_subset.mp hab'
  obtain ⟨k,kb,ka⟩ := not_subset.mp hba
  let C := W \ A
  have hC : C ⊆ W := sdiff_subset
  have h₁ := hx.2.2 (A ∩ B) ⟨i,mem_inter.mpr ⟨ia,ib⟩⟩
    (fun e => ra (mem_inter.mp (e.symm ▸ mem_univ r : r ∈ A ∩ B)).1)
  have h₂ := hx.2.2 (A \ B) ⟨j,mem_sdiff.mpr ⟨ja,jb⟩⟩
    (fun e => ra (mem_sdiff.mp (e.symm ▸ mem_univ r : r ∈ A \ B)).1)
  have h₃ := hx.2.2 (C ∩ B) ⟨k,mem_inter.mpr ⟨mem_sdiff.mpr ⟨hb kb,ka⟩,kb⟩⟩
    (fun e => rb (mem_inter.mp (e.symm ▸ mem_univ r : r ∈ C ∩ B)).2)
  have h₄ := hx.2.2 (C \ B) ⟨r,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hr,ra⟩,rb⟩⟩
    (fun e => (mem_sdiff.mp (e.symm ▸ mem_univ i : i ∈ C \ B)).2 ib)
  have hd : Disjoint A C := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hu : A ∪ C = W := by
    ext q
    have hm : q ∈ A → q ∈ W := fun h => ha h
    simp only [C,mem_union,mem_sdiff]
    tauto
  have hbb : (A ∩ B) ∪ (C ∩ B) = B := by
    rw [← union_inter_distrib_right, hu, inter_eq_right.mpr hb]
  have hdis : Disjoint (A ∩ B) (C ∩ B) :=
    disjoint_left.mpr fun _ hi hj => disjoint_left.mp hd (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have hpair := pairSum_union_left x (W \ B) hdis
  rw [hbb] at hpair
  have hcut := cutSum_add_cutSum_of_disjoint x hd
  rw [hu] at hcut
  have mon (S : Finset (Fin n)) (hs : S ⊆ W) :
      pairSum x (S ∩ B) (S \ B) ≤ pairSum x (S ∩ B) (W \ B) :=
    pair_right_mono hx.1 _ (fun _ hh => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hh).1,(mem_sdiff.mp hh).2⟩)
  change 8 ≤ cutSum x W + 2 * pairSum x A C + _
  linarith only [h₁,h₂,h₃,h₄,hcut,hpair,bisect x A B,bisect x C B,mon A ha,mon C hC]

/-- All deficient root-free shores in the complement of the same wall
    are laminar when the wall has excess at most two. -/
theorem deficient_laminar {x : Labels n} (hx : x ∈ subtourLP n)
    {r : Fin n} {D A B : Finset (Fin n)} (hr : r ∉ D)
    (he : cutSum x D ≤ 4) (ha : A ⊆ Dᶜ) (hb : B ⊆ Dᶜ)
    (ra : r ∉ A) (rb : r ∉ B)
    (hA : pairSum x A (Dᶜ \ A) < 1) (hB : pairSum x B (Dᶜ \ B) < 1) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  by_contra! h
  have h4 := four_parts hx ha hb h.1 h.2.1 h.2.2 ⟨r,mem_compl.mpr hr,ra,rb⟩
  rw [cutSum_compl] at h4
  linarith only [h4,he,hA,hB]

theorem unscaled_deficit {x : Labels n} (hx : x ∈ subtourLP n)
    {r : Fin n} {scale : ℝ} (hs : 1 ≤ scale)
    {D A : Finset (Fin n)} (hr : r ∉ D)
    (hA : incoming x r scale (A.image Fin.castSucc) ((A ∪ D).image Fin.castSucc) < 1) :
    r ∉ A ∧ pairSum x A (Dᶜ \ A) < 1 := by
  have ha : r ∉ A := fun h => deficient_avoids_root hx r hs (by simp) hA (mem_image_of_mem _ h)
  have he : Dᶜ \ A = (A ∪ D)ᶜ := by ext; simp [and_comm]
  rw [incoming_old x scale ha hr] at hA
  rw [he]
  exact ⟨ha, lt_of_le_of_lt (le_mul_of_one_le_left (pairSum_nonneg hx.1 _ _) hs) hA⟩

/-- Laminarity also holds for the scaled initial directed tests before
    reclassification of primaries. The inner may initially contain r. -/
theorem directed_laminar {x : Labels n} (hx : x ∈ subtourLP n)
    {r : Fin n} {scale : ℝ} (hs : 1 ≤ scale)
    {D A B : Finset (Fin n)} (hr : r ∉ D)
    (he : cutSum x D ≤ 4) (ha : A ⊆ Dᶜ) (hb : B ⊆ Dᶜ)
    (hA : incoming x r scale (A.image Fin.castSucc) ((A ∪ D).image Fin.castSucc) < 1)
    (hB : incoming x r scale (B.image Fin.castSucc) ((B ∪ D).image Fin.castSucc) < 1) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  obtain ⟨ra,h₁⟩ := unscaled_deficit hx hs hr hA
  obtain ⟨rb,h₂⟩ := unscaled_deficit hx hs hr hB
  exact deficient_laminar hx hr he ha hb ra rb h₁ h₂

/-! ## Converting directed extras to primaries -/

/-- Available mass after clearing all labels incident with either twin. -/
def cleared (x : Labels n) (r : Fin n) (h t : Fin (n+1)) : ℝ :=
  if mergeMap r h = r ∨ mergeMap r t = r ∨ h = t then 0
  else x s(mergeMap r h,mergeMap r t)

theorem cleared_le {x : Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 1 ≤ scale) (h t : Fin (n+1)) :
    cleared x r h t ≤ directed x r scale h t := by
  unfold cleared
  split
  · exact directed_nonnegative hx r (le_trans zero_le_one hs) _ _
  · rename_i hm
    push Not at hm
    rcases eq_castSucc_or_eq_last h with ⟨u,rfl⟩ | rfl
    · rcases eq_castSucc_or_eq_last t with ⟨v,rfl⟩ | rfl
      · simp only [mergeMap_castSucc] at hm
        simp only [directed,ite_eq_right (castSucc_ne_last u),mergeMap_castSucc,
          (unchanged x x r u v hm.1 hm.2.1 (fun he => hm.2.2 (congrArg Fin.castSucc he))).1]
        exact le_mul_of_one_le_left (hx.1 _) hs
      · simp at hm
    · simp at hm

abbrev Flow (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ

def volume (a : Flow n) := ∑ h, ∑ t, a h t

def bill (c : Labels n) (r : Fin n) (a : Flow n) :=
  ∑ h, ∑ t, twinCost c r s(h,t) * a h t

/-- Put the missing mass on a single admissible label. -/
def finish (a : Flow n) (u v : Fin (n+1)) : Flow n :=
  fun h t => a h t + if h = u then (if t = v then 1 - volume a else 0) else 0

theorem finish_ge (a : Flow n) (ha : volume a ≤ 1) (u v h t : Fin (n+1)) :
    a h t ≤ finish a u v h t := by
  apply le_add_of_nonneg_right
  exact ite_nonneg (ite_nonneg (sub_nonneg.mpr ha) le_rfl) le_rfl

theorem finish_supported {a : Flow n} {u v : Fin (n+1)}
    (allowed : Fin (n+1) → Fin (n+1) → Prop)
    (ha : ∀ h t, a h t ≠ 0 → allowed h t) (hok : allowed u v) :
    ∀ h t, finish a u v h t ≠ 0 → allowed h t := by
  intro h t hh
  by_cases he : a h t = 0
  · by_cases eq : h = u
    · by_cases eq' : t = v
      · exact eq.symm ▸ eq'.symm ▸ hok
      · simp [finish,he,eq'] at hh
    · simp [finish,he,eq] at hh
  · exact ha h t he

theorem finish_unit (a : Flow n) (u v : Fin (n+1)) :
    volume (finish a u v) = 1 := by
  simp only [volume,finish,sum_add_distrib]
  simp

theorem finish_price (c : Labels n) (r : Fin n) (a : Flow n) (u v : Fin (n+1)) :
    bill c r (finish a u v) = bill c r a + twinCost c r s(u,v) * (1 - volume a) := by
  simp only [bill,finish,mul_add,sum_add_distrib,mul_ite,mul_zero]
  simp

variable {I : Type} [Fintype I]

/-- Deduct only the surviving portions from the extras. Additional
    primary copies are paid for separately. -/
def residual (x : Labels n) (r : Fin n) (scale : ℝ) (a : I → Flow n) : Flow n :=
  fun h t => directed x r scale h t - ∑ i, a i h t

theorem residual_nonneg {x : Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 1 ≤ scale) {a : I → Flow n}
    (hsplit : ∀ h t, ∑ i, a i h t ≤ cleared x r h t) :
    ∀ h t, 0 ≤ residual x r scale a h t :=
  fun h t => sub_nonneg.mpr ((hsplit h t).trans (cleared_le hx r hs h t))

theorem residual_le (x : Labels n) (r : Fin n) (scale : ℝ) {a : I → Flow n}
    (ha : ∀ i h t, 0 ≤ a i h t) (h t : Fin (n+1)) :
    residual x r scale a h t ≤ directed x r scale h t :=
  sub_le_self _ (sum_nonneg (fun i _ => ha i h t))

theorem reclassified_price (c x : Labels n) (r : Fin n) (scale : ℝ) (a : I → Flow n) :
    bill c r (residual x r scale a) + ∑ i, bill c r (a i) =
      directedPrice c x r scale := by
  simp only [bill,residual,mul_sub,mul_sum,sum_sub_distrib,directedPrice]
  suffices (∑ h, ∑ t, ∑ i, twinCost c r s(h,t) * a i h t) =
      ∑ i, ∑ h, ∑ t, twinCost c r s(h,t) * a i h t by
    rw [this,sub_add_cancel]
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun h _ => sum_comm

/-- Exact completion cost before restorations and auxiliary purchases. -/
theorem completed_price (c x : Labels n) (r : Fin n) (scale : ℝ) (a : I → Flow n)
    (u v : I → Fin (n+1)) :
    bill c r (residual x r scale a) + ∑ i, bill c r (finish (a i) (u i) (v i)) =
      directedPrice c x r scale +
        ∑ i, twinCost c r s(u i,v i) * (1 - volume (a i)) := by
  simp only [finish_price,sum_add_distrib,← add_assoc,reclassified_price]

/-- Price bound after booking and completing one primary per direction.
    Each fallback label has price at most the given per-direction cap. -/
theorem completed_bound {c x : Labels n} (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (r : Fin n) {scale p : ℝ} (hs : 1 ≤ scale) (hp : 0 ≤ p) (hc1 : lpCost c x = 1)
    (a : I → Flow n) (ha : ∀ i, volume (a i) ≤ 1)
    (u v : I → Fin (n+1)) (cap : I → ℝ)
    (hcap : ∀ i, p * twinCost c r s(u i,v i) ≤ cap i) :
    p * (bill c r (residual x r scale a) + ∑ i, bill c r (finish (a i) (u i) (v i))) ≤
      2 * p * scale + ∑ i, cap i * (1 - volume (a i)) := by
  rw [completed_price,mul_add,mul_sum]
  apply add_le_add (initial_price hc hx r (le_trans zero_le_one hs) hp hc1)
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcap i) (sub_nonneg.mpr (ha i))

/-! ## The contribution after excluding primaries owned by a node -/

variable [DecidableEq I]

def contribution (extras : Flow n) (primaries : I → Flow n) (excluded : Finset I)
    (W O : Finset (Fin (n+1))) : ℝ :=
  ∑ h ∈ W, ∑ t ∈ Oᶜ, (extras h t + ∑ i ∈ excludedᶜ, primaries i h t)

/-- The entering portions omitted from the test once they become primaries. -/
def lost (a : I → Flow n) (excluded : Finset I) (W O : Finset (Fin (n+1))) : ℝ :=
  ∑ h ∈ W, ∑ t ∈ Oᶜ, ∑ i ∈ excluded, a i h t

/-- A test loses exactly those surviving portions which enter it and
    are owned by its own node. This identity precedes topping up. -/
theorem contribution_eq (x : Labels n) (r : Fin n) (scale : ℝ) (a : I → Flow n)
    (excluded : Finset I) (W O : Finset (Fin (n+1))) :
    contribution (residual x r scale a) a excluded W O + lost a excluded W O =
      incoming x r scale W O := by
  unfold contribution lost incoming
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [residual, add_assoc, add_comm (∑ i ∈ excludedᶜ, a i h t),
    sum_add_sum_compl,sub_add_cancel]

theorem contribution_after (x : Labels n) (r : Fin n) (scale : ℝ)
    (a : I → Flow n) (ha : ∀ i, volume (a i) ≤ 1)
    (u v : I → Fin (n+1)) (excluded : Finset I) (W O : Finset (Fin (n+1))) :
    incoming x r scale W O ≤
      contribution (residual x r scale a) (fun i => finish (a i) (u i) (v i)) excluded W O +
      lost a excluded W O := by
  rw [← contribution_eq x r scale a excluded W O]
  refine add_le_add ?_ le_rfl
  unfold contribution
  refine sum_le_sum fun h _ => sum_le_sum fun t _ => ?_
  exact add_le_add le_rfl (sum_le_sum (fun i _ => finish_ge _ (ha i) _ _ h t))

/-- The assigned primaries have both endpoints inside their owner.
    For a full test we need only the condition on the tails. -/
theorem completed_full {x : Labels n} (hx : x ∈ subtourLP n) (r : Fin n)
    {scale : ℝ} (hs : 1 ≤ scale) (a : I → Flow n) (ha : ∀ i, volume (a i) ≤ 1)
    (u v : I → Fin (n+1)) (excluded : Finset I) {P : Finset (Fin (n+1))}
    (hne : P.Nonempty) (hp : Fin.last n ∉ P)
    (hinside : ∀ i ∈ excluded, ∀ h t, a i h t ≠ 0 → t ∈ P) :
    2 ≤ contribution (residual x r scale a) (fun i => finish (a i) (u i) (v i)) excluded P P := by
  have hz : lost a excluded P P = 0 := by
    refine sum_eq_zero fun h _ => sum_eq_zero fun t ht => sum_eq_zero fun i hi => ?_
    by_contra hh
    exact mem_compl.mp ht (hinside i hi h t hh)
  have h := contribution_after x r scale a ha u v excluded P P
  rw [hz,add_zero] at h
  exact (full_test hx r hs hne hp).trans h

/-! ## Two-sided deficits in Section 8.2, special-wall rule (iii) -/

section Deficits
variable {x : Labels n} {W A B C : Finset (Fin n)}

/-- Removing a deficient shore from a set lowers the available cut
    bound by at least twice its deficit. -/
theorem remove_shore (hx : x ∈ subtourLP n) (ha : A ⊆ W)
    (hne : A.Nonempty) (hp : A ≠ univ) :
    cutSum x (W \ A) + 2 * (1 - pairSum x A (W \ A)) ≤ cutSum x W := by
  have hd : Disjoint A (W \ A) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  have he := cutSum_add_cutSum_of_disjoint x hd
  rw [union_sdiff_of_subset ha] at he
  linarith only [he,hx.2.2 A hne hp]

/-- If B is disjoint from A, its deficit is bounded by half the
    excess on the other side of A. The old root witnesses nonemptiness. -/
theorem other_side (hx : x ∈ subtourLP n) (hb : B ⊆ W) (hne : B.Nonempty)
    (hd : Disjoint A B) (hout : ∃ r ∈ W, r ∉ A ∧ r ∉ B) :
    2 * (1 - pairSum x B (W \ B)) ≤ cutSum x (W \ A) - 2 := by
  obtain ⟨r,hr,ra,rb⟩ := hout
  obtain ⟨b,hb'⟩ := hne
  have hi : B ⊆ W \ A := fun _ h => mem_sdiff.mpr ⟨hb h,fun k => disjoint_left.mp hd k h⟩
  have he := remove_shore hx hi ⟨b,hb'⟩ (fun e => rb (e.symm ▸ mem_univ r))
  have hm := pair_right_mono hx.1 B (show (W \ A) \ B ⊆ W \ B from
    fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩)
  have hcut := hx.2.2 ((W \ A) \ B) ⟨r,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hr,ra⟩,rb⟩⟩
    (fun e => (mem_sdiff.mp (e.symm ▸ mem_univ b : b ∈ (W \ A) \ B)).2 hb')
  linarith only [he,hm,hcut]

/-- Applied to disjoint maximizers on the two chains with W the
    complement of the wall, this gives d_L + d_R ≤ e/2. -/
theorem two_deficits (hx : x ∈ subtourLP n) (ha : A ⊆ W) (hb : B ⊆ W)
    (hne : A.Nonempty) (hne' : B.Nonempty) (hd : Disjoint A B)
    (hout : ∃ r ∈ W, r ∉ A ∧ r ∉ B) :
    (1 - pairSum x A (W \ A)) + (1 - pairSum x B (W \ B)) ≤ (cutSum x W - 2)/2 := by
  obtain ⟨r,hr,ra,rb⟩ := hout
  have he := remove_shore hx ha hne (fun e => ra (e.symm ▸ mem_univ r))
  linarith only [he,other_side hx hb hne' hd ⟨r,hr,ra,rb⟩]

theorem to_wall (hx : x ∈ subtourLP n) (ha : A ⊆ W) (hne : A.Nonempty)
    (hp : A ≠ univ) (hshort : pairSum x A (W \ A) < 1) :
    1 < pairSum x A Wᶜ := by
  have he : Aᶜ = Wᶜ ∪ (W \ A) := by
    ext i
    have h : i ∈ A → i ∈ W := fun hi => ha hi
    simp only [mem_compl,mem_union,mem_sdiff]
    tauto
  have hd : Disjoint Wᶜ (W \ A) :=
    disjoint_left.mpr fun _ hi hj => mem_compl.mp hi (mem_sdiff.mp hj).1
  have hcut := hx.2.2 A hne hp
  rw [cutSum_eq_pairSum, he, pairSum_union_right x A hd] at hcut
  linarith only [hshort,hcut]

/-- Three pairwise disjoint sides each sending more than one to a wall
    would exceed its entire cut if its excess is at most one. -/
theorem no_three (hx : x ∈ subtourLP n) (he : cutSum x W ≤ 3)
    (ha : A ⊆ W) (hb : B ⊆ W) (hc : C ⊆ W)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hA : 1 < pairSum x A Wᶜ) (hB : 1 < pairSum x B Wᶜ) (hC : 1 < pairSum x C Wᶜ) :
    False := by
  have hh : A ∪ B ∪ C ⊆ W := union_subset (union_subset ha hb) hc
  have hm := pair_right_mono hx.1 Wᶜ hh
  rw [pairSum_comm x Wᶜ, pairSum_comm x Wᶜ, ← cutSum_eq_pairSum,
    pairSum_union_left x _ (disjoint_union_left.mpr ⟨hac,hbc⟩),
    pairSum_union_left x _ hab] at hm
  linarith only [he,hm,hA,hB,hC]


/-- The family of admissible inners splits into two inclusion chains
    separated by the maximum of the first chain. The second can be
    empty. This uses the small-excess hypothesis of rule (iii) in Section 8.2. -/
theorem two_chains (hx : x ∈ subtourLP n) (he : cutSum x W ≤ 3)
    (r : Fin n) (hr : r ∈ W) (F : Finset (Finset (Fin n))) (hf : F.Nonempty)
    (ok : ∀ S ∈ F, S ⊆ W ∧ S.Nonempty ∧ r ∉ S ∧ pairSum x S (W \ S) < 1) :
    ∃ A ∈ F, (∀ S ∈ F, S ⊆ A ∨ Disjoint S A) ∧
      ∀ B ∈ F, ∀ C ∈ F, (B ⊆ A ↔ C ⊆ A) → B ⊆ C ∨ C ⊆ B := by
  have lam : ∀ S ∈ F, ∀ T ∈ F, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
    intro S hs T ht
    by_contra! h
    obtain ⟨hi,_,ho,hd⟩ := ok S hs
    obtain ⟨hj,_,hp,hk⟩ := ok T ht
    have hm := four_parts hx hi hj h.1 h.2.1 h.2.2 ⟨r,hr,ho,hp⟩
    linarith only [he,hm,hd,hk]
  obtain ⟨A,ha,hmax⟩ := exists_max_image F Finset.card hf
  have side : ∀ S ∈ F, S ⊆ A ∨ Disjoint S A := by
    intro S hs
    rcases lam S hs A ha with hd | hi | hi
    · exact .inr hd
    · exact .inl hi
    · exact .inl (eq_of_subset_of_card_le hi (hmax S hs)).ge
  have big : ∀ S ∈ F, 1 < pairSum x S Wᶜ := by
    intro S hs
    obtain ⟨hi,hn,ho,hd⟩ := ok S hs
    exact to_wall hx hi hn (fun e => ho (e.symm ▸ mem_univ r)) hd
  refine ⟨A,ha,side,?_⟩
  intro B hb C hc hsame
  rcases lam B hb C hc with hd | h
  · exfalso
    obtain ⟨hi,hn,ho,hd'⟩ := ok A ha
    obtain ⟨i,hi'⟩ := hn
    have hB := (ok B hb).1
    have hC := (ok C hc).1
    by_cases hba : B ⊆ A
    · have hca := hsame.mp hba
      have hp : W \ A ≠ univ := fun e =>
        (mem_sdiff.mp (e.symm ▸ mem_univ i : i ∈ W \ A)).2 hi'
      have hh : W \ (W \ A) = A := by
        ext j
        have hij : j ∈ A → j ∈ W := fun h => hi h
        simp only [mem_sdiff]
        tauto
      have hshort : pairSum x (W \ A) (W \ (W \ A)) < 1 := by
        rw [hh,pairSum_comm]
        exact hd'
      have hbig := to_wall hx sdiff_subset ⟨r,mem_sdiff.mpr ⟨hr,ho⟩⟩ hp hshort
      exact no_three hx he hB hC sdiff_subset hd
        (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (hba h))
        (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (hca h))
        (big B hb) (big C hc) hbig
    · exact no_three hx he hB hC hi hd ((side B hb).resolve_left hba)
        ((side C hc).resolve_left (mt hsame.mpr hba)) (big B hb) (big C hc) (big A ha)
  · exact h


theorem one_deficit (hx : x ∈ subtourLP n) (ha : A ⊆ W) (hne : A.Nonempty)
    (hout : ∃ r ∈ W, r ∉ A) :
    1 - pairSum x A (W \ A) ≤ (cutSum x W - 2)/2 := by
  obtain ⟨r,hr,ra⟩ := hout
  obtain ⟨a,ha'⟩ := hne
  have hcut := hx.2.2 (W \ A) ⟨r,mem_sdiff.mpr ⟨hr,ra⟩⟩
    (fun e => (mem_sdiff.mp (e.symm ▸ mem_univ a : a ∈ W \ A)).2 ha')
  have he := remove_shore hx ha ⟨a,ha'⟩ (fun e => ra (e.symm ▸ mem_univ r))
  linarith only [he,hcut]

/-- Choose the two actual maximal deficits, with zero for an absent
    second chain. For each inner the opposite maximum is at most half
    the excess of its complementary side in the induced graph. -/
theorem chain_budgets (hx : x ∈ subtourLP n) (he : cutSum x W ≤ 3)
    (r : Fin n) (hr : r ∈ W) (F : Finset (Finset (Fin n))) (hf : F.Nonempty)
    (ok : ∀ S ∈ F, S ⊆ W ∧ S.Nonempty ∧ r ∉ S ∧ pairSum x S (W \ S) < 1) :
    ∃ A ∈ F, ∃ dL dR : ℝ, 0 < dL ∧ 0 ≤ dR ∧ dL + dR ≤ (cutSum x W - 2)/2 ∧
      (∀ B ∈ F, ∀ C ∈ F, (B ⊆ A ↔ C ⊆ A) → B ⊆ C ∨ C ⊆ B) ∧
      (∀ B ∈ F, B ⊆ A → 1 - pairSum x B (W \ B) ≤ dL ∧
        2 * dR ≤ cutSum x (W \ B) - 2) ∧
      (∀ B ∈ F, ¬ B ⊆ A → 1 - pairSum x B (W \ B) ≤ dR ∧
        2 * dL ≤ cutSum x (W \ B) - 2) := by
  obtain ⟨A,ha,side,chains⟩ := two_chains hx he r hr F hf ok
  let d (S : Finset (Fin n)) := 1 - pairSum x S (W \ S)
  have hd (S) (hs : S ∈ F) : 0 < d S := sub_pos.mpr (ok S hs).2.2.2
  obtain ⟨L,hl,hL⟩ := exists_max_image (F.filter (· ⊆ A)) d
    ⟨A,mem_filter.mpr ⟨ha,Subset.rfl⟩⟩
  obtain ⟨lf,la⟩ := mem_filter.mp hl
  obtain ⟨lw,ln,lr,_⟩ := ok L lf
  by_cases hh : (F.filter fun S => ¬S ⊆ A).Nonempty
  · obtain ⟨R,hr',hR⟩ := exists_max_image _ d hh
    obtain ⟨rf,ra⟩ := mem_filter.mp hr'
    obtain ⟨rw,rn,rr,_⟩ := ok R rf
    have hda := (side R rf).resolve_left ra
    have dis : Disjoint L R := (hda.mono_right la).symm
    refine ⟨A,ha,d L,d R,hd L lf,(hd R rf).le,
      two_deficits hx lw rw ln rn dis ⟨r,hr,lr,rr⟩,chains,?_,?_⟩
    · intro B hb ba
      exact ⟨hL B (mem_filter.mpr ⟨hb,ba⟩), other_side hx rw rn (hda.mono_right ba).symm
        ⟨r,hr,(ok B hb).2.2.1,rr⟩⟩
    · intro B hb ba
      exact ⟨hR B (mem_filter.mpr ⟨hb,ba⟩), other_side hx lw ln
        (((side B hb).resolve_left ba).mono_right la) ⟨r,hr,(ok B hb).2.2.1,lr⟩⟩
  · refine ⟨A,ha,d L,0,hd L lf,le_rfl,?_,chains,?_,?_⟩
    · rw [add_zero]
      exact one_deficit hx lw ln ⟨r,hr,lr⟩
    · intro B hb ba
      obtain ⟨_,⟨b,bb⟩,br,_⟩ := ok B hb
      have hc := hx.2.2 (W \ B) ⟨r,mem_sdiff.mpr ⟨hr,br⟩⟩
        (fun e => (mem_sdiff.mp (e.symm ▸ mem_univ b : b ∈ W \ B)).2 bb)
      exact ⟨hL B (mem_filter.mpr ⟨hb,ba⟩),by linarith only [hc]⟩
    · exact fun B hb ba => (hh ⟨B,mem_filter.mpr ⟨hb,ba⟩⟩).elim

end Deficits

end Reservations.Twins
