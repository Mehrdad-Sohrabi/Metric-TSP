import Reservations.InterleavedAttachments

/-!
# Attachments restored in any order among the ordinary removals

`Plan.Interleaved` restores its attachments in index order (`pos` monotone). For connectors,
the index order is the decision order: a connector of a higher region is decided first. The
paper restores in insertion order instead, lower sites first, and a member of a higher site
may contain a lower site, whose reserved link is then needed to join that member.

`Plan.Ranked` places attachment `i` after the ordinary removals `j` with `j < pos i`, and
orders the attachments by `(pos i, rank i)` lexicographically, for arbitrary `pos` and `rank`
(the restoration order is independent of the index order):

* the endpoint sets of attachment `i` are joined in the core, the attachments restored before
  it (`rankedBefore`) and both links of the ordinary removals before it (`joined`);
* the three parts of ordinary removal `j` are joined in the core, the attachments with
  `pos i ≤ j` and both links of the earlier ordinary removals (`parts`).

`Ranked.restore` is the simultaneous restoration and `Ranked.tour` the reservation tour,
with the bound of `Interleaved.tour`. Every `Attachments` is ranked (`Attachments.toRanked`,
all attachments first, in index order).
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 4000000
variable {n m k : ℕ} {c x : Vec n}

/-- The attachments restored before attachment `i`, in the order `(pos, rank)`. -/
def rankedBefore (pos rank : Fin k → ℕ) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun i' => toLex (pos i', rank i') < toLex (pos i, rank i)

/-- Attachments restored in any order among the ordinary removals of a plan. -/
structure Ranked (P : Plan n m) (k : ℕ) where
  core : Edges n
  edge : Fin k → Label n
  U : Fin k → Finset (Fin n)
  A : Fin k → Finset (Fin n)
  B : Fin k → Finset (Fin n)
  S : Fin k → Finset (Label n)
  pos : Fin k → ℕ
  rank : Fin k → ℕ
  base : P.G = core + copies univ edge
  joined : ∀ i, Joined (core + copies (rankedBefore pos rank i) edge +
      copies (univ.filter fun j : Fin m => j.val < pos i) P.a +
      copies (univ.filter fun j : Fin m => j.val < pos i) P.b) (A i) ∧
    Joined (core + copies (rankedBefore pos rank i) edge +
      copies (univ.filter fun j : Fin m => j.val < pos i) P.a +
      copies (univ.filter fun j : Fin m => j.val < pos i) P.b) (B i)
  parts : ∀ j : Fin m,
    Joined (core + copies (univ.filter fun i : Fin k => pos i ≤ j.val) edge +
      copies (Iio j) P.a + copies (Iio j) P.b) (P.U j) ∧
    Joined (core + copies (univ.filter fun i : Fin k => pos i ≤ j.val) edge +
      copies (Iio j) P.a + copies (Iio j) P.b) (P.W j) ∧
    Joined (core + copies (univ.filter fun i : Fin k => pos i ≤ j.val) edge +
      copies (Iio j) P.a + copies (Iio j) P.b) (P.C j)
  link : ∀ i, Links (A i) (B i) (edge i)
  allow : ∀ i e, e ∈ S i → Links (A i) (B i) e

namespace Ranked
variable {P : Plan n m} (E : Ranked P k) {K R : Fin m → Label n}

def keep (K : Fin m → Label n) := E.core + copies univ K

def restoreSet := Sum.elim E.S P.S

def restored (K rep : Fin m → Label n) (J : Finset (Label n)) :=
  E.keep K + J.val + copies (missed univ E.restoreSet J) (Sum.elim E.edge rep)

def forbidden (x : Vec n) (i : Fin k) := ∑ e ∈ cutEdges (E.U i) \ E.S i, x e

def benefit (x d : Vec n) (i : Fin k) := d (E.edge i) - d (E.edge i) * E.forbidden x i

def OddTests (K : Fin m → Label n) :=
  (∀ i, Odd (crossings (P.U i) (E.keep K))) ∧ (∀ i, Odd (crossings (E.U i) (E.keep K)))

/-- The deficit of attachment `i` at rate `z`, as `Connectors.deficit`. -/
def deficit (x : Vec n) (i : Fin k) (z : ℝ) :=
  1 + z + (cutSum x (E.U i)-2) - ∑ e ∈ E.S i, x e

theorem forbidden_eq (x : Vec n) (z : ℝ) {i : Fin k} (h : E.S i ⊆ cutEdges (E.U i)) :
    E.forbidden x i = 1-z+E.deficit x i z := by
  rw [forbidden,sum_sdiff_eq_sub h,deficit]
  unfold cutSum
  ring

/-- The restoration order: attachment `i` has key `(2 pos i, rank i)`, ordinary removal `j`
has key `(2 j + 1, 0)`. -/
def key : Fin k ⊕ Fin m → ℕ ×ₗ ℕ
  | .inl i => toLex (2 * E.pos i, E.rank i)
  | .inr j => toLex (2 * j.val + 1, 0)

theorem key_att_att {i i' : Fin k} (h : i' ∈ rankedBefore E.pos E.rank i) :
    E.key (.inl i') < E.key (.inl i) := by
  have h' := (mem_filter.mp h).2
  simp only [key]
  rcases Prod.Lex.lt_iff.mp h' with hp|⟨hp,hr⟩
  · exact Prod.Lex.lt_iff.mpr (.inl (by simp at hp ⊢; omega))
  · exact Prod.Lex.lt_iff.mpr (.inr ⟨by simp at hp ⊢; omega,by simpa using hr⟩)

theorem key_ord_att {i : Fin k} {j : Fin m} (h : j.val < E.pos i) :
    E.key (.inr j) < E.key (.inl i) := by
  simp only [key]
  exact Prod.Lex.lt_iff.mpr (.inl (by simp; omega))

theorem key_att_ord {i : Fin k} {j : Fin m} (h : E.pos i ≤ j.val) :
    E.key (.inl i) < E.key (.inr j) := by
  simp only [key]
  exact Prod.Lex.lt_iff.mpr (.inl (by simp; omega))

theorem key_ord_ord {j j' : Fin m} (h : j' < j) : E.key (.inr j') < E.key (.inr j) := by
  simp only [key]
  have h' : j'.val < j.val := h
  exact Prod.Lex.lt_iff.mpr (.inl (by simp; omega))

/-- **Simultaneous restoration, in any order.** -/
theorem restore (hs : P.swapped K R) (rep : Fin m → Label n)
    (hr : ∀ j, rep j = R j ∨ rep j ∈ P.S j) (J : Finset (Label n)) :
    (support (E.restored K rep J)).Connected := by
  classical
  have hc : (support (E.core + copies univ E.edge + copies univ K + copies univ R)).Connected := by
    rw [← E.base,add_assoc,copies_swap _ _ _ _ hs,← add_assoc]
    exact P.connected
  have : Nonempty (Fin n) := hc.nonempty
  refine ⟨?_⟩
  intro a b
  by_contra bad
  let M := E.restored K rep J
  let A := univ.filter (fun v => (support M).Reachable a v)
  have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  have hb : b ∉ A := fun h => bad (mem_filter.mp h).2
  have miss : ∀ e ∈ M, e ∉ cutEdges A := by
    intro e he he'
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he'
    have huv : u ≠ v := fun eq => mem_compl.mp hv (eq ▸ hu)
    have adj : (support M).Adj u v := ⟨he,huv⟩
    exact mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans adj.reachable⟩)
  have mcore : ∀ e ∈ E.core, e ∉ cutEdges A := fun e he =>
    miss e (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inl he))))))
  have mk : ∀ j, K j ∉ cutEdges A := fun j =>
    miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))))))
  have mJ : ∀ e ∈ J, e ∉ cutEdges A := fun e he =>
    miss e (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_val.mpr he)))))
  have mmiss : ∀ w ∈ missed univ E.restoreSet J, Sum.elim E.edge rep w ∉ cutEdges A :=
    fun w hw => miss _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨w,hw,rfl⟩)))
  let cr : Fin k ⊕ Fin m → Prop :=
    fun w => Sum.elim (fun i => E.edge i ∈ cutEdges A) (fun j => R j ∈ cutEdges A) w
  obtain ⟨walk⟩ := hc.preconnected a b
  obtain ⟨dart, -, hu, hv⟩ := walk.exists_boundary_dart {v | v ∈ A} ha hb
  have hcross : s(dart.fst,dart.snd) ∈ cutEdges A :=
    mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr hv,rfl⟩
  have hmem : s(dart.fst,dart.snd) ∈ E.core + copies univ E.edge + copies univ K +
      copies univ R := dart.adj.1
  have some : (univ.filter cr).Nonempty := by
    simp only [Multiset.mem_add] at hmem
    rcases hmem with ((hf|he)|hk)|hd
    · exact False.elim (mcore _ hf hcross)
    · obtain ⟨i,_,h⟩ := mem_copies.mp he
      exact ⟨.inl i,mem_filter.mpr ⟨mem_univ _,by simp only [cr,Sum.elim_inl]; rw [h]; exact hcross⟩⟩
    · obtain ⟨j,_,h⟩ := mem_copies.mp hk
      exact False.elim (mk j (h.symm ▸ hcross))
    · obtain ⟨j,_,h⟩ := mem_copies.mp hd
      exact ⟨.inr j,mem_filter.mpr ⟨mem_univ _,by simp only [cr,Sum.elim_inr]; rw [h]; exact hcross⟩⟩
  obtain ⟨w,hw,hmin⟩ := exists_min_image (univ.filter cr) E.key some
  have below : ∀ w', E.key w' < E.key w → ¬ cr w' := fun w' hlt hcr =>
    not_le.mpr hlt (hmin w' (mem_filter.mpr ⟨mem_univ _,hcr⟩))
  have hwcr : cr w := (mem_filter.mp hw).2
  have ordinary_before : ∀ j : Fin m, E.key (.inr j) < E.key w →
      P.a j ∉ cutEdges A ∧ P.b j ∉ cutEdges A := by
    intro j hj
    have hn : R j ∉ cutEdges A := fun h => below (.inr j) hj (by simpa [cr] using h)
    rcases hs j with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [← h1,← h2]
      exact ⟨mk j,hn⟩
    · rw [← h1,← h2]
      exact ⟨hn,mk j⟩
  rcases w with i|j
  · have prev : ∀ f ∈ E.core + copies (rankedBefore E.pos E.rank i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b, f ∉ cutEdges A := by
      intro f hf
      rcases Multiset.mem_add.mp hf with hf|hf
      · rcases Multiset.mem_add.mp hf with hf|hf
        · rcases Multiset.mem_add.mp hf with hf|hf
          · exact mcore f hf
          · obtain ⟨i',hi',rfl⟩ := mem_copies.mp hf
            exact fun h => below (.inl i') (E.key_att_att hi') (by simpa [cr] using h)
        · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
          exact (ordinary_before j (E.key_ord_att (mem_filter.mp hj).2)).1
      · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
        exact (ordinary_before j (E.key_ord_att (mem_filter.mp hj).2)).2
    have crossi : E.edge i ∈ cutEdges A := by simpa [cr] using hwcr
    have allcross : ∀ e ∈ E.S i, e ∈ cutEdges A := fun e he =>
      Attachments.same_cut (E.joined i).1 (E.joined i).2 prev (E.link i) (E.allow i e he) crossi
    by_cases hm : Disjoint J (E.S i)
    · have hmiss : Sum.inl i ∈ missed univ E.restoreSet J := mem_filter.mpr ⟨mem_univ _,hm⟩
      exact mmiss _ hmiss crossi
    · obtain ⟨e,heJ,heS⟩ := not_disjoint_iff.mp hm
      exact mJ e heJ (allcross e heS)
  · have prev : ∀ f ∈ E.core + copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b, f ∉ cutEdges A := by
      intro f hf
      simp only [Multiset.mem_add,mem_copies,mem_Iio,mem_filter,mem_univ,true_and] at hf
      rcases hf with ((hf|⟨i,hi,rfl⟩)|⟨j',hj',rfl⟩)|⟨j',hj',rfl⟩
      · exact mcore f hf
      · exact fun h => below (.inl i) (E.key_att_ord hi) (by simpa [cr] using h)
      · exact (ordinary_before j' (E.key_ord_ord hj')).1
      · exact (ordinary_before j' (E.key_ord_ord hj')).2
    obtain ⟨hu',hw',hc'⟩ := E.parts j
    have hjA : R j ∈ cutEdges A := by simpa [cr] using hwcr
    have cross : ∀ e ∈ P.S j, e ∈ cutEdges A := by
      intro e he
      apply triangle_test hu' hw' hc' prev (P.pair j) (P.second j) (P.allowed j e he)
      rcases hs j with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [← h1,← h2]
        exact .inr ⟨hjA,mk j⟩
      · rw [← h1,← h2]
        exact .inl ⟨hjA,mk j⟩
    have hjMiss : Sum.inr j ∈ missed univ E.restoreSet J := by
      refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
      intro e heJ heS
      exact mJ e heJ (cross e heS)
    apply mmiss _ hjMiss
    exact (hr j).elim (fun eq => by simp only [Sum.elim_inr]; rw [eq]; exact hjA)
      (fun h => by simp only [Sum.elim_inr]; exact cross _ h)

theorem loopless (e) (he : e ∈ E.core) : ¬e.IsDiag :=
  P.loopless _ (by rw [E.base]; exact Multiset.mem_add.mpr (.inl he))

theorem reserved (i : Fin k) : ¬(E.edge i).IsDiag :=
  P.loopless _ (by rw [E.base]; exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩)))

/-- **The reservation tour of ranked attachments**, with the bound of `Attachments.tour`. -/
theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (hs : P.swapped K R) (ho : E.OddTests K) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        ∑ i, E.benefit x d i) := by
  let rep := fun i => if d (R i) ≤ d (P.alt i) then R i else P.alt i
  let bound := fun i => min (d (R i)) (d (P.alt i))
  have hF : ∀ e ∈ E.keep K, ¬ e.IsDiag := by
    intro e he
    rcases Multiset.mem_add.mp he with he|he
    · exact E.loopless _ he
    obtain ⟨i,_,rfl⟩ := mem_copies.mp he
    exact P.no_loop i ((hs i).elim (fun h => .inl h.1) (fun h => .inr (.inl h.1)))
  have hr : ∀ i, rep i = R i ∨ rep i = P.alt i := by
    intro i
    unfold rep
    split <;> simp
  have hr' : ∀ i ∈ univ, ¬ (rep i).IsDiag := by
    intro i _
    apply P.no_loop i
    rcases hr i with hi|hi
    · rw [hi]
      exact (hs i).elim (fun h => .inr (.inl h.2)) (fun h => .inl h.2)
    · exact .inr (.inr hi)
  have hb : ∀ i ∈ univ, c (rep i) ≤ bound i := by
    intro i _
    refine (hd _).trans_eq ?_
    unfold rep bound
    split
    · exact (min_eq_left (by assumption)).symm
    · exact (min_eq_right (le_of_not_ge (by assumption))).symm
  let allPrice := Sum.elim (fun i => d (E.edge i)) bound
  have h := reservation hn hc hx (E.keep K) univ (Sum.elim E.edge R)
    (Sum.elim E.edge rep) (Sum.elim E.U P.U) E.restoreSet allPrice hF
    (by rintro (i|i) _; exact E.reserved i; exact hr' i (mem_univ _))
    (by rintro (i|i) _; exact hd _; exact hb i (mem_univ _))
    (by rintro (i|i) _; exact ho.2 i; exact ho.1 i)
    (fun J _ _ => E.restore hs rep (fun i =>
      (hr i).imp_right (fun (eq : rep i = P.alt i) => eq.symm ▸ P.cheap i)) J)
  have eq : P.full = P.G + copies univ K + copies univ R := by
    rw [add_assoc, copies_swap _ _ _ _ hs, ← add_assoc]
    rfl
  have hsum : (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) ≤
      ∑ i, (d (R i) - bound i * ∑ e ∈ cutEdges (P.U i) \ P.S i, x e) := by
    refine sum_le_sum fun i _ => ?_
    have hEq : d (R i) - bound i * (∑ e ∈ cutEdges (P.U i) \ P.S i, x e) =
        save (P.rate x i) (d (P.alt i)) (d (R i)) := by
      unfold rate bound save
      ring
    rw [hEq]
    rcases hs i with ⟨_,h⟩|⟨_,h⟩
    · rw [h]; exact min_le_right _ _
    · rw [h]; exact min_le_left _ _
  obtain ⟨v,w,hw,ht⟩ := h
  refine ⟨v,w,hw,ht.trans ?_⟩
  rw [eq,E.base,cost_add c _ (copies univ _),cost_copies,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  dsimp only [Sum.elim_inl,Sum.elim_inr,restoreSet,allPrice]
  rw [sum_sub_distrib] at hsum
  simp only [cost_add,cost_copies,sum_sub_distrib,benefit,forbidden]
  have hh := cost_mono c d hd (E.keep K)
  simp only [keep,cost_add,cost_copies] at hh ⊢
  linarith only [hsum,hh]

end Ranked

theorem rankedBefore_zero (rank : Fin k → ℕ) (i : Fin k) :
    rankedBefore (fun _ => 0) rank i = univ.filter fun i' => rank i' < rank i := by
  ext i'
  simp only [rankedBefore,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    rcases Prod.Lex.lt_iff.mp h with hp|⟨_,hr⟩
    · exact absurd hp (lt_irrefl _)
    · exact hr
  · intro h
    exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,h⟩)

/-- Every `Attachments` is ranked, with all its attachments first in index order. -/
def Attachments.toRanked {P : Plan n m} (E : Attachments P k) : Ranked P k where
  core := E.core
  edge := E.edge
  U := E.U
  A := E.A
  B := E.B
  S := E.S
  pos := fun _ => 0
  rank := fun i => i.val
  base := E.base
  joined := fun i => by
    have h : (univ.filter fun j : Fin m => j.val < 0) = ∅ := by
      ext j
      simp
    have h' : rankedBefore (fun _ : Fin k => 0) (fun i : Fin k => i.val) i = Iio i := by
      rw [rankedBefore_zero]
      ext i'
      simp only [mem_filter,mem_univ,true_and,mem_Iio]
      exact Fin.lt_def.symm
    rw [h,h']
    simpa [copies] using E.joined i
  parts := fun j => by
    have h : (univ.filter fun i : Fin k => (0:ℕ) ≤ j.val) = univ := by
      ext i
      simp
    rw [h,← E.base]
    exact P.parts j
  link := E.link
  allow := E.allow

end Reservations.Incidence.Plan
