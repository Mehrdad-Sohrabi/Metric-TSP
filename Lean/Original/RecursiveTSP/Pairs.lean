import RecursiveTSP.Pricing
import RecursiveTSP.Budget

/-!
# Recursive pair removal

Index sites by restoration order, the reverse of removal order. At site i
the two candidate copies aᵢ and bᵢ join U to V and V to C₀ respectively.
Earlier sites in restoration order do not change parity at U. For each
site choose which copy to set aside so that the remaining graph crosses
its test shore oddly. The order also permits proving simultaneous
restoration on every join by the first reserved edge crossing a cut.

`PairPlan.tour` uses the original cost scale. Its inputs include the
geometric data, the LP mass bound for each forbidden set, and the bound on
the cost of the full graph. The reservation choices, odd tests, join,
restoration, and final Hamiltonian cycle are constructed in the proof.
-/

namespace RecursiveTSP.Pricing

open TSPGap Finset

variable {n m : ℕ} {c x : Sym2 (Fin n) → ℝ} {p : Fin m → Price.Removal}

private theorem insert_copies (D : Finset (Fin m)) (i : Fin m) (hi : i ∉ D)
    (a : Fin m → Sym2 (Fin n)) :
    copies (insert i D) a = a i ::ₘ copies D a := by
  rw [copies, insert_val_of_notMem hi, Multiset.map_cons]
  rfl

private theorem change_copy {D : Finset (Fin m)} {i : Fin m} (hi : i ∈ D)
    (a : Fin m → Sym2 (Fin n)) (e : Sym2 (Fin n)) :
    copies D (Function.update a i e) = e ::ₘ copies (D.erase i) a := by
  calc
    _ = copies (insert i (D.erase i)) (Function.update a i e) := by rw [insert_erase hi]
    _ = _ := by
      rw [insert_copies _ _ (notMem_erase _ _), Function.update_self]
      congr 1
      exact Multiset.map_congr rfl (fun j hj =>
        Function.update_of_ne (mem_erase.mp (mem_val.mp hj)).1 _ _)

private theorem crossings_cons (S : Finset (Fin n)) (F : Edges n) (e : Sym2 (Fin n)) :
    crossings S (e ::ₘ F) = (if e ∈ cutEdges S then 1 else 0) + crossings S F := by
  simp only [crossings, Multiset.filter_cons]
  split_ifs <;> simp [add_comm]

/-- The parity choice works for any base multigraph. An edge of a lower
index is allowed to change none of the higher-index shores. -/
theorem choose_pairs (G : Edges n) (a b : Fin m → Sym2 (Fin n))
    (U : Fin m → Finset (Fin n))
    (ha : ∀ i, a i ∈ cutEdges (U i)) (hb : ∀ i, b i ∉ cutEdges (U i))
    (horder : ∀ i j, i < j → a i ∉ cutEdges (U j) ∧ b i ∉ cutEdges (U j))
    (D : Finset (Fin m)) :
    ∃ K R : Fin m → Sym2 (Fin n),
      (∀ i ∈ D, (K i = a i ∧ R i = b i) ∨ (K i = b i ∧ R i = a i)) ∧
      ∀ i ∈ D, Odd (crossings (U i) (G + copies D K)) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with he | hne
    · subst D
      exact ⟨a, b, by simp, by simp⟩
    let i := D.min' hne
    have hi : i ∈ D := D.min'_mem hne
    obtain ⟨K, R, hKR, hodd⟩ := ih (D.erase i) (erase_ssubset hi)
    let F := G + copies (D.erase i) K
    obtain ⟨k, r, hkr, hki⟩ : ∃ k r : Sym2 (Fin n),
        ((k = a i ∧ r = b i) ∨ (k = b i ∧ r = a i)) ∧ Odd (crossings (U i) (k ::ₘ F)) := by
      by_cases h : Odd (crossings (U i) F)
      · refine ⟨b i, a i, .inr ⟨rfl, rfl⟩, ?_⟩
        rwa [crossings_cons, ite_eq_right (hb i), zero_add]
      · refine ⟨a i, b i, .inl ⟨rfl, rfl⟩, ?_⟩
        rw [crossings_cons, ite_eq_left (ha i), Nat.odd_iff]
        rw [Nat.odd_iff] at h
        omega
    refine ⟨Function.update K i k, Function.update R i r, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j; simpa using hkr
      · rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact hKR j (mem_erase.mpr ⟨hji, hj⟩)
    · intro j hj
      rw [change_copy hi, Multiset.add_cons]
      by_cases hji : j = i
      · subst j; exact hki
      have hij : i < j := lt_of_le_of_ne (D.min'_le _ hj) (Ne.symm hji)
      have hk : k ∉ cutEdges (U j) := by
        rcases hkr with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact (horder i j hij).1
        · exact (horder i j hij).2
      rw [crossings_cons, ite_eq_right hk, zero_add]
      exact hodd j (mem_erase.mpr ⟨hji, hj⟩)

theorem copies_swap (a b K R : Fin m → Sym2 (Fin n))
    (hp : ∀ i, (K i = a i ∧ R i = b i) ∨ (K i = b i ∧ R i = a i))
    (D : Finset (Fin m)) :
    copies D K + copies D R = copies D a + copies D b := by
  induction D using Finset.induction_on with
  | empty => simp [copies]
  | insert i D h ih =>
    simp only [insert_copies D i h, Multiset.cons_add, Multiset.add_cons, ih]
    rcases hp i with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [ha, hb]
    · rw [ha, hb, Multiset.cons_swap]

/-- There is a link between the two prescribed pieces. -/
def Links (A B : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)

/-- The graph of the base edges and both links of every earlier site. -/
def before (G : Edges n) (a b : Fin m → Sym2 (Fin n)) (i : Fin m) : Edges n :=
  G + copies (Iio i) a + copies (Iio i) b

/-- The local connectivity data at the time of restoration. -/
def Joined (F : Edges n) (A : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, (support F).Reachable u v

theorem Joined.same_side {F : Edges n} {A : Finset (Fin n)} (h : Joined F A)
    {S : Finset (Fin n)} (hmiss : ∀ e ∈ F, e ∉ cutEdges S)
    {u v : Fin n} (hu : u ∈ A) (hv : v ∈ A) : u ∈ S ↔ v ∈ S := by
  suffices hside : ∀ a ∈ A, ∀ b ∈ A, a ∈ S → b ∈ S from
    ⟨hside u hu v hv, hside v hv u hu⟩
  intro a ha b hb haS
  by_contra hbS
  obtain ⟨q⟩ := h a ha b hb
  obtain ⟨d, -, h1, h2⟩ := q.exists_boundary_dart {v | v ∈ S} haS hbS
  exact hmiss s(d.fst, d.snd) d.adj.1
    (mem_cutEdges_iff''.mpr ⟨_, h1, _, mem_compl.mpr h2, rfl⟩)

private theorem cut_pair {S : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ cutEdges S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  simp only [mem_cutEdges_iff'', mem_compl, Sym2.eq_iff]
  aesop

/-- A triangle of links between three already connected pieces. If just
one of the prescribed links crosses S, the replacement link also crosses. -/
theorem triangle_test {G : Edges n} {A V C S : Finset (Fin n)}
    (hu : Joined G A) (hv : Joined G V) (hw : Joined G C)
    (hmiss : ∀ e ∈ G, e ∉ cutEdges S)
    {a b f : Sym2 (Fin n)}
    (ha : Links A V a) (hb : Links V C b) (hf : Links A C f)
    (hsep : (a ∈ cutEdges S ∧ b ∉ cutEdges S) ∨ (b ∈ cutEdges S ∧ a ∉ cutEdges S)) :
    f ∈ cutEdges S := by
  obtain ⟨x, hx, y, hy, rfl⟩ := ha
  obtain ⟨z, hz, t, ht, rfl⟩ := hb
  obtain ⟨u, hu', w, hw', rfl⟩ := hf
  have h1 := hu.same_side hmiss hx hu'
  have h2 := hv.same_side hmiss hy hz
  have h3 := hw.same_side hmiss ht hw'
  simp only [cut_pair, h1, h2, h3] at hsep ⊢
  tauto

/-- Geometry and cost data supplied by the ordered removals. The graph G
contains all edges except for the two candidate copies per site. It
includes the extra attachments of components other than C₀. -/
structure PairGeometry (c x : Sym2 (Fin n) → ℝ) (p : Fin m → Price.Removal) where
  G : Edges n
  a : Fin m → Sym2 (Fin n)
  b : Fin m → Sym2 (Fin n)
  U : Fin m → Finset (Fin n)
  V : Fin m → Finset (Fin n)
  C₀ : Fin m → Finset (Fin n)
  B : Fin m → Finset (Sym2 (Fin n))
  uv : ∀ i, Disjoint (U i) (V i)
  uc : ∀ i, Disjoint (U i) (C₀ i)
  vc : ∀ i, Disjoint (V i) (C₀ i)
  linkA : ∀ i, Links (U i) (V i) (a i)
  linkB : ∀ i, Links (V i) (C₀ i) (b i)
  allowed : ∀ i, ∀ e ∈ cutEdges (U i), e ∉ B i → Links (U i) (C₀ i) e
  earlier : ∀ i j, i < j → a i ∉ cutEdges (U j) ∧ b i ∉ cutEdges (U j)
  pieces : ∀ i, Joined (before G a b i) (U i) ∧
    Joined (before G a b i) (V i) ∧ Joined (before G a b i) (C₀ i)
  loopless : ∀ e ∈ G, ¬ e.IsDiag
  connected : (support (G + copies univ a + copies univ b)).Connected
  floorA : ∀ i, (p i).s ≤ c (a i)
  floorB : ∀ i, (p i).s ≤ c (b i)
  mass : ∀ i, (∑ e ∈ B i, x e) ≤ (p i).z + (p i).b

/-- Geometry together with the integrated cost estimate. -/
structure PairPlan (c x : Sym2 (Fin n) → ℝ) (p : Fin m → Price.Removal)
    extends PairGeometry c x p where
  cost_bound : cost c (G + copies univ a + copies univ b) ≤ lpCost c x +
    0.0046 * ∑ i, (p i).s * ((p i).omega + (p i).rate)

namespace PairPlan

variable (P : PairPlan c x p)

theorem across (i : Fin m) : P.a i ∈ cutEdges (P.U i) := by
  obtain ⟨u, hu, v, hv, h⟩ := P.linkA i
  exact mem_cutEdges_iff''.mpr
    ⟨u, hu, v, mem_compl.mpr (fun h' => disjoint_left.mp (P.uv i) h' hv), h⟩

theorem away (i : Fin m) : P.b i ∉ cutEdges (P.U i) := by
  obtain ⟨u, hu, v, hv, h⟩ := P.linkB i
  rw [h, cut_pair]
  rintro (⟨h', -⟩ | ⟨h', -⟩)
  · exact disjoint_left.mp (P.uv i) h' hu
  · exact disjoint_left.mp (P.uc i) h' hv

theorem first_loopless (i : Fin m) : ¬ (P.a i).IsDiag :=
  (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (P.across i))).2

theorem second_loopless (i : Fin m) : ¬ (P.b i).IsDiag := by
  obtain ⟨u, hu, v, hv, h⟩ := P.linkB i
  rw [h, Sym2.mk_isDiag_iff]
  rintro rfl
  exact disjoint_left.mp (P.vc i) hu hv

/-- The reservation order produces a valid family of ranked test shores. -/
theorem ranked {K R : Fin m → Sym2 (Fin n)}
    (hKR : ∀ i, (K i = P.a i ∧ R i = P.b i) ∨ (K i = P.b i ∧ R i = P.a i))
    (hodd : ∀ i ∈ univ, Odd (crossings (P.U i) (P.G + copies univ K))) :
    RankedTests (P.G + copies univ K) univ R P.B P.U Fin.val := by
  refine ⟨?_, hodd, ?_⟩
  · rw [add_assoc, copies_swap _ _ _ _ hKR, ← add_assoc]
    exact P.connected
  intro i _ S hRS hmiss hprev e he hallowed
  have hG : ∀ f ∈ P.G, f ∉ cutEdges S := fun f hf => hmiss f (Multiset.mem_add.mpr (.inl hf))
  have hK (j : Fin m) : K j ∉ cutEdges S := hmiss _ (Multiset.mem_add.mpr
    (.inr (mem_copies.mpr ⟨j, mem_univ _, rfl⟩)))
  have hprev' (j : Fin m) (hj : j ∈ Iio i) : P.a j ∉ cutEdges S ∧ P.b j ∉ cutEdges S := by
    have hn := hprev j (mem_univ _) (show j < i from mem_Iio.mp hj)
    have hk := hK j
    rcases hKR j with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rwa [← ha, ← hb, and_iff_right hk]
    · rwa [← ha, ← hb, and_iff_right hn]
  have hbefore : ∀ f ∈ before P.G P.a P.b i, f ∉ cutEdges S := by
    intro f hf
    simp only [before, Multiset.mem_add, mem_copies] at hf
    rcases hf with (hf | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact hG f hf
    · exact (hprev' _ hj).1
    · exact (hprev' _ hj).2
  obtain ⟨hu, hv, hc⟩ := P.pieces i
  refine triangle_test hu hv hc hbefore (P.linkA i) (P.linkB i) (P.allowed i e he hallowed) ?_
  rcases hKR i with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [← ha, ← hb]
    exact .inr ⟨hRS, hK i⟩
  · rw [← ha, ← hb]
    exact .inl ⟨hRS, hK i⟩

/-- Each chosen reservation earns at least the floor times its rate.
Subtracting the extra cost of the tree leaves the gain of (12). -/
theorem per_site (hc : IsMetric c) (i : Fin m) (r : Sym2 (Fin n))
    (hr : r = P.a i ∨ r = P.b i) :
    (p i).gain + 0.0046 * ((p i).s * ((p i).omega + (p i).rate)) ≤
      c r * (1 - ∑ e ∈ P.B i, x e) := by
  have hfloor : (p i).s ≤ c r := by
    rcases hr with rfl | rfl
    · exact P.floorA _
    · exact P.floorB _
  have hrate : 0 ≤ (p i).rate := by
    linarith only [(p i).eligible, (p i).omega_ge]
  have hmass : (p i).rate ≤ 1 - ∑ e ∈ P.B i, x e := by
    unfold Price.Removal.rate
    linarith only [P.mass i]
  calc
    _ = (p i).s * (p i).rate := by unfold Price.Removal.gain; ring
    _ ≤ _ := mul_le_mul hfloor hmass hrate (hc.nonneg _)

include P in
/-- The site gains are simultaneous and yield an actual metric tour. -/
theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 3 / 2 * lpCost c x - ∑ i, (p i).gain := by
  obtain ⟨K, R, hsw, hodd⟩ := choose_pairs P.G P.a P.b P.U P.across P.away P.earlier univ
  have hKR := fun i => hsw i (mem_univ _)
  have hF : ∀ e ∈ P.G + copies univ K, ¬ e.IsDiag := by
    intro e he
    rcases Multiset.mem_add.mp he with he | he
    · exact P.loopless e he
    obtain ⟨i, _, rfl⟩ := mem_copies.mp he
    rcases hKR i with ⟨ha, -⟩ | ⟨hb, -⟩
    · rw [ha]; exact P.first_loopless i
    · rw [hb]; exact P.second_loopless i
  have hD : ∀ i ∈ univ, ¬ (R i).IsDiag := by
    intro i _
    rcases hKR i with ⟨-, hb⟩ | ⟨-, ha⟩
    · rw [hb]; exact P.second_loopless i
    · rw [ha]; exact P.first_loopless i
  obtain ⟨v, w, hw, hcost⟩ := pricing_ranked hn hc hx _ _ _ _ hF hD (P.ranked hKR hodd)
  rw [add_assoc P.G, copies_swap _ _ _ _ hKR, ← add_assoc P.G] at hcost
  have hsum := sum_le_sum (s := univ) (fun i _ => P.per_site hc i (R i)
    ((hKR i).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)))
  rw [sum_add_distrib, ← mul_sum] at hsum
  exact ⟨v, w, hw, by linarith only [hcost, P.cost_bound, hsum]⟩

end PairPlan
end RecursiveTSP.Pricing
