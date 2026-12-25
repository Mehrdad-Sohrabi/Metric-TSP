/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
Adapted low-prefix geometry and endpoint charging from OrderedLowForest
and Forest. All low purchases at the site are counted, including nonprincipal ones.
-/
import Reservations.PairConstruction

noncomputable section
set_option maxHeartbeats 1300000
namespace Reservations.Bands

open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x}
  {hx : x ∈ subtourLP n} {e f : Sym2 (Fin n)} {t : ℝ} {T : Labels n}

private theorem band_below (d : Bands c x) (ht : 0 < t) (he : c e < t) : d.band e < t := by
  unfold band
  split
  · rename_i h
    exact (d.index_spec _ h).1.trans_lt he
  · exact ht

private theorem band_above (d : Bands c x) (ht : 0 < t) (h : 1.07248769684326*d.band e < t) :
    c e < t := by
  unfold band at h
  split at h
  · rename_i he
    have he' := (d.index_spec e he).2
    rw [d.succ] at he'
    exact he'.trans h
  · rename_i he
    exact (not_lt.mp he).trans_lt ht

private theorem earlier_band (d : Bands c x) (h : d.band f < d.band e) :
    1.07248769684326*d.band f ≤ d.band e := by
  by_cases hf : 0 < c f
  · rw [band.eq_def d f,ite_eq_left hf] at h ⊢
    by_cases he : 0 < c e
    · rw [band.eq_def d e,ite_eq_left he] at h ⊢
      rw [← d.succ]
      exact d.monotone (Int.add_one_le_of_lt (d.strict_price.lt_iff_lt.mp h))
    · rw [band.eq_def d e,ite_eq_right he] at h
      exact ((d.positive _).not_gt h).elim
  · rw [band.eq_def d f,ite_eq_right hf] at h ⊢
    rw [mul_zero]
    exact h.le

namespace Schedules
variable (P : Schedules d hx) {i j : Fin P.m}

def lowPrefix (t : ℝ) := (low c t).filter fun e =>
  P.stage e = 0 ∨ 1.07248769684326*d.band e < t

theorem lowPrefix_down (ht : 0 < t) : Down P.priorityKey (P.lowPrefix t) := by
  refine ⟨(filter_subset _ _).trans (low_subset c t),?_⟩
  intro e he f hf hle
  obtain ⟨hl,hs⟩ := mem_filter.mp he
  have he' := (mem_filter.mp hl).2
  have fin (h : 1.07248769684326*d.band f < t) : f ∈ P.lowPrefix t :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hf,band_above _ ht h⟩,Or.inr h⟩
  rcases P.priority_le.mp hle with h | ⟨hb,h⟩
  · exact fin ((earlier_band d h).trans_lt (band_below d ht he'))
  rcases hs with hs | hs
  · have hf' : P.stage f = 0 := by omega
    rw [P.stage_zero hf',P.stage_zero hs] at h
    have hc : c f ≤ c e := by simpa only [hf',hs,lt_self_iff_false,false_or,true_and] using h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hc.trans_lt he'⟩,Or.inl hf'⟩
  · exact fin (hb.symm ▸ hs)


def price (i : Fin P.m) := d.s (P.site i).level
def excess (i : Fin P.m) := cutSum x (P.U i) + cutSum x (P.V i) - 4
def active (t : ℝ) := univ.filter fun i => P.price i < t ∧ t ≤ 1.07248769684326 * P.price i
theorem active_price (hi : i ∈ P.active t) :
    d.s (P.site i).level < t ∧ t ≤ d.s ((P.site i).level+1) := by
  rw [d.succ]
  exact (mem_filter.mp hi).2

theorem active_same (hi : i ∈ P.active t) (hj : j ∈ P.active t) :
    (P.site i).level = (P.site j).level := by
  have hi' := P.active_price hi
  have hj' := P.active_price hj
  have h := d.strict_price.lt_iff_lt.mp (hi'.1.trans_le hj'.2)
  have h' := d.strict_price.lt_iff_lt.mp (hj'.1.trans_le hi'.2)
  omega

theorem lower_prefix (hi : i ∈ P.active t) : d.F (P.site i).level ⊆ P.lowPrefix t := by
  intro e he
  obtain ⟨hm,hl⟩ := mem_filter.mp he
  have ht := (P.active_price hi).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hl.trans ht⟩,Or.inr ?_⟩
  by_cases hp : 0 < c e
  · have h := d.band_lt.mpr hl
    rw [band.eq_def d e,ite_eq_left hp] at h ⊢
    rw [← d.succ]
    exact lt_of_le_of_lt (d.monotone (Int.add_one_le_of_lt (d.strict_price.lt_iff_lt.mp h))) ht
  · rw [band.eq_def d e,ite_eq_right hp,mul_zero]
    exact (d.positive _).trans ht

theorem prefix_avoids (hi : i ∈ P.active t) (he : e ∈ P.lowPrefix t) :
    e ∉ P.touches i := by
  intro hh
  obtain ⟨hl,hst⟩ := mem_filter.mp he
  have hp := P.active_price hi
  have hle : d.s (P.site i).level ≤ d.band e := by
    by_contra! h
    exact (mem_union.mp hh).elim ((P.U_cell i).no_cut h) ((P.V_cell i).no_cut h)
  have hb := d.band_eq.mpr ⟨le_of_not_gt (fun h => hle.not_gt (d.band_lt.mpr h)),
    (mem_filter.mp hl).2.trans_le hp.2⟩
  rcases hst with h | h
  · have hh' := P.stage_hit (mem_filter.mpr ⟨mem_univ i,hb,hh⟩)
    omega
  · rw [hb,← d.succ] at h
    exact hp.2.not_gt h

theorem prefix_stage (hi : i ∈ P.active t) (he : e ∈ P.lowPrefix t) :
    P.stage e ≠ i.val + 1 := fun h => P.prefix_avoids hi he (P.stage_spec h).1.2

def billing (t : ℝ) (i : Fin P.m) := (low c t).filter fun e => P.stage e = i.val + 1

theorem prefix_cover (hT : Greedy P.priorityKey T) (ht : 0 < t) :
    low c t ⊆ withinCells (T ∩ P.lowPrefix t) ∪ (P.active t).biUnion (P.billing t) := by
  intro e he
  apply mem_union.mpr
  by_cases hm : e ∈ P.lowPrefix t
  · apply Or.inl
    induction e using Sym2.ind with
    | _ u v =>
      have hdiag := (mem_filter.mp (low_subset c t he)).2
      have hne := mt Sym2.mk_isDiag_iff.mpr hdiag
      have hr : (edgeGraph (T ∩ P.lowPrefix t)).Reachable u v := by
        rw [hT.prefix_reach _ (P.lowPrefix_down ht)]
        exact (edgeGraph_adj.mpr ⟨hm,hne⟩).reachable
      let C := (edgeGraph (T ∩ P.lowPrefix t)).connectedComponentMk u
      refine mem_biUnion.mpr ⟨C,mem_univ _,mem_insideEdges.mpr ⟨?_,?_⟩⟩
      · exact hdiag
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact mem_compVerts.mpr rfl
      · exact mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound hr).symm
  apply Or.inr
  rcases P.stage_cases e with h | ⟨i,h⟩
  · exact (hm (mem_filter.mpr ⟨he,Or.inl h⟩)).elim
  have hb := (P.stage_spec h).1.1
  refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨he,h⟩⟩
  change d.s (P.site i).level < t ∧ t ≤ 1.07248769684326*d.s (P.site i).level
  rw [← hb]
  exact ⟨band_below _ ht (mem_filter.mp he).2,
    le_of_not_gt fun hh => hm (mem_filter.mpr ⟨he,Or.inr hh⟩)⟩

def atCell (T : Labels n) (t : ℝ) {A : Piece n} (hne : A.Nonempty) :
    (edgeGraph (T ∩ P.lowPrefix t)).ConnectedComponent :=
  (edgeGraph (T ∩ P.lowPrefix t)).connectedComponentMk hne.choose

theorem prefix_cell (hT : Greedy P.priorityKey T) (ht : 0 < t)
    (hi : i ∈ P.active t) {A : Piece n} (hA : d.Cell (P.site i).level A)
    (htouch : cutEdges A ⊆ P.touches i) : compVerts (P.atCell T t hA.nonempty) = A := by
  let a := hA.nonempty.choose
  have ha : a ∈ A := hA.nonempty.choose_spec
  ext b
  rw [mem_compVerts]
  constructor
  · intro he
    have hr : (edgeGraph (T ∩ P.lowPrefix t)).Reachable a b :=
      SimpleGraph.ConnectedComponent.exact he.symm
    by_contra hn
    obtain ⟨p⟩ := hr
    obtain ⟨e,-,hs,hd⟩ := p.exists_boundary_dart (A : Set (Fin n)) ha hn
    exact P.prefix_avoids hi (mem_inter.mp (edgeGraph_adj.mp e.adj).1).2
      (htouch (mem_cutEdges_pair.mpr (.inl ⟨hs,hd⟩)))
  · intro hb
    apply SimpleGraph.ConnectedComponent.sound
    rw [hT.prefix_reach _ (P.lowPrefix_down ht)]
    exact (hA.reach hb ha).mono (edgeGraph_mono (P.lower_prefix hi))

theorem endpoint_disjoint {u v : Fin P.m → (edgeGraph T).ConnectedComponent}
    (h₁ : ∀ i ∈ P.active t, compVerts (u i) = P.U i)
    (h₂ : ∀ i ∈ P.active t, compVerts (v i) = P.V i) :
    (P.active t : Set (Fin P.m)).PairwiseDisjoint (fun i => {u i,v i} :
      Fin P.m → Finset (edgeGraph T).ConnectedComponent) := by
  have hm {i : Fin P.m} (hi : i ∈ P.active t) {A : (edgeGraph T).ConnectedComponent}
      (h : A ∈ ({u i,v i} : Finset _)) :
      compVerts A ⊆ P.live i ∧ compVerts A ∈ (P.step i).ends := by
    rcases mem_insert.mp h with rfl | h'
    · rw [h₁ i hi]
      exact ⟨P.U_live i,mem_insert_self _ _⟩
    · rw [mem_singleton.mp h',h₂ i hi]
      exact ⟨P.V_live i,mem_insert_of_mem (mem_singleton_self _)⟩
  have aux {i j : Fin P.m} (hi : i ∈ P.active t) (hj : j ∈ P.active t)
      (h : i < j) : Disjoint ({u i,v i} : Finset _) {u j,v j} := by
    refine disjoint_left.mpr ?_
    intro A hA hB
    obtain ⟨w,hw⟩ := compVerts_nonempty A
    exact disjoint_left.mp (P.later_disjoint h (P.active_same hi hj) (hm hj hB).2)
      ((hm hi hA).1 hw) hw
  intro i hi j hj hne
  exact (lt_or_gt_of_ne hne).elim (aux hi hj) fun h => (aux hj hi h).symm

variable {m : ℕ}
theorem union_mass (hx : x ∈ subtourLP n) (A B : Finset (Sym2 (Fin n))) :
    (∑ e ∈ A ∪ B, x e) ≤ (∑ e ∈ A, x e) + ∑ e ∈ B, x e := by
  have h : (∑ e ∈ A ∪ B, x e) + (∑ e ∈ A ∩ B, x e) = (∑ e ∈ A, x e) + ∑ e ∈ B, x e := sum_union_inter
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (show 0 ≤ ∑ e ∈ A ∩ B, x e from sum_nonneg fun _ _ => hx.1 _)) h

theorem many_mass (hx : x ∈ subtourLP n) (A : Finset (Fin m))
    (Q : Fin m → Finset (Sym2 (Fin n))) :
    (∑ e ∈ A.biUnion Q, x e) ≤ ∑ i ∈ A, ∑ e ∈ Q i, x e := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (union_mass hx _ _).trans (add_le_add_right ih _)

theorem mass_sub (hx : x ∈ subtourLP n)
    {A B : Finset (Sym2 (Fin n))} (h : A ⊆ B) :
    (∑ e ∈ A, x e) ≤ ∑ e ∈ B, x e :=
  sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hx.1 e)


theorem endpoint_bound (hT : Greedy P.priorityKey T) (ht : 0 < t) (r : Fin n) :
    (∑ e ∈ withinCells (T ∩ P.lowPrefix t), x e) +
      (∑ i ∈ P.active t, P.excess i) / 2 ≤ (T ∩ P.lowPrefix t).card + 1 := by
  let u (i : Fin P.m) := P.atCell T t (P.U_cell i).nonempty
  let v (i : Fin P.m) := P.atCell T t (P.V_cell i).nonempty
  have h₁ (i : Fin P.m) (hi : i ∈ P.active t) : compVerts (u i) = P.U i :=
    P.prefix_cell hT ht hi (P.U_cell i) subset_union_left
  have h₂ (i : Fin P.m) (hi : i ∈ P.active t) : compVerts (v i) = P.V i :=
    P.prefix_cell hT ht hi (P.V_cell i) subset_union_right


  let R := T ∩ P.lowPrefix t
  have edges : R ⊆ edgeFinset n := inter_subset_left.trans (subset_edgeFinset_of_isSpanningTree hT.tree)
  have acyclic : (edgeGraph R).IsAcyclic :=
    isAcyclic_of_subset inter_subset_left (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)
  have separate (i) (hi : i ∈ P.active t) : u i ≠ v i :=
    fun h => (P.avail i).adj.ne ((h₁ i hi).symm.trans ((congrArg compVerts h).trans (h₂ i hi)))
  let F := fun i => ({u i, v i} : Finset (edgeGraph R).ConnectedComponent)
  let D := fun j : (edgeGraph R).ConnectedComponent => cellCharge x r (compVerts j)
  have hsum : (∑ i ∈ P.active t, P.excess i) ≤ ∑ j, D j := by
    calc
      _ ≤ ∑ i ∈ P.active t, ∑ j ∈ F i, D j := by
        refine sum_le_sum fun i hi => ?_
        rw [excess]
        unfold F D
        rw [sum_pair (separate i hi), h₁ i hi, h₂ i hi]
        unfold cellCharge
        split_ifs <;> linarith
      _ = ∑ j ∈ (P.active t).biUnion F, D j := (sum_biUnion (P.endpoint_disjoint h₁ h₂)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        cellCharge_nonneg hx r (compVerts_nonempty j)
  have hrank := congrArg (Nat.cast : ℕ → ℝ) (card_add_numComp_of_isAcyclic edges acyclic)
  rw [Nat.cast_add] at hrank
  unfold D at hsum
  linarith only [hrank, hsum, sum_cellCharge hx r R]


def bought (T : Labels n) (t : ℝ) (i : Fin P.m) := T ∩ P.billing t i

theorem purchased (T : Labels n) (t : ℝ) :
    (T ∩ P.lowPrefix t).card + (∑ i ∈ P.active t, (P.bought T t i).card) ≤
      (T.filter (fun e => c e < t)).card := by
  have hpair : (P.active t : Set _).PairwiseDisjoint (P.bought T t) := by
    intro i _ j _ h
    refine disjoint_left.mpr fun e hi hj => ?_
    exact h (Fin.ext (Nat.succ.inj (((mem_filter.mp (mem_inter.mp hi).2).2).symm.trans
      (mem_filter.mp (mem_inter.mp hj).2).2)))
  have hd : Disjoint (T ∩ P.lowPrefix t) ((P.active t).biUnion (P.bought T t)) := by
    refine disjoint_left.mpr fun e he h => ?_
    obtain ⟨i,hi,he'⟩ := mem_biUnion.mp h
    exact P.prefix_stage hi (mem_inter.mp he).2 (mem_filter.mp (mem_inter.mp he').2).2
  rw [← card_biUnion hpair,← card_union_of_disjoint hd]
  refine card_le_card fun e he => ?_
  rcases mem_union.mp he with h | h
  · obtain ⟨hm,hl⟩ := mem_inter.mp h
    exact mem_filter.mpr ⟨hm,(mem_filter.mp (mem_filter.mp hl).1).2⟩
  · obtain ⟨i,_,h'⟩ := mem_biUnion.mp h
    obtain ⟨hm,hl⟩ := mem_inter.mp h'
    exact mem_filter.mpr ⟨hm,(mem_filter.mp (mem_filter.mp hl).1).2⟩


/-- A non-recursive form of the paper's global threshold step. Only the
mass billed to each individual site remains to be estimated. -/
theorem threshold (hT : Greedy P.priorityKey T) (ht : 0 < t)
    (charge : Fin P.m → ℝ) (h : ∀ i ∈ P.active t,
      (∑ e ∈ P.billing t i, x e) ≤ (P.bought T t i).card + P.excess i / 2 + charge i) :
    ((T.filter fun e => t ≤ c e).card : ℝ) ≤ (∑ e ∈ levelSet c t, x e) +
      ∑ i ∈ P.active t, charge i := by
  let r := Classical.choice hT.tree.2.2.nonempty
  have h1 := (mass_sub hx (P.prefix_cover hT ht)).trans
    ((union_mass hx _ _).trans (add_le_add_right (many_mass hx _ _) _))
  have h2 := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, ← sum_div] at h2
  have h3 := P.endpoint_bound hT ht r
  have hp := P.purchased T t
  have hc := card_filter_add_card_filter_not (s := T) (fun e => c e < t)
  simp only [not_lt] at hc
  have hs := hT.tree.2.1
  have hn := Fin.pos r
  have hp' : ((T ∩ P.lowPrefix t).card : ℝ) +
      (∑ i ∈ P.active t, ((P.bought T t i).card : ℝ)) + 1 +
      ((T.filter fun e => t ≤ c e).card : ℝ) ≤ n := by
    exact_mod_cast (by omega :
      (T ∩ P.lowPrefix t).card + (∑ i ∈ P.active t, (P.bought T t i).card) + 1 +
        (T.filter fun e => t ≤ c e).card ≤ n)
  rw [high_eq, sum_sdiff_eq_sub (low_subset c t), sum_edgeFinset_eq hx]
  linarith only [h1,h2,h3,hp']

end Schedules
end Reservations.Bands
