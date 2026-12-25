import Reservations.CellLoss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The loss at a discarded cell: first drop and second loss

At a discarded cell `D` the paper's chain (weights `paperW`) first drops the live portions landing
in removed children and then keeps a largest share among the remaining children (head:chain).
Comparing the kept share with any fixed remaining child `v` gives, for every direction through `D`,

  loss at `D` ≤ mass into the removed children + mass into `D \ (v ∪ removed children)`

(`dirLossAt_le_paperW`). The portions are disjoint and enter `D` from outside, so summed over the
directions the mass loss at `D` is at most `x(R, V∖D) + x(D∖(v ∪ R), V∖D)` with `R` the removed
children (`massLossAt_le`). With at most one large remaining child this is the paper's second-loss
bound `ℓ ≤ d(D) = ∑_v min(b_v, (1-b_v)_+)` (`secondLoss_le_d`).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

namespace Family
variable {n : ℕ} {L : Family n} {w : Finset (Fin n) → ℝ}

/-- The free chain passes to a child of largest weight. -/
theorem freeNext_max {p : L.Node} (hch : (L.children p).Nonempty) :
    ∀ q ∈ L.children p, w q.val ≤ w (L.freeNext w p).val := by
  have e : L.freeNext w p = (L.firstMax w hch) := by
    unfold freeNext
    rw [dite_eq_left hch]
  rw [e]
  exact (L.firstMax_spec w hch).2

theorem freeSeq_mono (p : L.Node) {k k' : ℕ} (h : k ≤ k') : L.freeSeq w p k' ≤ L.freeSeq w p k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (freeSeq_anti p _).trans ih

/-- A cell with children is visited by a free chain at most once. -/
theorem freeSeq_inj {p : L.Node} {k k' : ℕ} (hch : (L.children (L.freeSeq w p k)).Nonempty)
    (h : L.freeSeq w p k' = L.freeSeq w p k) : k' = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : L.freeSeq w p k ≤ L.freeSeq w p (k'+1) := freeSeq_mono p (Nat.succ_le_of_lt hlt)
    have hch' : (L.children (L.freeSeq w p k')).Nonempty := by
      rw [h]
      exact hch
    have h2 : L.freeSeq w p (k'+1) < L.freeSeq w p k' := by
      rw [freeSeq_succ]
      exact (L.mem_children.mp (freeNext_child hch')).1
    rw [h] at h2
    exact lt_irrefl _ (lt_of_le_of_lt h1 h2)
  · have h1 : L.freeSeq w p k' ≤ L.freeSeq w p (k+1) := freeSeq_mono p (Nat.succ_le_of_lt hlt)
    have h2 : L.freeSeq w p (k+1) < L.freeSeq w p k := by
      rw [freeSeq_succ]
      exact (L.mem_children.mp (freeNext_child hch)).1
    rw [h] at h1
    exact lt_irrefl _ (lt_of_le_of_lt h1 h2)

end Family

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

theorem sideOf_disjoint (A : Adjacency d) (b : Bool) : Disjoint (sideOf A b) (sideOf A (!b)) := by
  cases b
  · exact A.sep
  · exact A.sep.symm

/-- **Additivity of the mass of a direction** over disjoint sets away from the opposite side. -/
theorem massIn_union (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool)
    {E₁ E₂ : Finset (Fin n)} (h12 : Disjoint E₁ E₂) (hopp : Disjoint (E₁ ∪ E₂) (sideOf A (!b))) :
    massIn A f root b (E₁ ∪ E₂) = massIn A f root b E₁ + massIn A f root b E₂ := by
  unfold massIn
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : ∃ u ∈ E₁, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e
  · have hU : ∃ u ∈ E₁ ∪ E₂, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e := by
      obtain ⟨u,hu,rest⟩ := h1
      exact ⟨u,mem_union_left _ hu,rest⟩
    have h2 : ¬ ∃ u ∈ E₂, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e := by
      rintro ⟨u',hu',v',hv',_,_,he'⟩
      obtain ⟨u,hu,v,hv,_,_,he⟩ := h1
      rw [← he'] at he
      rcases Sym2.eq_iff.mp he with ⟨h3,_⟩ | ⟨h3,_⟩
      · exact disjoint_left.mp h12 hu (h3 ▸ hu')
      · exact disjoint_left.mp hopp (mem_union_left _ hu) (h3 ▸ hv')
    rw [ite_eq_left hU,ite_eq_left h1,ite_eq_right h2,add_zero]
  · by_cases h2 : ∃ u ∈ E₂, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e
    · have hU : ∃ u ∈ E₁ ∪ E₂, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e := by
        obtain ⟨u,hu,rest⟩ := h2
        exact ⟨u,mem_union_right _ hu,rest⟩
      rw [ite_eq_left hU,ite_eq_right h1,ite_eq_left h2,zero_add]
    · have hU : ¬ ∃ u ∈ E₁ ∪ E₂, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e := by
        rintro ⟨u,hu,rest⟩
        rcases mem_union.mp hu with h|h
        · exact h1 ⟨u,h,rest⟩
        · exact h2 ⟨u,h,rest⟩
      rw [ite_eq_right hU,ite_eq_right h1,ite_eq_right h2,add_zero]

/-- `x`-mass on the labels from `E` to the outside of `D`, as `x(E, V∖D)`. -/
def outMass (x : Vec n) (D E : Finset (Fin n)) : ℝ :=
  ∑ e : Label n, if (∃ u ∈ E, ∃ w, w ∉ D ∧ s(u,w) = e) then Grid.mass x e else 0

/-- The mass of a direction inside `D` enters `D` from outside. -/
theorem massIn_le_out (A : Adjacency d) {f g : Label n → ℝ} (hfg : ∀ e, f e ≤ g e)
    (gnn : ∀ e, 0 ≤ g e) (root : Fin n) (b : Bool) {D : Finset (Fin n)} (E : Finset (Fin n))
    (hD : Disjoint D (sideOf A (!b))) :
    massIn A f root b E ≤ ∑ e : Label n, if (∃ u ∈ E, ∃ w, w ∉ D ∧ s(u,w) = e) then g e else 0 := by
  unfold massIn
  refine sum_le_sum fun e _ => ?_
  split_ifs with h h'
  · exact hfg e
  · exfalso
    obtain ⟨u,hu,v,hv,_,_,he⟩ := h
    exact h' ⟨u,hu,v,fun hvD => disjoint_left.mp hD hvD hv,he⟩
  · exact gnn e
  · exact le_rfl


/-- Splitting the mass of a direction at a subset. -/
theorem massIn_sub_split (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool)
    {D E : Finset (Fin n)} (hED : E ⊆ D) (hopp : Disjoint D (sideOf A (!b))) :
    massIn A f root b D = massIn A f root b E + massIn A f root b (D \ E) := by
  have h := massIn_union A f root b (disjoint_sdiff : Disjoint E (D \ E))
    (by rw [union_sdiff_of_subset hED]; exact hopp)
  rwa [union_sdiff_of_subset hED] at h

theorem outMass_nonneg {hx : x ∈ subtourLP n} (D E : Finset (Fin n)) : 0 ≤ outMass x D E :=
  sum_nonneg fun e _ => by
    split_ifs
    · unfold Grid.mass
      split_ifs
      · exact hx.1 e
      · exact le_rfl
    · exact le_rfl

theorem gridMass_nonneg (hx : x ∈ subtourLP n) (e : Label n) : 0 ≤ Grid.mass x e := by
  unfold Grid.mass
  split_ifs
  · exact hx.1 e
  · exact le_rfl

section Second
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The removed children of a cell, as one set. -/
def removedPart (D : (ofBands d hn).Node) : Finset (Fin n) :=
  (((ofBands d hn).children D).filter fun u => u.val ∈ L.removals).biUnion fun u => u.val

theorem removedPart_sub (D : (ofBands d hn).Node) : removedPart hn L D ⊆ D.val := by
  intro a ha
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  exact (ofBands d hn).le_iff.mp ((ofBands d hn).mem_children.mp (mem_filter.mp hu).1).1.le hau

theorem removedPart_disjoint (D v : (ofBands d hn).Node) (hv : v ∈ (ofBands d hn).children D)
    (hvr : v.val ∉ L.removals) : Disjoint v.val (removedPart hn L D) := by
  rw [disjoint_left]
  intro a hav har
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp har
  have hu' := mem_filter.mp hu
  have hne : v ≠ u := by
    intro h
    apply hvr
    rw [h]
    exact hu'.2
  exact disjoint_left.mp ((ofBands d hn).children_disjoint hv hu'.1 hne) hav hau

theorem clearedPor_le (root : Fin n) (j : Fin (Fintype.card C.Edge)) (e : Label n) :
    clearedPor (T := T) C L hc hK root j e ≤ portionAt (T := T) C L hc hK (Fin.castAdd _ j) e := by
  unfold clearedPor clearAt
  split
  · exact ((C.fullPrescription T).links L hc hK).nn _ e
  · exact le_rfl

/-- The common portions of the paid links on one label are at most its mass. -/
theorem paid_portion_le (e : Label n) :
    ∑ j : Fin (Fintype.card C.Edge), portionAt (T := T) C L hc hK (Fin.castAdd _ j) e ≤
      Grid.mass x e := by
  have h2 : ∑ i : Fin (Fintype.card C.Edge + (zeroEdges c T).card),
      portionAt (T := T) C L hc hK i e ≤ Grid.mass x e :=
    ((C.fullPrescription T).links L hc hK).used e
  rw [Fin.sum_univ_add] at h2
  have h3 : 0 ≤ ∑ k : Fin (zeroEdges c T).card, portionAt (T := T) C L hc hK (Fin.natAdd _ k) e :=
    sum_nonneg fun k _ => ((C.fullPrescription T).links L hc hK).nn _ e
  linarith

/-- **One step of the paper's chain.** Against any remaining child `v` of the current cell, the
kept share is at least the share in `v`. -/
theorem stepLoss_le_paperW (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ)
    (v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children (cellOf hn C (paperW C L hc hK (T := T) root) j b k))
    (hvr : v.val ∉ L.removals) :
    stepLoss hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root j b k ≤
      massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
          (cellOf hn C (paperW C L hc hK (T := T) root) j b k).val -
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b v.val := by
  have hnext : cellOf hn C (paperW C L hc hK (T := T) root) j b (k+1) =
      (ofBands d hn).freeNext (paperW C L hc hK (T := T) root j b)
        (cellOf hn C (paperW C L hc hK (T := T) root) j b k) := Family.freeSeq_succ _ _
  unfold stepLoss
  rw [hnext]
  have hmax := Family.freeNext_max (w := paperW C L hc hK (T := T) root j b) ⟨v,hv⟩ v hv
  have hW : ∀ E, paperW C L hc hK (T := T) root j b E =
      if E ∈ L.removals then 0 else
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b E := fun E => rfl
  rw [hW,hW,ite_eq_right hvr] at hmax
  have hge : massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b v.val ≤
      massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
        ((ofBands d hn).freeNext (paperW C L hc hK (T := T) root j b)
          (cellOf hn C (paperW C L hc hK (T := T) root) j b k)).val := by
    split_ifs at hmax with hr
    · exact hmax.trans (massIn_nonneg _ (clearedPor_nn C L hc hK (T := T) root j) _ _ _)
    · exact hmax
  linarith

/-- **The loss of a direction at a cell**: at most its first drop (mass into the removed
children) plus its mass into the remaining children other than any fixed remaining child `v`. -/
theorem dirLossAt_le_paperW (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool)
    (D v : (ofBands d hn).Node) (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals) :
    dirLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root j b D ≤
      if (∃ k ∈ range (sideOf (adjOf C j) b).card,
          cellOf hn C (paperW C L hc hK (T := T) root) j b k = D) then
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (removedPart hn L D) +
          massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
            (D.val \ (v.val ∪ removedPart hn L D))
      else 0 := by
  unfold dirLossAt
  split_ifs with hex
  · obtain ⟨k₀,hk₀,hD⟩ := hex
    rw [sum_eq_single_of_mem k₀ hk₀]
    · rw [ite_eq_left hD]
      have hv' : v ∈ (ofBands d hn).children
          (cellOf hn C (paperW C L hc hK (T := T) root) j b k₀) := by
        rw [hD]
        exact hv
      refine (stepLoss_le_paperW hn C L hc hK root j b k₀ v hv' hvr).trans (le_of_eq ?_)
      rw [hD]
      have hDside : D.val ⊆ sideOf (adjOf C j) b := by
        rw [← hD]
        exact cellOf_sub hn C _ j b k₀
      have hopp : Disjoint D.val (sideOf (adjOf C j) (!b)) :=
        (sideOf_disjoint (adjOf C j) b).mono_left hDside
      have hvD : v.val ⊆ D.val :=
        (ofBands d hn).le_iff.mp ((ofBands d hn).mem_children.mp hv).1.le
      have hRD : removedPart hn L D ⊆ D.val \ v.val := fun a ha =>
        mem_sdiff.mpr ⟨removedPart_sub hn L D ha,
          fun hav => disjoint_left.mp (removedPart_disjoint hn L D v hv hvr) hav ha⟩
      have hsd : (D.val \ v.val) \ removedPart hn L D = D.val \ (v.val ∪ removedPart hn L D) := by
        ext a
        simp only [mem_sdiff,mem_union]
        tauto
      rw [massIn_sub_split _ _ _ _ hvD hopp,
        massIn_sub_split _ _ _ _ hRD (hopp.mono_left sdiff_subset),hsd]
      ring
    · intro k _ hk
      refine ite_eq_right fun hkD => hk ?_
      have hch : ((ofBands d hn).children
          (cellOf hn C (paperW C L hc hK (T := T) root) j b k₀)).Nonempty := by
        rw [hD]
        exact ⟨v,hv⟩
      exact Family.freeSeq_inj hch (hkD.trans hD.symm)
  · exact (sum_eq_zero fun k hk => ite_eq_right fun hkD => hex ⟨k,hk,hkD⟩).le

/-- A cell lies on the chain of at most one direction of each link. -/
theorem onChain_unique (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (j : Fin (Fintype.card C.Edge)) (D : (ofBands d hn).Node) :
    ¬ ((∃ k ∈ range (sideOf (adjOf C j) true).card, cellOf hn C W j true k = D) ∧
       (∃ k ∈ range (sideOf (adjOf C j) false).card, cellOf hn C W j false k = D)) := by
  rintro ⟨⟨k,_,hk⟩,⟨k',_,hk'⟩⟩
  have h1 := cellOf_sub hn C W j true k
  have h2 := cellOf_sub hn C W j false k'
  rw [hk] at h1
  rw [hk'] at h2
  obtain ⟨a,ha⟩ := (ofBands d hn).ne _ D.2
  exact disjoint_left.mp (sideOf_disjoint (adjOf C j) false) (h2 ha) (h1 ha)

/-- **The unweighted mass loss at a cell**, over the uncleared directions. -/
def massLossAt (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (D : (ofBands d hn).Node) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), if Cleared C root j then 0 else
    ∑ b : Bool, dirLossAt hn C L hc hK (T := T) W root j b D

/-- The common portions of paid link `j` on labels from `E` to the outside of `D`. -/
def linkOut (j : Fin (Fintype.card C.Edge)) (D E : Finset (Fin n)) : ℝ :=
  ∑ e : Label n, if (∃ u ∈ E, ∃ w, w ∉ D ∧ s(u,w) = e) then
    portionAt (T := T) C L hc hK (Fin.castAdd _ j) e else 0

theorem linkOut_nonneg (j : Fin (Fintype.card C.Edge)) (D E : Finset (Fin n)) :
    0 ≤ linkOut C L hc hK (T := T) j D E :=
  sum_nonneg fun e _ => by
    split_ifs
    · exact ((C.fullPrescription T).links L hc hK).nn _ e
    · exact le_rfl

/-- The paid links together carry at most the mass of `x` out of `E`. -/
theorem sum_linkOut_le (D E : Finset (Fin n)) :
    ∑ j : Fin (Fintype.card C.Edge), linkOut C L hc hK (T := T) j D E ≤ outMass x D E := by
  unfold linkOut outMass
  rw [Finset.sum_comm]
  refine sum_le_sum fun e _ => ?_
  by_cases h : ∃ u ∈ E, ∃ w, w ∉ D ∧ s(u,w) = e
  · simp only [h,↓reduceIte]
    exact paid_portion_le C L hc hK e
  · simp only [h,↓reduceIte,sum_const_zero,le_refl]

/-- **The loss of one link at a cell**, over its two directions: at most its portions from the
removed children `R` and from `D \ (v ∪ R)` to the outside of `D`, for any remaining child `v`. -/
theorem linkLossAt_le (root : Fin n) (j : Fin (Fintype.card C.Edge)) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals) :
    ∑ b : Bool, dirLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root j b D ≤
      linkOut C L hc hK (T := T) j D.val (removedPart hn L D) +
        linkOut C L hc hK (T := T) j D.val (D.val \ (v.val ∪ removedPart hn L D)) := by
  have hnn : 0 ≤ linkOut C L hc hK (T := T) j D.val (removedPart hn L D) +
      linkOut C L hc hK (T := T) j D.val (D.val \ (v.val ∪ removedPart hn L D)) :=
    add_nonneg (linkOut_nonneg C L hc hK j _ _) (linkOut_nonneg C L hc hK j _ _)
  have hb : ∀ b : Bool,
      dirLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root j b D ≤
        if (∃ k ∈ range (sideOf (adjOf C j) b).card,
            cellOf hn C (paperW C L hc hK (T := T) root) j b k = D) then
          linkOut C L hc hK (T := T) j D.val (removedPart hn L D) +
            linkOut C L hc hK (T := T) j D.val (D.val \ (v.val ∪ removedPart hn L D))
        else 0 := by
    intro b
    refine (dirLossAt_le_paperW hn C L hc hK root j b D v hv hvr).trans ?_
    split_ifs with hex
    · obtain ⟨k,_,hk⟩ := hex
      have hDside : D.val ⊆ sideOf (adjOf C j) b := by
        rw [← hk]
        exact cellOf_sub hn C _ j b k
      have hopp := (sideOf_disjoint (adjOf C j) b).mono_left hDside
      exact add_le_add
        (massIn_le_out _ (clearedPor_le C L hc hK root j)
          (fun e => ((C.fullPrescription T).links L hc hK).nn _ e) root b _ hopp)
        (massIn_le_out _ (clearedPor_le C L hc hK root j)
          (fun e => ((C.fullPrescription T).links L hc hK).nn _ e) root b _ hopp)
    · exact le_rfl
  rw [Fintype.sum_bool]
  refine (add_le_add (hb true) (hb false)).trans ?_
  by_cases ht : ∃ k ∈ range (sideOf (adjOf C j) true).card,
      cellOf hn C (paperW C L hc hK (T := T) root) j true k = D
  · have hf : ¬ ∃ k ∈ range (sideOf (adjOf C j) false).card,
        cellOf hn C (paperW C L hc hK (T := T) root) j false k = D :=
      fun hf => onChain_unique hn C _ j D ⟨ht,hf⟩
    rw [ite_eq_left ht,ite_eq_right hf,add_zero]
  · rw [ite_eq_right ht,zero_add]
    split_ifs
    · exact le_rfl
    · exact hnn

/-- **The mass lost at a cell.** Summed over the uncleared directions, the loss at `D` is at most
the exterior mass of its removed children `R` (first drops) plus the exterior mass of
`D \ (v ∪ R)` for any remaining child `v` (second loss). -/
theorem massLossAt_le (root : Fin n) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals) :
    massLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root D ≤
      outMass x D.val (removedPart hn L D) +
        outMass x D.val (D.val \ (v.val ∪ removedPart hn L D)) := by
  unfold massLossAt
  calc _ ≤ ∑ j : Fin (Fintype.card C.Edge),
        (linkOut C L hc hK (T := T) j D.val (removedPart hn L D) +
          linkOut C L hc hK (T := T) j D.val (D.val \ (v.val ∪ removedPart hn L D))) :=
        sum_le_sum fun j _ => by
          split_ifs
          · exact add_nonneg (linkOut_nonneg C L hc hK j _ _) (linkOut_nonneg C L hc hK j _ _)
          · exact linkLossAt_le hn C L hc hK root j D v hv hvr
    _ = _ := sum_add_distrib
    _ ≤ _ := add_le_add (sum_linkOut_le C L hc hK _ _) (sum_linkOut_le C L hc hK _ _)

/-- **The price-weighted loss at a cell, link by link** (the input of head:chain). -/
theorem lossAt_le_links (root : Fin n) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals) :
    lossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root D ≤
      ∑ j : Fin (Fintype.card C.Edge), if Cleared C root j then 0 else
        ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
          (linkOut C L hc hK (T := T) j D.val (removedPart hn L D) +
            linkOut C L hc hK (T := T) j D.val (D.val \ (v.val ∪ removedPart hn L D))) := by
  unfold lossAt
  refine sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (linkLossAt_le hn C L hc hK root j D v hv hvr)
      (((C.fullPrescription T).links L hc hK).pos _)

/-- The paper's `d(D) = ∑_{v remaining} min(b_v, (1-b_v)_+)` with `b_v = x(v, V∖D)`. -/
def dBound (D : (ofBands d hn).Node) : ℝ :=
  ∑ u ∈ ((ofBands d hn).children D).filter (fun u => u.val ∉ L.removals),
    min (outMass x D.val u.val) (max 0 (1 - outMass x D.val u.val))

/-- The second-loss region is covered by the remaining children other than `v`. -/
theorem outMass_cover (D v : (ofBands d hn).Node) (hv : v ∈ (ofBands d hn).children D) :
    outMass x D.val (D.val \ (v.val ∪ removedPart hn L D)) ≤
      ∑ u ∈ (((ofBands d hn).children D).filter (fun u => u.val ∉ L.removals)).erase v,
        outMass x D.val u.val := by
  have hm := gridMass_nonneg hx
  unfold outMass
  rw [Finset.sum_comm]
  refine sum_le_sum fun e _ => ?_
  split_ifs with h
  · obtain ⟨a,ha,w,hw,he⟩ := h
    have haD : a ∈ D.val := (mem_sdiff.mp ha).1
    have hnot : a ∉ v.val ∪ removedPart hn L D := (mem_sdiff.mp ha).2
    have hs : D.val ≠ {a} := by
      intro hDa
      have hvD : v.val ⊂ D.val := (ofBands d hn).lt_iff.mp ((ofBands d hn).mem_children.mp hv).1
      obtain ⟨y,hy⟩ := (ofBands d hn).ne _ v.2
      rw [hDa,Finset.ssubset_singleton_iff] at hvD
      rw [hvD] at hy
      exact absurd hy (Finset.notMem_empty y)
    obtain ⟨u,hu,hau⟩ := (ofBands d hn).point_child haD hs
    have hur : u.val ∉ L.removals := fun hr =>
      hnot (mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hr⟩,hau⟩))
    have huv : u ≠ v := by
      intro huv
      apply hnot
      rw [huv] at hau
      exact mem_union_left _ hau
    have hmem : u ∈ (((ofBands d hn).children D).filter (fun u => u.val ∉ L.removals)).erase v :=
      mem_erase.mpr ⟨huv,mem_filter.mpr ⟨hu,hur⟩⟩
    refine le_trans ?_ (single_le_sum
      (f := fun u : (ofBands d hn).Node =>
        if (∃ a ∈ u.val, ∃ w, w ∉ D.val ∧ s(a,w) = e) then Grid.mass x e else 0)
      (fun u _ => by
        split_ifs
        · exact hm e
        · exact le_rfl) hmem)
    rw [ite_eq_left ⟨a,hau,w,hw,he⟩]
  · exact sum_nonneg fun u _ => by
      split_ifs
      · exact hm e
      · exact le_rfl

/-- **With every other remaining child small the second loss is at most `d(D)`.** -/
theorem secondPart_le_d (D v : (ofBands d hn).Node) (hv : v ∈ (ofBands d hn).children D)
    (hvr : v.val ∉ L.removals)
    (hsmall : ∀ u ∈ (ofBands d hn).children D, u.val ∉ L.removals → u ≠ v →
      outMass x D.val u.val ≤ 1/2) :
    outMass x D.val (D.val \ (v.val ∪ removedPart hn L D)) ≤ dBound hn L D := by
  refine (outMass_cover hn L D v hv).trans ?_
  unfold dBound
  have hvmem : v ∈ ((ofBands d hn).children D).filter (fun u => u.val ∉ L.removals) :=
    mem_filter.mpr ⟨hv,hvr⟩
  rw [← Finset.add_sum_erase _ _ hvmem]
  have h0 : 0 ≤ min (outMass x D.val v.val) (max 0 (1 - outMass x D.val v.val)) :=
    le_min (outMass_nonneg (hx := hx) _ _) (le_max_left _ _)
  refine le_trans ?_ (le_add_of_nonneg_left h0)
  refine sum_le_sum fun u hu => ?_
  obtain ⟨huv,hu'⟩ := mem_erase.mp hu
  have hb := hsmall u (mem_filter.mp hu').1 (mem_filter.mp hu').2 huv
  rw [min_eq_left (le_max_of_le_right (by linarith))]

/-- **The paper's second-loss bound at a cell with at most one large remaining child**
(`k ≤ 1`, comparison with a fixed largest child): the mass lost at `D` is at most the first drop
`x(R, V∖D)` plus `d(D)`. -/
theorem massLossAt_le_d (root : Fin n) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals)
    (hsmall : ∀ u ∈ (ofBands d hn).children D, u.val ∉ L.removals → u ≠ v →
      outMass x D.val u.val ≤ 1/2) :
    massLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root D ≤
      outMass x D.val (removedPart hn L D) + dBound hn L D :=
  (massLossAt_le hn C L hc hK root D v hv hvr).trans
    (add_le_add le_rfl (secondPart_le_d hn L D v hv hvr hsmall))

/-- Exterior masses of disjoint parts of `D` add up. -/
theorem outMass_union (D : Finset (Fin n)) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (hA : A ⊆ D) : outMass x D (A ∪ B) = outMass x D A + outMass x D B := by
  unfold outMass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h1 : ∃ u ∈ A, ∃ w, w ∉ D ∧ s(u,w) = e
  · have hU : ∃ u ∈ A ∪ B, ∃ w, w ∉ D ∧ s(u,w) = e := by
      obtain ⟨u,hu,rest⟩ := h1
      exact ⟨u,mem_union_left _ hu,rest⟩
    have h2 : ¬ ∃ u ∈ B, ∃ w, w ∉ D ∧ s(u,w) = e := by
      rintro ⟨u',hu',w',hw',he'⟩
      obtain ⟨u,hu,w,hw,he⟩ := h1
      rw [← he'] at he
      rcases Sym2.eq_iff.mp he with ⟨h3,_⟩ | ⟨h3,_⟩
      · exact disjoint_left.mp hAB hu (h3 ▸ hu')
      · exact hw' (h3 ▸ hA hu)
    rw [ite_eq_left hU,ite_eq_left h1,ite_eq_right h2,add_zero]
  · by_cases h2 : ∃ u ∈ B, ∃ w, w ∉ D ∧ s(u,w) = e
    · have hU : ∃ u ∈ A ∪ B, ∃ w, w ∉ D ∧ s(u,w) = e := by
        obtain ⟨u,hu,rest⟩ := h2
        exact ⟨u,mem_union_right _ hu,rest⟩
      rw [ite_eq_left hU,ite_eq_right h1,ite_eq_left h2,zero_add]
    · have hU : ¬ ∃ u ∈ A ∪ B, ∃ w, w ∉ D ∧ s(u,w) = e := by
        rintro ⟨u,hu,rest⟩
        rcases mem_union.mp hu with h|h
        · exact h1 ⟨u,h,rest⟩
        · exact h2 ⟨u,h,rest⟩
      rw [ite_eq_right hU,ite_eq_right h1,ite_eq_right h2,add_zero]

/-- **The crude bound**: the whole mass lost at `D` (first drops and second loss) is at most the
exterior mass of `D` away from any one remaining child `v`, `x(D∖v, V∖D)`. -/
theorem massLossAt_le_crude (root : Fin n) (D v : (ofBands d hn).Node)
    (hv : v ∈ (ofBands d hn).children D) (hvr : v.val ∉ L.removals) :
    massLossAt hn C L hc hK (T := T) (paperW C L hc hK (T := T) root) root D ≤
      outMass x D.val (D.val \ v.val) := by
  have hvD : v.val ⊆ D.val :=
    (ofBands d hn).le_iff.mp ((ofBands d hn).mem_children.mp hv).1.le
  have hR : removedPart hn L D ⊆ D.val := removedPart_sub hn L D
  have hdis : Disjoint (removedPart hn L D) (D.val \ (v.val ∪ removedPart hn L D)) :=
    disjoint_left.mpr fun a ha hb => (mem_sdiff.mp hb).2 (mem_union_right _ ha)
  have hU : removedPart hn L D ∪ (D.val \ (v.val ∪ removedPart hn L D)) = D.val \ v.val := by
    ext a
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (ha|⟨haD,hn'⟩)
      · exact ⟨hR ha,fun hav => disjoint_left.mp (removedPart_disjoint hn L D v hv hvr) hav ha⟩
      · exact ⟨haD,fun hav => hn' (.inl hav)⟩
    · rintro ⟨haD,hav⟩
      by_cases har : a ∈ removedPart hn L D
      · exact .inl har
      · exact .inr ⟨haD,fun h => h.elim hav har⟩
  rw [← hU,outMass_union D.val hdis hR]
  exact massLossAt_le hn C L hc hK root D v hv hvr

end Second

end Reservations.Laminar
