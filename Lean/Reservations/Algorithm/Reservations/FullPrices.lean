import Reservations.FullPool

/-!
# Unit prices for the full threshold diagram

**Restorations.** A label of a surviving pool is a low label of its link, so `p` times its
cost is below `J s_i`. The unit price of a tail cell `U` is `J` times the largest price of a
direction with tail `U` (`tailUnit`). For a child of a region this is `J s⁺(U)`, as in the
paper's `G_η`, since all links with side `U` are child-tree links of that region. Free links
add price zero.

**Supplementary columns.** With the initial retention of the paper (all cities, all
singletons, and every root-free cell with cut at most `2 + η` in the split point), every wall
of a valid test with one wall child is a retained cell, and its cut is at most `2 + η`. So no
row needs a supplementary column, and the unit price `0` serves for every wall
(`initial_supply`). Special walls, retained for larger cuts, need auxiliary arcs. They are not
part of this diagram.

`initialFlows` is `OnFlows` for the full threshold diagram on the initial retention, with the
pools `fullPool`. It leaves only the signed input `ProjAt` and the scalar inequality
`J·loss + ∑_U tailUnit U · cap_U ≤ J·tab.value z`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

theorem J_nonneg : (0:ℝ) ≤ (Column.J:ℝ) := by
  norm_num [Column.J,Column.p,Column.mu,Column.rho]

section Generic
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type} {F : Offer n I P C}
  {H : Hierarchy.Cells (Cities n) V} [Fintype I] {x c : Edge n → ℝ} {s : I → ℝ}

/-- The unit restoration price of a tail cell: `J` times the largest price of a direction with
that tail (zero if there is none). -/
def tailUnit (D : Diagram F H) (s : I → ℝ) (U : Finset (Cities n)) : ℝ :=
  (Column.J:ℝ) * (univ.filter fun d : Dir I => D.tail d = U).fold max 0 (fun d => s d.1)

theorem tailUnit_nonneg (D : Diagram F H) (s : I → ℝ) (U : Finset (Cities n)) :
    0 ≤ tailUnit D s U :=
  mul_nonneg J_nonneg ((Finset.le_fold_max 0).mpr (.inl le_rfl))

theorem le_tailUnit (D : Diagram F H) (s : I → ℝ) (d : Dir I) :
    (Column.J:ℝ) * s d.1 ≤ tailUnit D s (D.tail d) :=
  mul_le_mul_of_nonneg_left ((Finset.le_fold_max _).mpr
    (.inr ⟨d,mem_filter.mpr ⟨mem_univ _,rfl⟩,le_rfl⟩)) J_nonneg

/-- The unit prices `tailUnit` pay for every positive label of a pool whose labels cost at most
`J s_i` in `p`-units. -/
theorem tailUnit_price (D : Diagram F H) (A : PrimaryFlow F x c s)
    (cheap : ∀ l, 0 < A.weight l →
      Cover.p * twinCost c F.root s(l.2.1,l.2.2) ≤ (Column.J:ℝ) * s l.1.1) :
    ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ tailUnit D s (D.tail l.1) := by
  intro l hl
  rw [A.same_cost hl]
  exact (cheap l hl).trans (le_tailUnit D s l.1)

end Generic

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- Every positive label of the full pools is a low label of its link. -/
theorem fullPool_cheap (hT : IsKruskal (-c) T) (root : Fin n) :
    ∀ l, 0 < (fullPool hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle)
      hT root).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1 := by
  rintro ⟨dd,h,t⟩ hl
  change 0 < poolFlow root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
    ((C.fullPrescription T).links L hc hK).portion dd h t at hl
  rcases Fin.eq_castSucc_or_eq_last h with ⟨u,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨v,rfl⟩|rfl
    · have hl2 := hl.trans_eq (pool_cs (root := root) (heads := fullHeads d hn (keep := keep)
        (htop := htop) (hsingle := hsingle) C hT) _ dd u v)
      by_cases hp : PoolPair root (fullHeads d hn (keep := keep) (htop := htop)
          (hsingle := hsingle) C hT) dd u v
      · rw [ite_eq_left hp] at hl2
        have hlow : s(u,v) ∈ ((C.fullPrescription T).links L hc hK).lowSet dd.1 := by
          unfold CommonLinks.portion at hl2
          split at hl2
          · assumption
          · exact absurd hl2 (lt_irrefl 0)
        have hcost := (mem_filter.mp hlow).2
        change Cover.p * twinCost c root s(u.castSucc,v.castSucc) ≤ _
        rw [twinCost_castSucc c root hp.ne,J_eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left hcost.le (by norm_num [Cover.p])
      · rw [ite_eq_right hp] at hl2
        exact absurd hl2 (lt_irrefl 0)
    · exact absurd (hl.trans_eq (pool_last_right (root := root) (heads := fullHeads d hn
        (keep := keep) (htop := htop) (hsingle := hsingle) C hT) _ dd u)) (lt_irrefl 0)
  · exact absurd (hl.trans_eq (pool_last_left (root := root) (heads := fullHeads d hn
      (keep := keep) (htop := htop) (hsingle := hsingle) C hT) _ dd t)) (lt_irrefl 0)

/-- The unit prices of restorations for the full pools. -/
theorem fullPool_price (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) :
    ∀ l, 0 < (fullPool hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle)
      hT root).weight l →
      Diagram.costs (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle)
        C hT) (fullLabels d C (T := T))) c
        ((fullPool hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle) hT root).column l)
        ≤ tailUnit (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
            (hsingle := hsingle)) ((C.fullPrescription T).links L hc hK).s
            ((fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
              (hsingle := hsingle)).tail l.1) :=
  tailUnit_price _ _ (fullPool_cheap hn C L hc hK hT root)

/-- The initially retained cells at threshold `η`: all cities, every singleton, and every
root-free cell whose cut in the split point is at most `2 + η`. -/
def initKeep (x : Vec n) (root : Fin n) (η : ℝ) (D : Finset (Fin n)) : Prop :=
  D = univ ∨ (∃ v, D = {v}) ∨ (root ∉ D ∧ cutSum (splitPoint x root) (Family.lift D) ≤ 2 + η)

theorem initKeep_top (x : Vec n) (root : Fin n) (η : ℝ) : initKeep x root η univ := .inl rfl

theorem initKeep_single (x : Vec n) (root : Fin n) (η : ℝ) (v : Fin n) :
    initKeep x root η {v} := .inr (.inl ⟨v,rfl⟩)

section Walls
variable {L' : Family n}

/-- The wall of a closed test with one wall child is that child, as a set of cities. -/
theorem wall_lift {q : L'.Node} {X : Test (L'.Child q)} (sub : X.inside ⊆ X.outside)
    (one : X.wallSize = 1) :
    ∃ w : L'.Child q, L'.cells.expand X.outside \ L'.cells.expand X.inside = Family.lift w.val.val := by
  obtain ⟨w,hw,hwi⟩ := PrimaryFlow.wall_exists one
  have single : X.outside \ X.inside = {w} := by
    have hc : (X.outside \ X.inside).card = 1 := by
      rw [card_sdiff_of_subset sub]
      unfold Test.wallSize at one
      exact one
    obtain ⟨a,ha⟩ := card_eq_one.mp hc
    have hwm : w ∈ X.outside \ X.inside := mem_sdiff.mpr ⟨hw,hwi⟩
    rw [ha,mem_singleton] at hwm
    rw [ha,hwm]
  refine ⟨w,?_⟩
  ext y
  rw [mem_sdiff,Hierarchy.Cells.expand_iff,Hierarchy.Cells.expand_iff]
  constructor
  · rintro ⟨⟨e,he,hl⟩,hno⟩
    have he' : e ∈ X.outside \ X.inside :=
      mem_sdiff.mpr ⟨he,fun hi => hno ⟨e,hi,hl⟩⟩
    rw [single,mem_singleton] at he'
    subst he'
    exact (L'.found q y e).mp hl
  · intro hy
    have hl : L'.cells.locate q y = some w := (L'.found q y w).mpr hy
    refine ⟨⟨w,hw,hl⟩,?_⟩
    rintro ⟨e,he,hl'⟩
    rw [hl] at hl'
    cases hl'
    exact hwi he

end Walls

/-- Under the initial retention, every child cell has cut at most `2 + η` in the split point. -/
theorem initial_child_cut (hxs : x ∈ subtourLP n) (root : Fin n) {η : ℝ} (hη : 0 ≤ η)
    (q : (Ret d hn (initKeep x root η) (initKeep_top x root η) (initKeep_single x root η)).Node)
    (w : (Ret d hn (initKeep x root η) (initKeep_top x root η) (initKeep_single x root η)).Child q) :
    cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + η := by
  have hk := ((Family.mem_restrict _).mp w.val.2).2
  have lt := (Ret d hn (initKeep x root η) (initKeep_top x root η)
    (initKeep_single x root η)).lt_iff.mp
    ((Ret d hn (initKeep x root η) (initKeep_top x root η)
      (initKeep_single x root η)).mem_children.mp w.2).1
  rcases hk with h|⟨v,hv⟩|⟨_,hcut⟩
  · exfalso
    rw [h] at lt
    exact lt.2 (subset_univ _)
  · rw [hv]
    have hl : Family.lift ({v} : Finset (Fin n)) = {v.castSucc} := by
      simp [Family.lift]
    rw [hl,(split_feasible hxs root).2.1 v.castSucc]
    linarith
  · exact hcut

theorem eta_nonneg {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) : 0 ≤ Retention.eta z := by
  rw [Retention.threshold]
  linarith [hz.1]

section Flows
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix

/-- Under the initial retention no row needs a supplementary column: every wall of a valid
test with one wall child has cut at most `2 + η` in the split point. -/
theorem initial_supply (hxs : x ∈ subtourLP n) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (root : Fin n) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (r : Rows (fullTests hn C hc hn2 hT root (keep := initKeep x root (Retention.eta z))
      (htop := initKeep_top x root _) (hsingle := initKeep_single x root _)))
    (one : r.snd.val.wallSize = 1) :
    cutSum (splitPoint x root)
      (outer (Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
        (initKeep_single x root _)).cells r \
       inner (Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
        (initKeep_single x root _)).cells r) ≤ 2 + Retention.eta z := by
  obtain ⟨q,X⟩ := r
  have valid := (full_all hn C hc hn2 hT root (keep := initKeep x root (Retention.eta z))
    (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) q X.val).mp X.property
  obtain ⟨w,hw⟩ := wall_lift valid.1.sub one
  change cutSum (splitPoint x root)
    ((Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
      (initKeep_single x root _)).cells.expand X.val.outside \
     (Ret d hn (initKeep x root (Retention.eta z)) (initKeep_top x root _)
      (initKeep_single x root _)).cells.expand X.val.inside) ≤ _
  rw [hw]
  exact initial_child_cut hn hxs root (eta_nonneg hz) q w

/-- `Diagram.OnFlows` for the full threshold diagram on the initial retention with the pools
`fullPool`, the unit prices `tailUnit` and no supplementary columns. What remains is the signed
input `ProjAt` and the scalar inequality. -/
theorem initialFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (fullDiagram hn C hn2 hT hc root (keep := initKeep x root (Retention.eta z))
      (htop := initKeep_top x root _) (hsingle := initKeep_single x root _)).ProjAt c)
    (final : (Column.J:ℝ) * (fullPool hn C L hc hK (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (fullDiagram hn C hn2 hT hc root
          (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
          (hsingle := initKeep_single x root _)),
        tailUnit (fullDiagram hn C hn2 hT hc root (keep := initKeep x root (Retention.eta z))
          (htop := initKeep_top x root _) (hsingle := initKeep_single x root _))
          ((C.fullPrescription T).links L hc hK).s U *
          PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine fullFlows hn C L hc hK hn2 hT root hz (fullPool hn C L hc hK hT root) est
    (tailUnit _ _) (tailUnit_nonneg _ _) (fullPool_price hn C L hc hK hn2 hT root)
    (fun _ => 0) (fun _ => le_rfl) ?_ ?_
  · intro r one large
    exact absurd large (not_lt.mpr (initial_supply hn C hc hx hn2 hT root hz r one))
  · simp only [zero_mul,sum_const_zero,add_zero]
    exact final

end Flows

section Loss
variable {n : ℕ} {L' : Family n} {count : ℕ} {root : Fin n} {heads : Fin count → Heads L'}

/-- A label carried by the pool of direction `d`: some orientation of it is a pool pair. -/
def Carried (root : Fin n) (heads : Fin count → Heads L') (d : Dir (Fin count)) (e : Label n) :
    Prop :=
  ∃ u v, PoolPair root heads d u v ∧ s(u,v) = e

/-- The volume of a pool is exactly the portion of its link on the carried labels. -/
theorem pool_volume_eq (por : Fin count → Label n → ℝ) (d : Dir (Fin count)) :
    volume (poolFlow root heads por d) =
      ∑ e, if Carried root heads d e then por d.1 e else 0 := by
  unfold volume
  rw [Fin.sum_univ_castSucc]
  simp only [pool_last_left,sum_const_zero,add_zero]
  have inner : ∀ u : Fin n, (∑ t, poolFlow root heads por d u.castSucc t) =
      ∑ v, if PoolPair root heads d u v then por d.1 s(u,v) else 0 := by
    intro u
    rw [Fin.sum_univ_castSucc]
    simp only [pool_last_right,add_zero,pool_cs]
  simp only [inner]
  rw [← Finset.sum_product' (f := fun u v => if PoolPair root heads d u v then por d.1 s(u,v)
    else 0),Finset.univ_product_univ]
  rw [← Finset.sum_filter (p := fun q : Fin n × Fin n => PoolPair root heads d q.1 q.2)
    (f := fun q : Fin n × Fin n => por d.1 s(q.1,q.2))]
  have inj : ∀ q ∈ univ.filter (fun q : Fin n × Fin n => PoolPair root heads d q.1 q.2),
      ∀ q' ∈ univ.filter (fun q : Fin n × Fin n => PoolPair root heads d q.1 q.2),
      (fun q : Fin n × Fin n => s(q.1,q.2)) q = (fun q : Fin n × Fin n => s(q.1,q.2)) q' →
        q = q' := by
    intro q hq q' hq' e
    have h1 := (mem_filter.mp hq).2.sides
    have h2 := (mem_filter.mp hq').2.sides
    rcases Sym2.eq_iff.mp e with ⟨e1,e2⟩|⟨e1,_⟩
    · exact Prod.ext e1 e2
    · exfalso
      rw [e1] at h1
      exact disjoint_left.mp (side_apart d.1 d.2) h1.1 h2.2
  rw [← Finset.sum_image (f := por d.1) inj,← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨⟨u,v⟩,hp,rfl⟩
    exact ⟨mem_univ _,u,v,(mem_filter.mp hp).2,rfl⟩
  · rintro ⟨_,u,v,hp,rfl⟩
    exact ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

/-- The signed loss of the pools: for each direction, its link price times the portion of its
link on labels that the pool does not carry. -/
theorem pool_loss_eq {x c : Twins.Labels n} {s : Fin count → ℝ} {labels : Fin count → Finset (Label n)}
    (A : PrimaryFlow (offer root heads labels) x c s) (por : Fin count → Label n → ℝ)
    (ha : A.a = poolFlow root heads por) :
    A.loss (fun i => ∑ e, por i e) =
      ∑ d : Dir (Fin count), s d.1 * ∑ e, if Carried root heads d e then 0 else por d.1 e := by
  unfold PrimaryFlow.loss
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ha,pool_volume_eq,← sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

end Loss

section Need
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type} {F : Offer n I P C}
  {H : Hierarchy.Cells (Cities n) V} [Fintype I]

/-- The largest price of a direction into a tail cell (zero if there is none): `s⁺(U)` for a
child `U` of a region. -/
def tailPrice (D : Diagram F H) (s : I → ℝ) (U : Finset (Cities n)) : ℝ :=
  (univ.filter fun d : Dir I => D.tail d = U).fold max 0 (fun d => s d.1)

theorem tailUnit_eq (D : Diagram F H) (s : I → ℝ) (U : Finset (Cities n)) :
    tailUnit D s U = (Column.J:ℝ) * tailPrice D s U := rfl

end Need

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The signed loss of the full pools: each direction loses the portion of its link on labels
without an orientation from its designated head into the opposite side avoiding the root. -/
theorem fullPool_loss_eq {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hT : IsKruskal (-c) T) (root : Fin n) :
    (fullPool hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle) hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m =
      ∑ dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)),
        ((C.fullPrescription T).links L hc hK).s dd.1 *
          ∑ e, if Carried root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle)
            C hT) dd e then 0 else ((C.fullPrescription T).links L hc hK).portion dd.1 e :=
  pool_loss_eq _ _ rfl

/-- What the scalar inequality of `initialFlows` asks of `tab.value z`, in price units: the
signed loss of the pools plus, for each tail cell, `s⁺(U)` times the restoration volume bound
`min(e(U)/2, (e(U)-η)₊/(2-η))`. -/
def initNeed (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) (z : ℝ) : ℝ :=
  (fullPool hn C L hc hK (keep := initKeep x root (Retention.eta z))
      (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) hT root).loss
      ((C.fullPrescription T).links L hc hK).ledger.m +
    ∑ U ∈ PrimaryFlow.Program.tails (fullDiagram hn C hn2 hT hc root
        (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
        (hsingle := initKeep_single x root _)),
      tailPrice (fullDiagram hn C hn2 hT hc root (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _))
        ((C.fullPrescription T).links L hc hK).s U * PrimaryFlow.Program.volumeCap x root z U

/-- The full threshold diagram on the initial retention gives `OnFlows` at `z` as soon as the
table dominates `initNeed` at `z` and the signed input holds. -/
theorem initialFlows_need {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (fullDiagram hn C hn2 hT hc root (keep := initKeep x root (Retention.eta z))
      (htop := initKeep_top x root _) (hsingle := initKeep_single x root _)).ProjAt c)
    (need : initNeed hn C L hc hK hn2 hT root z ≤ tab.value z) :
    Purchase.Offer.Diagram.OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine initialFlows hn C L hc hK hz hn2 hT root est ?_
  have h2 := mul_le_mul_of_nonneg_left need J_nonneg
  unfold initNeed at h2
  rw [mul_add,mul_sum] at h2
  have h1 : ∀ U, tailUnit (fullDiagram hn C hn2 hT hc root
      (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
      (hsingle := initKeep_single x root _)) ((C.fullPrescription T).links L hc hK).s U *
        PrimaryFlow.Program.volumeCap x root z U =
      (Column.J:ℝ) * (tailPrice (fullDiagram hn C hn2 hT hc root
        (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
        (hsingle := initKeep_single x root _)) ((C.fullPrescription T).links L hc hK).s U *
        PrimaryFlow.Program.volumeCap x root z U) := by
    intro U
    unfold tailUnit tailPrice
    ring
  simp only [h1]
  exact h2

/-- `tab` dominates a function at every threshold only if its average dominates the integral:
the head bill pays `γ · tab.average`. -/
theorem Table.integral_le_average (tab : Retention.Table) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (h : ∀ z ∈ Set.Ioo (0:ℝ) 1, f z ≤ tab.value z) :
    (∫ z in (0:ℝ)..1, f z) ≤ tab.average := by
  rw [← tab.integral]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hf tab.integrable ?_
  intro z hz
  exact h z hz

section RootClear
variable {n : ℕ} {L' : Family n} {count : ℕ}

/-- Portions cleared at every link one of whose sides contains the root, as in the paper
("clear both pools wherever either original child contains `r`"). -/
def rootFree (heads : Fin count → Heads L') (root : Fin n) (por : Fin count → Label n → ℝ) :
    Fin count → Label n → ℝ :=
  fun i e => if root ∈ (heads i).side false ∨ root ∈ (heads i).side true then 0 else por i e

variable {heads : Fin count → Heads L'} {root : Fin n} {por : Fin count → Label n → ℝ}

theorem rootFree_le (pnn : ∀ i e, 0 ≤ por i e) (i : Fin count) (e : Label n) :
    rootFree heads root por i e ≤ por i e := by
  unfold rootFree
  split
  · exact pnn i e
  · exact le_rfl

theorem rootFree_nn (pnn : ∀ i e, 0 ≤ por i e) (i : Fin count) (e : Label n) :
    0 ≤ rootFree heads root por i e := by
  unfold rootFree
  split
  · exact le_rfl
  · exact pnn i e

theorem rootFree_pos {i : Fin count} {e : Label n} (h : 0 < rootFree heads root por i e) :
    0 < por i e ∧ root ∉ (heads i).side false ∧ root ∉ (heads i).side true := by
  unfold rootFree at h
  split at h
  · exact absurd h (lt_irrefl 0)
  · rename_i hr
    push Not at hr
    exact ⟨h,hr.1,hr.2⟩

end RootClear

section PosUnit
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type} {F : Offer n I P C}
  {H : Hierarchy.Cells (Cities n) V} [Fintype I] {x c : Edge n → ℝ} {s : I → ℝ}

/-- The unit restoration price of a tail cell counting only directions with a positive pool:
`J s⁺(U)` on tails with an incoming positive pool, zero elsewhere. -/
def tailUnitPos (D : Diagram F H) (A : PrimaryFlow F x c s) (U : Finset (Cities n)) : ℝ :=
  (Column.J:ℝ) * (univ.filter fun d : Dir I => D.tail d = U ∧ ∃ h t, 0 < A.a d h t).fold max 0
    (fun d => s d.1)

theorem tailUnitPos_nonneg (D : Diagram F H) (A : PrimaryFlow F x c s) (U : Finset (Cities n)) :
    0 ≤ tailUnitPos D A U :=
  mul_nonneg J_nonneg ((Finset.le_fold_max 0).mpr (.inl le_rfl))

theorem tailUnitPos_price (D : Diagram F H) (A : PrimaryFlow F x c s)
    (cheap : ∀ l, 0 < A.weight l →
      Cover.p * twinCost c F.root s(l.2.1,l.2.2) ≤ (Column.J:ℝ) * s l.1.1) :
    ∀ l, 0 < A.weight l → Diagram.costs F c (A.column l) ≤ tailUnitPos D A (D.tail l.1) := by
  intro l hl
  rw [A.same_cost hl]
  refine (cheap l hl).trans (mul_le_mul_of_nonneg_left ((Finset.le_fold_max _).mpr
    (.inr ⟨l.1,mem_filter.mpr ⟨mem_univ _,rfl,l.2.1,l.2.2,hl⟩,le_rfl⟩)) J_nonneg)

/-- A tail cell into which no pool is positive costs nothing. -/
theorem tailUnitPos_zero (D : Diagram F H) (A : PrimaryFlow F x c s) (U : Finset (Cities n))
    (none : ∀ d, D.tail d = U → ∀ h t, A.a d h t ≤ 0) : tailUnitPos D A U = 0 := by
  unfold tailUnitPos
  have : (univ.filter fun d : Dir I => D.tail d = U ∧ ∃ h t, 0 < A.a d h t) = ∅ := by
    ext d
    simp only [mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false,not_and,not_exists,
      not_lt]
    exact none d
  rw [this,Finset.fold_empty,mul_zero]

end PosUnit

section CheapGeneric
variable {n : ℕ} {L' : Family n} {count : ℕ} {root : Fin n} {heads : Fin count → Heads L'}
  {labels : Fin count → Finset (Label n)} {x c : Twins.Labels n} {s : Fin count → ℝ}

/-- A pool whose positive portions sit on labels costing at most `μ s_i` is cheap. -/
theorem pool_cheap_of (A : PrimaryFlow (offer root heads labels) x c s)
    (por : Fin count → Label n → ℝ) (ha : A.a = poolFlow root heads por)
    (low : ∀ i u v, u ≠ v → 0 < por i s(u,v) → Cover.p * c s(u,v) ≤ (Column.J:ℝ) * s i) :
    ∀ l, 0 < A.weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤ (Column.J:ℝ) * s l.1.1 := by
  rintro ⟨dd,h,t⟩ hl
  have hl' : 0 < poolFlow root heads por dd h t := by
    change 0 < A.a dd h t at hl
    rw [ha] at hl
    exact hl
  rcases Fin.eq_castSucc_or_eq_last h with ⟨u,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨v,rfl⟩|rfl
    · rw [pool_cs] at hl'
      by_cases hp : PoolPair root heads dd u v
      · rw [ite_eq_left hp] at hl'
        change Cover.p * twinCost c root s(u.castSucc,v.castSucc) ≤ _
        rw [twinCost_castSucc c root hp.ne]
        exact low dd.1 u v hp.ne hl'
      · rw [ite_eq_right hp] at hl'
        exact absurd hl' (lt_irrefl 0)
    · rw [pool_last_right] at hl'
      exact absurd hl' (lt_irrefl 0)
  · rw [pool_last_left] at hl'
    exact absurd hl' (lt_irrefl 0)

/-- A pool with root-cleared portions vanishes in a direction whose tail side contains the
root. -/
theorem pool_root_zero (por : Fin count → Label n → ℝ) (dd : Dir (Fin count))
    (hr : root ∈ (heads dd.1).side (!dd.2)) (h t : Fin (n+1)) :
    poolFlow root heads (rootFree heads root por) dd h t = 0 := by
  have zero : ∀ e, rootFree heads root por dd.1 e = 0 := by
    intro e
    unfold rootFree
    refine ite_eq_left ?_
    cases hb : dd.2
    · rw [hb] at hr
      exact .inr hr
    · rw [hb] at hr
      exact .inl hr
  rcases Fin.eq_castSucc_or_eq_last h with ⟨u,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨v,rfl⟩|rfl
    · rw [pool_cs,zero]
      split_ifs <;> rfl
    · rw [pool_last_right]
  · rw [pool_last_left]

end CheapGeneric

section Cleared
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The surviving pools of the full threshold diagram with the paper's root clearing: the pools
of every link with a side containing the root are cleared. -/
def fullPoolR (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))) x c ((C.fullPrescription T).links L hc hK).s :=
  poolOf (fullLabels d C (T := T))
    (rootFree (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT) root
      ((C.fullPrescription T).links L hc hK).portion)
    (rootFree_nn fun i e => ((C.fullPrescription T).links L hc hK).nn i e)
    (fun i => (sum_le_sum fun e _ => rootFree_le
      (fun i e => ((C.fullPrescription T).links L hc hK).nn i e) i e).trans
        ((((C.fullPrescription T).links L hc hK).total i).trans_le (min_le_left _ _)))
    (fun e => (sum_le_sum fun i _ => rootFree_le
      (fun i e => ((C.fullPrescription T).links L hc hK).nn i e) i e).trans
        ((((C.fullPrescription T).links L hc hK).used e).trans (mass_le_self hx e)))
    (fun i _ h => full_bundle C L hc hK i
      (((C.fullPrescription T).links L hc hK).supported i (rootFree_pos h).1))
    hx.1 (full_pick hn C L hc hK hT root)

theorem fullPoolR_cheap (hT : IsKruskal (-c) T) (root : Fin n) :
    ∀ l, 0 < (fullPoolR hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle)
      hT root).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1 :=
  pool_cheap_of _ _ rfl fun i u v _ hpos => by
    have hp := (rootFree_pos hpos).1
    have hlow : s(u,v) ∈ ((C.fullPrescription T).links L hc hK).lowSet i := by
      unfold CommonLinks.portion at hp
      split at hp
      · assumption
      · exact absurd hp (lt_irrefl 0)
    rw [J_eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hlow).2.le (by norm_num [Cover.p])

/-- With root clearing, no positive pool enters a tail cell containing the root. -/
theorem fullPoolR_root_tail (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)))
    (hr : root.castSucc ∈ (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
      (hsingle := hsingle)).tail dd) (h t : Fin (n+1)) :
    (fullPoolR hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle) hT root).a dd h t
      ≤ 0 := by
  have hr' : root.castSucc ∈ Family.lift ((fullHeads d hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C hT dd.1).side (!dd.2)) := by
    have := Set.mem_toFinset.mp hr
    exact this
  obtain ⟨w,hw,e⟩ := Family.mem_lift.mp hr'
  rw [Fin.castSucc_inj] at e
  subst e
  exact (pool_root_zero (root := w) _ dd hw h t).le

section Flows
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix

/-- `Diagram.OnFlows` for the full threshold diagram on the initial retention with the
root-cleared pools and unit prices only on tails with a positive incoming pool. Tails containing
the root then cost nothing (`fullPoolR_root_tail`, `tailUnitPos_zero`), and the restoration sum
is `J ∑_U s⁺(U) cap_U` over root-free tails with a positive incoming pool, as in `G_η`. -/
theorem initialFlowsR {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (fullDiagram hn C hn2 hT hc root (keep := initKeep x root (Retention.eta z))
      (htop := initKeep_top x root _) (hsingle := initKeep_single x root _)).ProjAt c)
    (final : (Column.J:ℝ) * (fullPoolR hn C L hc hK (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (fullDiagram hn C hn2 hT hc root
          (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
          (hsingle := initKeep_single x root _)),
        tailUnitPos (fullDiagram hn C hn2 hT hc root (keep := initKeep x root (Retention.eta z))
          (htop := initKeep_top x root _) (hsingle := initKeep_single x root _))
          (fullPoolR hn C L hc hK (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) hT root) U *
          PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine fullFlows hn C L hc hK hn2 hT root hz (fullPoolR hn C L hc hK hT root) est
    (tailUnitPos _ _) (tailUnitPos_nonneg _ _)
    (tailUnitPos_price _ _ (fullPoolR_cheap hn C L hc hK hT root))
    (fun _ => 0) (fun _ => le_rfl) ?_ ?_
  · intro r one large
    exact absurd large (not_lt.mpr (initial_supply hn C hc hx hn2 hT root hz r one))
  · simp only [zero_mul,sum_const_zero,add_zero]
    exact final

end Flows
end Cleared

section ClearedNeed
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- With root clearing, a tail cell containing the root has unit price zero. -/
theorem tailUnitPos_root (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (U : Finset (Cities n)) (hU : root.castSucc ∈ U) :
    tailUnitPos (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
      (hsingle := hsingle))
      (fullPoolR hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle) hT root) U = 0 :=
  tailUnitPos_zero _ _ U fun dd hd h t =>
    fullPoolR_root_tail hn C L hc hK hn2 hT root dd (hd ▸ hU) h t

/-- The signed loss of the root-cleared pools: each direction loses the portion of its link on
labels it does not carry, and all portions of links with a side containing the root. -/
theorem fullPoolR_loss_eq (hT : IsKruskal (-c) T) (root : Fin n) :
    (fullPoolR hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle) hT root).loss
        (fun i => ∑ e, rootFree (fullHeads d hn (keep := keep) (htop := htop)
          (hsingle := hsingle) C hT) root ((C.fullPrescription T).links L hc hK).portion i e) =
      ∑ dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)),
        ((C.fullPrescription T).links L hc hK).s dd.1 *
          ∑ e, if Carried root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle)
            C hT) dd e then 0 else rootFree (fullHeads d hn (keep := keep) (htop := htop)
              (hsingle := hsingle) C hT) root ((C.fullPrescription T).links L hc hK).portion dd.1 e :=
  pool_loss_eq _ _ rfl

end ClearedNeed

end Reservations.Laminar
