import RecursiveTSP.ResidualCharges
import RecursiveTSP.GridBudget
import RecursiveTSP.RegionRank

/-!
# Residual block data for an individual merger

The block data contain only the surviving links and the combinatorial
estimates on the residual graph. The prices, rank, excesses, exterior
credits and removed mass are determined by the actual region and
its schedule.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}
  {R : Region d} {r : Fin n} {T : Labels n}

namespace Region
namespace Schedule
variable (q : Schedule R R.children)

def D := max ((∑ U ∈ q.survive, q.loss U) - 2) 0
def QO (Y : Finset (Shore n)) :=
  ∑ U ∈ Y.filter (fun U => q.loss U ≤ 0.013), min (q.loss U) 0.013
def QX (Y : Finset (Shore n)) :=
  ∑ U ∈ Y.filter (fun U => ¬ q.loss U ≤ 0.013), min (q.loss U) 0.013

theorem Q_split (Y : Finset (Shore n)) :
    q.QO Y + q.QX Y = ∑ U ∈ Y, min (q.loss U) 0.013 :=
  sum_filter_add_sum_filter_not _ _ _

end Schedule

def rootFlag (R : Region d) (r : Fin n) : ℝ := if r ∈ R.P then 1 else 0

structure Blocks (q : Schedule R R.children) (r : Fin n) where
  Y : Finset (Shore n)
  safe : ∀ U ∈ Y, q.Safe U
  keep : Finset (Labels n)
  chosen : ∀ h ∈ keep, ∃ U V, U ∈ R.children ∧ V ∈ R.children ∧
    Geometry.Marked x r U V ∧ h = betweenEdges U V
  cc : ℝ
  bridge : ℝ
  hc : 0 ≤ cc
  parts : cc + bridge ≤ q.D / 2
  exposed : ℝ
  forest : exposed ≤ q.removed + cc
  tr : ℕ
  h : ℝ
  two_terminals : h ≤ q.QO Y + 2*(q.E₀ + q.E₁) + R.rootFlag r
  leafY : ℝ
  block_tree : 0 < tr → (tr : ℝ) + 2 ≤ leafY
  incidence : 0.8 * leafY ≤ 2 + q.D + 6*q.E₁ + exposed + (1000/13)*q.QX Y
  bridge_nonneg : 0 ≤ bridge
  rank_count : ((R.children.card - 1 : ℕ) : ℝ) - keep.card ≤ q.removed + 2*R.rootFlag r +
    2*tr + h + cc + (2000/17)*bridge + (2000/3)*q.E₀ + 14*q.E₁ + 404.8*q.QO Y

namespace Blocks
variable {q : Schedule R R.children} (a : Blocks q r)

theorem parent {S : Region d} {q' : Schedule S S.children} (b : Blocks q' r)
    {h : Labels n} (ha : h ∈ a.keep) (hb : h ∈ b.keep) : R.P ⊆ S.P := by
  obtain ⟨A,B,hA,hB,m,rfl⟩ := a.chosen _ ha
  obtain ⟨C,D,hC,hD,_,he⟩ := b.chosen _ hb
  obtain ⟨u,hu⟩ := m.left
  obtain ⟨v,hv⟩ := m.right
  have hf : s(u,v) ∈ betweenEdges C D := by
    rw [← he]
    exact mem_filter.mpr ⟨mem_univ _,u,hu,v,hv,rfl⟩
  obtain ⟨i,hi,j,hj,hij⟩ := (mem_filter.mp hf).2
  have hc := (S.mem_children.mp hC).2 hi
  have hd := (S.mem_children.mp hD).2 hj
  apply LaminarTree.parent_le (R.child_of_mem hA) (R.child_of_mem hB) m.sep hu hv
    (S.child_of_mem hC).big
  · rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
  · rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption

end Blocks

def purchase (R : Region d) (T : Labels n) (i : Fin (Fintype.card ↥(R.buys T))) :=
  c ((Fintype.equivFin ↥(R.buys T)).symm i).val

theorem purchase_bounds (R : Region d) (T : Labels n)
    (i : Fin (Fintype.card ↥(R.buys T))) :
    R.price ≤ R.purchase T i ∧ R.purchase T i ≤ 1.0046 * R.price := by
  let f := (Fintype.equivFin ↥(R.buys T)).symm i
  have h := (R.mem_buys.mp f.property).1
  have hh := d.index_spec f.val h.2.1
  rw [h.2.2,d.succ] at hh
  exact ⟨hh.1,hh.2.le⟩

theorem purchase_sum (R : Region d) (T : Labels n) :
    ∑ i, R.purchase T i = ∑ f ∈ R.buys T, c f := by
  rw [sum_subtype (R.buys T) (fun _ => Iff.rfl)]
  exact (Fintype.equivFin ↥(R.buys T)).symm.sum_comp (fun f => c f.val)

namespace Blocks
variable {q : Schedule R R.children} {r₀ : RootEdge n} {μ : TreeDist n (r₀.restrict x)}
  (a : Blocks q r₀.u₀)

def recd (hx : x ∈ subtourLP n) (hT : IsKruskal (-c) T)
    (hμ : IsMaxEntropyLimit μ) (h₀ : c r₀.edge = 0) : Merge where
  s := R.price
  hs := (d.positive _).le
  rank := Fintype.card ↥(R.buys T)
  kept := a.keep.card
  purchase := R.purchase T
  lo i := (R.purchase_bounds T i).1
  hi i := (R.purchase_bounds T i).2
  E₀ := q.E₀
  E₁ := q.E₁
  R := q.removed
  D := q.D
  QO := q.QO a.Y
  QX := q.QX a.Y
  hE₀ := sum_nonneg fun _ h => R.child_excess hx (q.survive_sub (mem_filter.mp h).1)
  hE₁ := sum_nonneg fun _ h => R.child_excess hx (q.survive_sub (mem_filter.mp h).1)
  hR := q.removed_nn hx
  hD := le_max_right _ _
  hQO := sum_nonneg fun _ h => le_min (q.loss_nn hx (a.safe _ (mem_filter.mp h).1).1) (by norm_num)
  hQX := sum_nonneg fun _ h => le_min (q.loss_nn hx (a.safe _ (mem_filter.mp h).1).1) (by norm_num)
  root := R.rootFlag r₀.u₀
  top := R.rootFlag r₀.u₀
  e := cutSum x R.P - 2
  A := ∑ U ∈ R.candidates, min (pairSum x U R.Pᶜ) 0.013
  q := R.expected hx hμ h₀
  hq := (R.expected_fields hx hμ h₀).1
  hA := (R.expected_fields hx hμ h₀).2.1
  test := by
    by_cases hr : r₀.u₀ ∈ R.P
    · exact Or.inr (ite_eq_left hr)
    exact Or.inl ⟨ite_eq_right hr, (R.expected_fields hx hμ h₀).2.2 hr⟩
  c := a.cc
  bridge := a.bridge
  hc := a.hc
  parts := a.parts
  exposed := a.exposed
  forest := a.forest
  r := a.tr
  h := a.h
  two_terminals := a.two_terminals
  leafY := a.leafY
  block_tree := a.block_tree
  incidence := a.incidence
  bridge_nonneg := a.bridge_nonneg
  rank_count := by
    have he : Fintype.card ↥(R.buys T) = R.children.card - 1 := by
      rw [Fintype.card_coe, ← R.buys_card hT, Nat.add_sub_cancel]
    rw [he]
    exact a.rank_count

end Blocks
end Region
end RecursiveTSP.Price.Grid
