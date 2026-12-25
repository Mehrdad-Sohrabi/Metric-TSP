import Reservations.SoftTodayLabels
import Reservations.SoftTodayMenu

/-!
# Witness prices and the three real accounts

The previous saving is charged to the assigned predecessor. Its extra
factor comes only from a predecessor edge with two ordinary endpoints.
An oriented soft pair is charged to its own labeled adjacency in the
LP discount. No two such pairs use the same label.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W : Finset (Piece n)}
  {U V Y Z : Piece n}

structure LocalPrices (q : Schedule R R.children) (J W : Finset (Piece n)) where
  I : Indexing q
  Q : Book q.F q.U
  H : SimpleGraph (Piece n)
  K : Labels q.final.card
  stop : ℝ
  g : Prices q.F (Q.rate K stop) stop
  l : Label q.final.card → Label n
  p : Piece n → Piece n
  t : Piece n → Piece n
  own : Piece n → Piece n → Prop
  w : Piece n → ℝ
  block : J ∈ q.blocks.blocks
  cyclic : Biconnected R.graph J
  sub : H ≤ R.graph
  tree : connectedOn H J
  system : Candidates R.graph H J W p t
  ordinary : ∀ i ∈ W, i ∈ q.ordinary
  live : ∀ i ∈ W, 0 ≤ w i ∧ w i ≤ 1 - q.loss i - pairSum x i (p i)
  prescribed : ∀ i ∈ W, ∀ j ∈ J, H.Adj i j → I.key i j ∈ K
  labels : ∀ i ∈ W, ∀ j ∈ J, H.Adj i j → l (I.key i j) ∈ Paths.Search.labels q.U (I.key i j)
  directed : ∀ i ∈ W, ∀ j ∈ W, i = p j → j ≠ p i
  soft : ∀ i ∈ W, ∀ j ∈ W, own i j → R.graph.Adj i j ∧ ¬ H.Adj i j
  once : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, own i j → own i k → j = k
  coherent : ∀ i ∈ W, ∀ j ∈ W, own i j → ¬own j i

namespace LocalPrices
variable (A : q.LocalPrices J W)

include A in
theorem final (hu : U ∈ W) : U ∈ q.final :=
  q.blocks.sub _ A.block (A.system.sub hu)

theorem pred (hu : U ∈ W) : A.p U ∈ J := (mem_erase.mp (A.system.interior _ hu).flip.right.1).2
theorem succ (hu : U ∈ W) : A.t U ∈ J := (mem_erase.mp (A.system.interior _ hu).right.1).2

theorem heavy_weight (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ W) :
    A.w U ≤ fh := by
  apply (A.live _ hu).2.trans
  apply Indexing.witness_bound hx hq A.block A.cyclic (A.system.sub hu) (A.ordinary _ hu)
  rw [(A.system.interior _ hu).full]
  exact mem_insert_self _ _

theorem tag (hu : U ∈ W) (hv : V ∈ J) (he : A.H.Adj U V) :
    0 ≤ A.I.tag A.Q A.l U V ∧ A.I.tag A.Q A.l U V ≤ ρ :=
  A.I.tag_range A.Q A.l (A.final hu) (q.blocks.sub _ A.block hv) (A.sub he)
    (A.labels _ hu _ hv he)

variable (hx : x ∈ subtourLP n) (hq : q.Full)

def menu (hx : x ∈ subtourLP n) (hq : q.Full) :
    Candidates.Menu R.graph A.H W A.p A.t where
  weight := A.w
  tag := A.I.tag A.Q A.l
  mass := pairSum x
  basic := fun i j => A.Q.basic (A.I.key i j)
  connection := fun i j => A.g.capped (A.I.key i j)
  owns := A.own
  w_range := fun i h => ⟨(A.live i h).1,A.heavy_weight hx hq h⟩
  pre := fun i h => A.tag h (A.pred h) (A.system.adj_before h A.tree)
  post := fun i h => A.tag h (A.succ h) (A.system.adj_later h A.tree)
  tag_sym := fun i j => by rw [Indexing.tag,Indexing.tag,A.I.swap]
  basic_range := fun _ hi _ hj e => A.Q.basic_range (A.I.mem (A.final hi) (A.final hj) e)
  connection_range := fun _ _ _ _ _ => A.g.capped_range _
  basic_sym := fun i j => by rw [A.I.swap]
  connection_sym := fun i j => by rw [A.I.swap]
  contracted := fun _ hi _ hj e k _ => A.I.same A.Q A.g (A.final hi) (A.final hj)
      (A.sub e) (A.prescribed _ hi _ (A.system.sub hj) e) k
  zero := fun _ hi _ hj e => A.I.contracted_zero A.Q A.g (A.final hi) (A.final hj)
      (A.sub e) (A.prescribed _ hi _ (A.system.sub hj) e)
  directed := A.directed
  soft := A.soft
  once := A.once
  nn := fun _ _ _ _ _ => pairSum_nonneg hx.1 _ _

def first (i : Piece n) := A.I.key i (A.p i)

theorem first_inj : Set.InjOn A.first W := by
  intro i hi j hj he
  rcases A.I.inj (A.final hi) (q.blocks.sub _ A.block (A.pred hi)) (A.final hj)
    (q.blocks.sub _ A.block (A.pred hj)) he with h|h
  · exact h.1
  exact (A.directed _ hi _ hj h.1 h.2.symm).elim

def margin (e : Label q.final.card) :=
  (1 - min 1 (Incidence.mass x q.U e)) * (ρ - min ρ (A.Q.premium (A.l e)))

def previous (i : Piece n) :=
  A.w i * (ρ - min ρ (A.Q.premium (A.l (A.first i))))

theorem margin_nn (e) : 0 ≤ A.margin e :=
  mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_left _ _))

include hx in
theorem first_le (hu : U ∈ W) : A.previous U ≤ A.margin (A.first U) := by
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (min_le_left _ _))
  rw [first,A.I.mass (A.final hu) (q.blocks.sub _ A.block (A.pred hu))]
  have h : 0 ≤ q.loss U := sub_nonneg.mpr (q.link_budget hx (A.final hu))
  linarith only [h,(A.live _ hu).2,min_le_right (1:ℝ) (pairSum x U (A.p U))]

theorem credit_le (F : Labels q.final.card)
    (locked : ∀ i ∈ W, A.p i ∈ W → A.first i ∈ F) :
    (∑ i ∈ W, ((A.menu hx hq).bill i).credit) ≤
      (∑ i ∈ W, A.previous i) + α * (∑ e ∈ F, A.margin e) := by
  have ha : 0 ≤ α := (Rat.cast_nonneg (K:=ℝ)).mpr Paths.Price.triangle.1
  let D := W.filter (fun i => A.p i ∈ W)
  have h₁ : (∑ i ∈ D, A.previous i) ≤ ∑ e ∈ F, A.margin e := by
    refine (sum_le_sum (fun i hi => A.first_le hx (mem_filter.mp hi).1)).trans ?_
    rw [← sum_image (A.first_inj.mono (filter_subset _ _))]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => A.margin_nn e)
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact locked _ (mem_filter.mp hi).1 (mem_filter.mp hi).2
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ ha))
  unfold D
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [Paths.Coupling.Ticket.credit,(A.menu hx hq).retained hi,
    (A.menu hx hq).pre_eq hi,(A.menu hx hq).weight_eq hi]
  by_cases h : A.p i ∈ W
  · simp only [h,↓reduceIte,previous,A₀]
    change (1+α)*A.w i * (ρ-min ρ (A.Q.premium (A.l (A.first i)))) ≤ _
    exact le_of_eq (by ring)
  simp only [h,↓reduceIte,previous,one_mul,mul_zero,add_zero]
  exact le_rfl

def links := (W ×ˢ W).filter (fun a => A.own a.1 a.2)
def edge (e : Piece n × Piece n) := A.I.key e.1 e.2

theorem edge_inj : Set.InjOn A.edge A.links := by
  rintro ⟨i,j⟩ h ⟨k,l⟩ h' e
  obtain ⟨h,o⟩ := mem_filter.mp h
  obtain ⟨h',o'⟩ := mem_filter.mp h'
  obtain ⟨hi,hj⟩ := mem_product.mp h
  obtain ⟨hk,hl⟩ := mem_product.mp h'
  rcases A.I.inj (A.final hi) (A.final hj) (A.final hk) (A.final hl) e with h|h
  · exact Prod.ext h.1 h.2
  have h₁ : i = l := h.1
  have h₂ : j = k := h.2
  subst l k
  exact (A.coherent i hi j hj o o').elim

theorem rebate_le (F : Labels q.final.card) (sub : F ⊆ q.F)
    (included : ∀ i ∈ W, ∀ j ∈ W, A.own i j → A.I.key i j ∈ F ∩ A.Q.chord) :
    (∑ i ∈ W, ∑ j ∈ W, (A.menu hx hq).table.rebate i j) ≤
      ∑ e ∈ F, Incidence.mass x q.U e * A.Q.discount A.g e := by
  have h₁ : A.links.image A.edge ⊆ F := by
    intro e he
    obtain ⟨⟨i,j⟩,hit,rfl⟩ := mem_image.mp he
    obtain ⟨hw,o⟩ := mem_filter.mp hit
    obtain ⟨hi,hj⟩ := mem_product.mp hw
    exact (mem_inter.mp (included _ hi _ hj o)).1
  have nn (e) (he : e ∈ F) (_ : e ∉ A.links.image A.edge) :
      0 ≤ Incidence.mass x q.U e * A.Q.discount A.g e := by
    refine mul_nonneg ?_ (A.Q.discount_nn _ (sub he))
    induction e using Sym2.ind with
    | _ u v => exact pairSum_nonneg hx.1 _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h₁ nn)
  rw [sum_image A.edge_inj]
  let z := fun a : Piece n × Piece n =>
    μ * pairSum x a.1 a.2 * unitH (A.Q.basic (A.edge a)) (A.g.capped (A.edge a))
  have eq : (∑ i ∈ W, ∑ j ∈ W, (A.menu hx hq).table.rebate i j) = ∑ a ∈ A.links, z a := by
    rw [links,sum_filter,Finset.sum_product]
    rfl
  rw [eq]
  refine sum_le_sum ?_
  rintro ⟨i,j⟩ he
  obtain ⟨hw,o⟩ := mem_filter.mp he
  obtain ⟨hi,hj⟩ := mem_product.mp hw
  exact A.I.charged A.Q A.g hx (A.final hi) (A.final hj) (mem_inter.mp (included _ hi _ hj o)).2

end LocalPrices
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.LocalPrices.credit_le
#print axioms Reservations.Bands.Region.Schedule.LocalPrices.rebate_le
