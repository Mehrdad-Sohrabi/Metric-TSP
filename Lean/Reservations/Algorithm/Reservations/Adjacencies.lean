import Reservations.RegionCount
import Reservations.CommonLinks

/-!
# Computing the ledger from the prescribed adjacency list

At a merger take one fewer adjacency than there are children. Store
the two children, with a cheapest label on each adjacency. A bundle
gets common portions only if its two endpoints survive removal.
Free adjacencies have neither a positive price nor a common bundle.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Bands.Schedules
open scoped Classical
set_option maxHeartbeats 2100000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable (L : D.Schedules hx) {K : Finset (Label n)}

structure Adjacency (D : Bands c x) where
  parent : D.Region
  U : Piece n
  V : Piece n
  left : U ∈ parent.children
  right : V ∈ parent.children
  adjacent : parent.graph.Adj U V

namespace Adjacency
variable (a : Adjacency D)

def labels := betweenEdges a.U a.V
def endpoints : Finset (Piece n) := {a.U, a.V}

theorem sep : Disjoint a.U a.V := a.parent.children_disjoint a.left a.right a.adjacent.ne

theorem nonempty : a.labels.Nonempty := by
  obtain ⟨e,h⟩ := a.adjacent.2
  exact ⟨e,(mem_inter.mp h).1⟩

/-- List the undirected labels in lexicographic order of their two
endpoints. This agrees with the edge table used for exact prices. -/
def rankedPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => ((List.range n).filter (u < ·)).map fun v => (u,v)

private def optimalPair (e : ℕ × ℕ) : Prop :=
  ∃ u v : Fin n, e = (u.val,v.val) ∧ s(u,v) ∈ a.labels ∧
    ∀ t ∈ a.labels, c s(u,v) ≤ c t

private def bestPair := ((rankedPairs n).filter fun e => decide (a.optimalPair e)).headD (0,0)

private theorem bestPair_optimal : a.optimalPair a.bestPair := by
  obtain ⟨e,he,low⟩ := exists_min_image a.labels c a.nonempty
  obtain ⟨u,hu,v,hv,eq⟩ := (mem_filter.mp he).2
  have ne : u ≠ v := fun h => disjoint_left.mp a.sep hu (h.symm ▸ hv)
  have one (i j : Fin n) (lt : i < j) (label : e = s(i,j)) :
      (i.val,j.val) ∈ (rankedPairs n).filter (fun z => decide (a.optimalPair z)) := by
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,?_⟩,
      decide_eq_true ⟨i,j,rfl,label ▸ he,label ▸ low⟩⟩
    exact List.mem_map.mpr ⟨j.val,List.mem_filter.mpr
      ⟨List.mem_range.mpr j.isLt,decide_eq_true lt⟩,rfl⟩
  have mem : a.bestPair ∈ (rankedPairs n).filter (fun z => decide (a.optimalPair z)) := by
    have h : ((rankedPairs n).filter (fun z => decide (a.optimalPair z))) ≠ [] := by
      intro empty
      rcases lt_or_gt_of_ne ne with lt|gt
      · have ht := one u v lt eq
        simp [empty] at ht
      · have ht := one v u gt (eq.trans Sym2.eq_swap)
        simp [empty] at ht
    unfold bestPair
    cases hl : (rankedPairs n).filter (fun z => decide (a.optimalPair z)) with
    | nil => exact (h hl).elim
    | cons => simp
  exact of_decide_eq_true (List.mem_filter.mp mem).2

/-- The first minimizing label in the common order of the price table. -/
def least : Label n :=
  s(a.bestPair_optimal.choose,a.bestPair_optimal.choose_spec.choose)

theorem cheapest : a.least ∈ a.labels ∧ ∀ e ∈ a.labels, c a.least ≤ c e :=
  a.bestPair_optimal.choose_spec.choose_spec.2

theorem first_minimum (u v : Fin n)
    (h : ((rankedPairs n).filter (fun e => decide (∃ i j : Fin n,
      e = (i.val,j.val) ∧ s(i,j) ∈ a.labels ∧ c s(i,j) = c a.least))).headD (0,0) =
        (u.val,v.val)) : a.least = s(u,v) := by
  have pred (e : ℕ × ℕ) : (∃ i j : Fin n, e = (i.val,j.val) ∧ s(i,j) ∈ a.labels ∧
      c s(i,j) = c a.least) ↔ a.optimalPair e := by
    constructor
    · rintro ⟨i,j,rfl,mem,eq⟩
      exact ⟨i,j,rfl,mem,fun t ht => eq.le.trans (a.cheapest.2 t ht)⟩
    rintro ⟨i,j,rfl,mem,low⟩
    exact ⟨i,j,rfl,mem,le_antisymm (low _ a.cheapest.1) (a.cheapest.2 _ mem)⟩
  simp only [pred] at h
  have e := a.bestPair_optimal.choose_spec.choose_spec.1.symm.trans h
  exact congrArg₂ (fun i j : Fin n => s(i,j)) (Fin.ext (congrArg Prod.fst e))
    (Fin.ext (congrArg Prod.snd e))

theorem range : a.parent.price ≤ c a.least ∧ c a.least < (mu:ℝ)*a.parent.price := by
  obtain ⟨e,h⟩ := a.adjacent.2
  obtain ⟨he,hl⟩ := mem_inter.mp h
  have hi : c e < D.s (a.parent.level+1) := (mem_filter.mp hl).2
  rw [D.upper] at hi
  exact ⟨(a.parent.mem_children.mp a.left).1.price a.sep a.cheapest.1,
    (a.cheapest.2 e he).trans_lt hi⟩

theorem price_eq (hc : IsMetric c) {e : Label n} (he : e ∈ a.labels) :
    labelPrice c D.u e = a.parent.price :=
  sibling_merge hc a.left a.right a.adjacent.ne he

theorem same (hc : IsMetric c) {b : Adjacency D} {e : Label n}
    (ha : e ∈ a.labels) (hb : e ∈ b.labels) : a.endpoints = b.endpoints := by
  have eq := (a.price_eq hc ha).symm.trans (b.price_eq hc hb)
  have lev := D.strict_price.injective (show D.s a.parent.level = D.s b.parent.level from eq)
  have agree {A B : Piece n} (u : A ∈ a.parent.children) (v : B ∈ b.parent.children)
      {i : Fin n} (h : i ∈ A) (h' : i ∈ B) : A = B := by
    have p := (a.parent.mem_children.mp u).1
    have q := (b.parent.mem_children.mp v).1
    exact Subset.antisymm (p.mono q lev.le h h') (q.mono p lev.ge h' h)
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp ha).2
  rcases mem_betweenEdges_pair.mp hb with h|h
  · rw [endpoints,endpoints,agree a.left b.left hi h.1,agree a.right b.right hj h.2]
  · rw [endpoints,endpoints,agree a.left b.right hi h.2,agree a.right b.left hj h.1,pair_comm]

def accept (a : Adjacency D) (L : D.Schedules hx) := Disjoint a.endpoints L.removals
def bundle (a : Adjacency D) (L : D.Schedules hx) := if a.accept L then a.labels else ∅

theorem selected {e : Label n} (h : e ∈ a.bundle L) : a.accept L ∧ e ∈ a.labels := by
  unfold bundle at h
  split at h
  · exact ⟨by assumption,h⟩
  simp at h

def fromSite (L : D.Schedules hx) (i : Fin L.m) : Adjacency D :=
  ⟨L.site i,L.U i,L.V i,L.U_mem i,L.V_mem i,(L.avail i).adj⟩

theorem skip_reserved (hc : IsMetric c) (i : Fin L.m)
    {e : Label n} (h : e ∈ pairLabels L i) : e ∉ a.bundle L := by
  intro he
  have eq : a.endpoints = (L.step i).ends := a.same (b := fromSite L i) hc (a.selected L he).2 h
  have hd := (a.selected L he).1
  unfold accept at hd
  rw [eq] at hd
  have hm : L.U i ∈ (L.step i).ends := mem_insert_self _ _
  exact disjoint_left.mp hd hm (mem_biUnion.mpr ⟨i,mem_univ _,hm⟩)
end Adjacency

inductive Link (D : Bands c x) where
  | paid (a : Adjacency D)
  | free (e : Label n) (zero : c e = 0)

namespace Link
def parent : Link D → Option D.Region
  | .paid a => some a.parent
  | .free .. => none

def price : Link D → ℝ
  | .paid a => a.parent.price
  | .free .. => 0

def cheapest : Link D → Label n
  | .paid a => a.least
  | .free e _ => e

def bundle (L : D.Schedules hx) : Link D → Finset (Label n)
  | .paid a => a.bundle L
  | .free .. => ∅

def premium (b : Link D) := if b.price = 0 then 0 else c b.cheapest / b.price - 1

theorem price_nn (b : Link D) : 0 ≤ b.price := by
  cases b with
  | paid a => exact (D.positive _).le
  | free => exact le_rfl

theorem equation (b : Link D) : c b.cheapest = b.price + b.price * b.premium := by
  cases b with
  | paid a =>
    have h : 0 < a.parent.price := D.positive _
    rw [premium,price,ite_eq_right h.ne',mul_sub,mul_div_cancel₀ _ h.ne']
    ring
  | free e h => simp [cheapest,h,price]

theorem cap (b : Link D) : b.premium ≤ (rho:ℝ) := by
  cases b with
  | paid a =>
    have h : 0 < a.parent.price := D.positive _
    rw [premium,price,ite_eq_right h.ne',sub_le_iff_le_add,add_comm,← mu_eq]
    exact ((div_lt_iff₀ h).mpr a.range.2).le
  | free e h => norm_num [premium,price,rho]

end Link

structure Prescription (D : Bands c x) where
  count : ℕ
  link : Fin count → Link D
  mid : Finset (Fin count)
  distinct : ∀ i j a b, link i = .paid a → link j = .paid b →
    a.endpoints = b.endpoints → i = j
  size : ∀ R, (univ.filter fun i => (link i).parent = some R).card + 1 = R.children.card

end Reservations.Grid
