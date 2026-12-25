import CloudFlexLabel
import MetricTSP.Algorithm.Edges
import Reservations.SitePools
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Rational construction of the uncleared link portions

Both vectors use the lexicographic order of unordered pairs. Local
input consists only of a parent price and the unordered pair of child
sets. Zeros are kept so that no indexing convention for nonzero
entries is needed. -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SmallCut
open MetricTSP
set_option maxHeartbeats 1600000
set_option maxRecDepth 6200

abbrev PaidRow := ℚ × Cell × Cell
abbrev Vectors := ℕ × List ℚ × List ℚ

def acrossRow (p : PaidRow) (e : ℕ × ℕ) : Bool :=
  (p.2.1.contains e.1 && p.2.2.contains e.2) ||
    (p.2.1.contains e.2 && p.2.2.contains e.1)

def rawPortion (v : Vectors) (p : PaidRow) (e : ℕ × ℕ) : Part :=
  let low := decide (edgeEntry v.1 v.2.1 e.1 e.2 < (Column.mu:ℚ) * p.1)
  (e.1,e.2,if acrossRow p e && low then edgeEntry v.1 v.2.2 e.1 e.2 else 0)

def unscaled (v : Vectors) (p : PaidRow) := (edgePairs v.1).map (rawPortion v p)

def ratio (L : List Part) :=
  let b := (L.map fun q => q.2.2).sum
  if b ≤ 1 then (1:ℚ) else 1/b

def scaled (a : ℚ) (p : Part) : Part := (p.1,p.2.1,a*p.2.2)

def materialize (v : Vectors) (p : PaidRow) :=
  let L := unscaled v p
  (p.2,L.map (scaled (ratio L)))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {A : Adjacency d}
    {cs xs : List ℚ} {p : PaidRow} {f : Label n → ℝ} {L : List Part}

def Faces (A : Adjacency d) (p : PaidRow) : Prop :=
  (p.1:ℝ) = A.parent.price ∧
  ((members n p.2.1 = A.U ∧ members n p.2.2 = A.V) ∨
    (members n p.2.1 = A.V ∧ members n p.2.2 = A.U))

theorem Faces.across (h : Faces A p) (u v : Fin n) :
    acrossRow p (u.val,v.val) = true ↔ s(u,v) ∈ A.labels := by
  simp only [acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    ← mem_members (i:=u),← mem_members (i:=v),Adjacency.labels,mem_betweenEdges_pair]
  rcases h.2 with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> tauto

def uncut (A : Adjacency d) (e : Label n) := if e ∈ lowAll A then x e else 0

theorem Faces.amount (h : Faces A p) (hc : edgeVec n cs = c) (hx : edgeVec n xs = x)
    (u v : Fin n) :
    ((rawPortion (n,cs,xs) p (u.val,v.val)).2.2:ℝ) = uncut A s(u,v) := by
  have eq (u v : Fin n) : (edgeEntry n cs u.val v.val:ℝ) = c s(u,v) := by rw [←hc];rfl
  have val (u v : Fin n) : (edgeEntry n xs u.val v.val:ℝ) = x s(u,v) := by rw [←hx];rfl
  simp only [rawPortion,uncut,lowAll,mem_filter,apply_ite ((↑) : ℚ → ℝ),
    Bool.and_eq_true,decide_eq_true_eq,h.across,val,Rat.cast_zero]
  apply if_congr _ rfl rfl
  rw [← Rat.cast_lt (K:=ℝ),Rat.cast_mul,h.1,eq]

theorem uncut_diag (A : Adjacency d) (e : Label n) (he : e ∉ completeEdges (Fin n)) :
    uncut A e = 0 := by
  refine ite_eq_right fun low => ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [completeEdges,Finset.mem_filter,Finset.mem_univ,true_and,Sym2.mk_isDiag_iff,not_not] at he
    subst j
    rcases mem_betweenEdges_pair.mp (mem_filter.mp low).1 with h|h <;>
      exact disjoint_left.mp A.sep h.1 h.2

theorem unscaled_spec (h : Faces A p) (hc : edgeVec n cs = c) (hx : edgeVec n xs = x) :
    RepresentsParts (uncut A) (unscaled (n,cs,xs) p) := by
  let endpoint := fun j : Fin (edgePairs n).length => (edgePairs n).get j
  have bound (j : Fin (edgePairs n).length) :
      (endpoint j).1 < (endpoint j).2 ∧ (endpoint j).2 < n :=
    mem_edgePairs_prod.mp (List.get_mem _ _)
  let i := fun j => (⟨(endpoint j).1,(bound j).1.trans (bound j).2⟩ : Fin n)
  let k := fun j => (⟨(endpoint j).2,(bound j).2⟩ : Fin n)
  let row := fun j => (i j,k j,(rawPortion (n,cs,xs) p (endpoint j)).2.2)
  refine ⟨(List.finRange _).map row,?_,?_⟩
  · change (edgePairs n).map _ = _
    conv_lhs => rw [← List.map_get_finRange (edgePairs n)]
    rw [List.map_map,List.map_map]
    rfl
  intro g
  rw [List.map_map]
  have reduced : (∑ e, g e * uncut A e) =
      ∑ e ∈ completeEdges (Fin n), g e * uncut A e :=
    (sum_subset (subset_univ _) fun e _ he => by rw [uncut_diag A e he,mul_zero]).symm
  rw [reduced,sum_completeEdges_eq_sum_fin_edgePairs n]
  conv_rhs => rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  exact congrArg (fun t => g s(i j,k j) * t) (h.amount hc hx (i j) (k j))

theorem RepresentsParts.total (h : RepresentsParts f L) :
    (((L.map fun p => p.2.2).sum : ℚ):ℝ) = ∑ e, f e := by
  obtain ⟨X,rfl,all⟩ := h
  have cast (a : List ℚ) : (a.sum:ℝ) = (a.map ((↑) : ℚ → ℝ)).sum := by
    induction a with
    | nil => simp
    | cons _ _ ih => simp [ih]
  rw [cast,List.map_map,List.map_map]
  simpa only [Function.comp_def,writePart,one_mul] using all (fun _ => 1)

theorem RepresentsParts.scaled (h : RepresentsParts f L) (b : ℚ) :
    RepresentsParts (fun e => (b:ℝ)*f e) (L.map (Flex.scaled b)) := by
  obtain ⟨X,rfl,all⟩ := h
  refine ⟨X.map (fun p => (p.1,p.2.1,b*p.2.2)),by rw [List.map_map,List.map_map];rfl,?_⟩
  intro g
  rw [List.map_map]
  have h' := all (fun e => g e * b)
  simpa only [Function.comp_def,Rat.cast_mul,mul_assoc] using h'

theorem materialize_spec (h : Faces A p) (hc : edgeVec n cs = c) (hx : edgeVec n xs = x) :
    RepresentsParts (allPortion A) (materialize (n,cs,xs) p).2 := by
  have raw := unscaled_spec h hc hx
  have total := raw.total
  unfold uncut at total
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at total
  have scale : (ratio (unscaled (n,cs,xs) p):ℝ) = allFactor A := by
    rw [ratio,allFactor,lowAllMass]
    simp only [apply_ite ((↑) : ℚ → ℝ),Rat.cast_one,Rat.cast_inv,one_div,total]
    apply if_congr _ rfl rfl
    rw [← Rat.cast_le (K:=ℝ),total,Rat.cast_one]
  have hh := raw.scaled (ratio (unscaled (n,cs,xs) p))
  simp only [scale,uncut,mul_ite,mul_zero] at hh
  exact hh

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.materialize_spec
