import CloudKeepEntries
import CloudKeepPortions
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Rational cut, pair and band sums for the static site comparisons -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP
set_option maxHeartbeats 1750000
set_option maxRecDepth 8000

abbrev Vecs := ℕ × List ℚ
abbrev Rate := Vectors × ℚ
abbrev Arc := Cell × Cell
abbrev Edge := ℕ × ℕ

def bill (v : Vecs) (g : Edge → Bool) :=
  ((edgePairs v.1).map fun e => if g e then edgeEntry v.1 v.2 e.1 e.2 else 0).sum

def crosses (U : Cell) (e : Edge) :=
  (U.contains e.1 && !(U.contains e.2)) || (U.contains e.2 && !(U.contains e.1))

def border (v : Vectors) (U : Cell) := bill (v.1,v.2.2) (crosses U)
def pair (v : Vectors) (p : Arc) := bill (v.1,v.2.2) (acrossRow (0,p))
def below (v : Rate) (p : Arc) (e : Edge) :=
  acrossRow (0,p) e && decide (edgeEntry v.1.1 v.1.2.1 e.1 e.2 < mu * v.2)

def adjacent (v : Rate) (p : Arc) :=
  !(equalCity v.1.1 p.1 p.2) && !(((edgePairs v.1.1).filter (below v p)).isEmpty)
def link (v : Rate) (p : Arc) :=
  if equalCity v.1.1 p.1 p.2 then 0 else bill (v.1.1,v.1.2.2) (below v p)
def above (v : Rate) (p : Arc) :=
  if equalCity v.1.1 p.1 p.2 then 0 else pair v.1 p - link v p

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {p : Arc}

theorem rat_sum (xs : List ℚ) : (xs.sum : ℝ) = (xs.map ((↑) : ℚ → ℝ)).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem bill_eq (hx : edgeVec n xs = x) (S : Labels n) (g : Edge → Bool)
    (matchEdge : ∀ i j : Fin n, i ≠ j → (g (i.val,j.val) = true ↔ s(i,j) ∈ S)) :
    (bill (n,xs) g:ℝ) = ∑ e ∈ S, x e := by
  rw [bill,rat_sum,List.map_map]
  have sum : (∑ e ∈ S, x e) = ∑ e ∈ completeEdges (Fin n), if e ∈ S then x e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter]
    exact (sum_subset inter_subset_right (fun e he hn => by
      have hs : e ∉ completeEdges (Fin n) := fun h => hn (mem_inter.mpr ⟨h,he⟩)
      induction e using Sym2.ind with
      | _ i j =>
        simp only [completeEdges,mem_filter,mem_univ,true_and,Sym2.mk_isDiag_iff,not_not] at hs
        subst j
        rw [←hx,edgeVec_mk]
        simp [edgeEntry])).symm
  rw [sum,sum_completeEdges_eq_sum_fin_edgePairs n]
  conv_rhs => rw [← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  conv_lhs => rw [← List.map_get_finRange (edgePairs n)]
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  have b := mem_edgePairs_prod.mp (List.get_mem (edgePairs n) j)
  let u : Fin n := ⟨_,b.1.trans b.2⟩
  let v : Fin n := ⟨_,b.2⟩
  change ((if g (u.val,v.val) then edgeEntry n xs u.val v.val else 0:ℚ):ℝ) =
    if s(u,v) ∈ S then x s(u,v) else 0
  have ne : u ≠ v := ne_of_lt b.1
  rw [apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,←hx,edgeVec_mk]
  exact if_congr (matchEdge u v ne) rfl rfl

theorem border_eq (hx : edgeVec n xs = x) (cs : List ℚ) (U : Cell) :
    (border (n,cs,xs) U:ℝ) = cutSum x (members n U) := by
  refine bill_eq hx (cutEdges (members n U)) _ ?_
  intro i j _
  simp only [crosses,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,← mem_members (i:=i),← mem_members (i:=j),mem_cutEdges_pair]

theorem pair_eq (hx : edgeVec n xs = x) (cs : List ℚ)
    (h : Disjoint (members n p.1) (members n p.2)) :
    (pair (n,cs,xs) p:ℝ) = pairSum x (members n p.1) (members n p.2) := by
  rw [← sum_betweenEdges x h]
  refine bill_eq hx _ _ ?_
  intro i j _
  simp only [acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    ← mem_members (i:=i),← mem_members (i:=j),mem_betweenEdges_pair]

structure Context (R : d.Region) (cs xs : List ℚ) (s : ℚ) : Prop where
  metric : edgeVec n cs = c
  solution : edgeVec n xs = x
  level : (s : ℝ) = R.price

theorem low_edge (h : Context R cs xs s) (p : Arc) (i j : Fin n) (ne : i ≠ j) :
    below ((n,cs,xs),s) p (i.val,j.val) = true ↔
      s(i,j) ∈ betweenEdges (members n p.1) (members n p.2) ∩ d.F (R.level+1) := by
  have full : s(i,j) ∈ edgeFinset n := mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp ne⟩
  have eq : (edgeEntry n cs i.val j.val : ℝ) = c s(i,j) := by rw [← h.metric]; rfl
  simp only [below,Bool.and_eq_true,acrossRow,Bool.or_eq_true,List.contains_iff_mem,
    ← mem_members (i:=i),← mem_members (i:=j),decide_eq_true_eq,mem_inter,mem_betweenEdges_pair,
    Bands.F,low,mem_filter,full,true_and]
  rw [← Rat.cast_lt (K:=ℝ),eq,Rat.cast_mul,h.level,d.upper]
  rfl

theorem Context.link_eq (h : Context R cs xs s) (p : Arc) :
    (link ((n,cs,xs),s) p:ℝ) = R.link (members n p.1) (members n p.2) := by
  simp only [link,Region.link,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero]
  exact if_congr (equalCity_iff _ _ _) rfl (bill_eq h.solution _ _ (low_edge h p))

theorem Context.above_eq (h : Context R cs xs s) (p : Arc)
    (u : members n p.1 ∈ R.children) (v : members n p.2 ∈ R.children) :
    (above ((n,cs,xs),s) p:ℝ) = R.above (members n p.1) (members n p.2) := by
  by_cases eq : members n p.1 = members n p.2
  · simp [above,Region.above,Region.mass,Region.link,equalCity_iff,eq]
  simp only [above,equalCity_iff,eq,ite_false,Rat.cast_sub,Region.above,Region.mass,h.link_eq,
    pair_eq h.solution cs (R.children_disjoint u v eq)]

theorem Context.adjacent_iff (h : Context R cs xs s) (p : Arc) :
    adjacent ((n,cs,xs),s) p = true ↔ R.graph.Adj (members n p.1) (members n p.2) := by
  simp only [adjacent,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff,
    List.isEmpty_iff,List.filter_eq_nil_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro no
    by_contra bad
    apply no
    intro e he yes
    have l := mem_edgePairs_prod.mp he
    let i : Fin n := ⟨_,l.1.trans l.2⟩
    let j : Fin n := ⟨_,l.2⟩
    exact bad ⟨_,(low_edge h p i j (ne_of_lt l.1)).mp yes⟩
  rintro ⟨e,he⟩ no
  induction e using Sym2.ind with
  | _ i j =>
    have ne : i ≠ j := mt Sym2.mk_isDiag_iff.mpr
      (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact no _ (mem_edgePairs_prod.mpr ⟨ij,j.isLt⟩) ((low_edge h p i j ne).mpr he)
    exact no _ (mem_edgePairs_prod.mpr ⟨ji,i.isLt⟩)
      ((low_edge h p j i ne.symm).mpr (Sym2.eq_swap ▸ he))

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.adjacent_iff
