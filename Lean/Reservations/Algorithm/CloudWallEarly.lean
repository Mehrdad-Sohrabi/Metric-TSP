import CloudWallParts
import CloudFlexWalkGuardTime
import CloudKeepEvaluationTime
import Reservations.CloudJointMember
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The cheap contacts of a site at the early threshold -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Assembly.Discount.Cutoff Bands.Schedules Early
open Flex Flex.Measure Cable SmallCut MetricTSP
set_option maxHeartbeats 1650000
set_option maxRecDepth 9200

def threshold (g : Evaluation) :=
  (1 + Column.u) * g.1.2 * (1 + 0.025)

def across (g : Evaluation) (u v : ℕ) :=
  let a := g.2.1.1
  let m := g.1.1
  (a.1.contains v || a.2.contains v) && (!(decide (u = v)) &&
    decide (edgeEntry m.1 m.2.1 u v ≤ threshold g))

def inexpensive (g : Evaluation) (A : Cell) :=
  let V := List.range g.1.1.1
  sees V fun u => A.contains u && sees V (across g u)

def vicinity (g : Evaluation) :=
  g.2.2.2.filter (inexpensive g)

def weight (g : Evaluation) (A : Cell) :=
  link g.1 (g.2.1.1.1,A) + link g.1 (g.2.1.1.2,A)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation}
    {A : Cell} {U : Piece n}

theorem sees_vertices (f : ℕ → Bool) :
    sees (List.range n) f = true ↔ ∃ u : Fin n, f u.val = true :=
  PathBoard.any_vertex n f

namespace Valid
variable (h : Snapshot L i g)
include h

theorem threshold_eq : (threshold g:ℝ) = base L i := by
  unfold threshold base ceiling Spokes.Windows.floorPrice
  push_cast
  rw [h.ctx.level]
  rfl

theorem across_iff (u v : Fin n) :
    across g u.val v.val = true ↔
    v ∈ Both L i ∧ u ≠ v ∧ c s(u,v) ≤ base L i := by
  have eq : (edgeEntry n g.1.1.2.1 u.val v.val:ℝ) = c s(u,v) := by
    rw [← h.ctx.metric]; rfl
  simp only [across,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,List.contains_iff_mem,decide_eq_true_eq,h.size]
  rw [← Rat.cast_le (K:=ℝ),eq,threshold_eq h,← mem_members,← mem_members,
    h.atStep.first,h.atStep.second,Both,mem_union]
  simp only [Fin.ext_iff,Bands.Schedules.U,Bands.Schedules.V,ne_eq]

theorem inexpensive_iff (A : Cell) :
    inexpensive g A = true ↔ Near L i (members n A) := by
  simp only [inexpensive,h.size,sees_vertices,Bool.and_eq_true,List.contains_iff_mem,
    across_iff h,Near,mem_members]

theorem vicinity_eq : ((vicinity g).map (members n)).toFinset = neighbors L i := by
  ext U
  simp only [vicinity,neighbors,← h.final,List.mem_toFinset,List.mem_map,List.mem_filter,
    inexpensive_iff h,mem_filter]
  constructor
  · rintro ⟨A,⟨a,b⟩,rfl⟩
    exact ⟨⟨A,a,rfl⟩,b⟩
  rintro ⟨⟨A,a,rfl⟩,b⟩
  exact ⟨A,⟨a,b⟩,rfl⟩

theorem nearby (ha : A ∈ vicinity g) : members n A ∈ neighbors L i := by
  rw [← vicinity_eq h,List.mem_toFinset]
  exact List.mem_map_of_mem ha

theorem listed (hu : U ∈ neighbors L i) : ∃ A ∈ vicinity g, members n A = U := by
  rw [← vicinity_eq h,List.mem_toFinset,List.mem_map] at hu
  exact hu

theorem link_eq (U V : Cell) :
    (link g.1 (U,V):ℝ) = (L.site i).link (members n U) (members n V) := by
  have e := h.ctx.link_eq (U,V)
  have eq : g.1 = ((n,g.1.1.2.1,g.1.1.2.2),g.1.2) := by
    rw [← h.size]
  rw [eq]
  exact e

theorem weight_eq (A : Cell) :
    (weight g A:ℝ) = (L.site i).load (L.step i) (members n A) := by
  rw [weight,Rat.cast_add,link_eq h,link_eq h,h.atStep.first,h.atStep.second]
  rfl
end Valid
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Valid.vicinity_eq
#print axioms Reservations.Paper.Due.Valid.weight_eq
