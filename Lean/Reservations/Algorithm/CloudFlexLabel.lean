import CloudFlexActive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# From rational portions to landing weights

Each link records its portions by the two original endpoints of the
label. A portion landing across the opposite side contributes to its
near endpoint, except when incident to the root. Multiplicities on
labels are permitted. Only disjointness from the opposite side is
required when reading off the masses of subsets of the wall.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SmallCut
set_option maxHeartbeats 800000

abbrev Part := ℕ × ℕ × ℚ
abbrev Endpoints (n : ℕ) := Fin n × Fin n × ℚ

def deposit (r : ℕ) (O : Cell) (p : Part) : Cell × ℚ :=
  if p.1 == r || p.2.1 == r then ([],0) else
    if O.contains p.2.1 then ([p.1],p.2.2) else
      if O.contains p.1 then ([p.2.1],p.2.2) else ([],0)

def ledger (r : ℕ) (O : Cell) (P : List Part) := P.map (deposit r O)

variable {n : ℕ} {O : Cell} {B : Finset (Fin n)}

def writePart (p : Endpoints n) : Part := (p.1.val,p.2.1.val,p.2.2)

/-- Exact representation even when portions on a label have been split
into several summands, listed in either endpoint order. -/
def RepresentsParts (f : Label n → ℝ) (P : List Part) : Prop :=
  ∃ X : List (Endpoints n), P = X.map writePart ∧
    ∀ g : Label n → ℝ, (X.map fun p => g s(p.1,p.2.1) * p.2.2).sum = ∑ e, g e * f e

theorem singleton_city (i : Fin n) : members n [i.val] = {i} := by
  ext v
  rw [mem_members,List.mem_singleton,mem_singleton,Fin.ext_iff]

noncomputable section
open scoped Classical

def crossing (r : Fin n) (Z B : Finset (Fin n)) (e : Label n) : ℝ :=
  if (∃ u ∈ B, ∃ v ∈ Z, u ≠ r ∧ v ≠ r ∧ s(u,v) = e) then 1 else 0

theorem crossing_eq (r i j : Fin n) (Z B : Finset (Fin n)) :
    crossing r Z B s(i,j) =
      if (i ∈ B ∧ j ∈ Z ∧ i ≠ r ∧ j ≠ r) ∨ (j ∈ B ∧ i ∈ Z ∧ i ≠ r ∧ j ≠ r)
      then 1 else 0 := by
  unfold crossing
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨u,hu,v,hv,hu',hv',he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨hu,hv,hu',hv'⟩
    · exact .inr ⟨hu,hv,hv',hu'⟩
  · rintro (⟨hi,hj,hi',hj'⟩ | ⟨hj,hi,hi',hj'⟩)
    · exact ⟨i,hi,j,hj,hi',hj',rfl⟩
    · exact ⟨j,hj,i,hi,hj',hi',Sym2.eq_swap⟩

theorem deposit_eq (r : Fin n) (p : Endpoints n) (h : Disjoint B (members n O)) :
    let j := deposit r.val O (writePart p)
    (if members n j.1 ⊆ B then (j.2 : ℝ) else 0) =
      crossing r (members n O) B s(p.1,p.2.1) * p.2.2 := by
  obtain ⟨i,j,q⟩ := p
  dsimp only
  rw [crossing_eq]
  have hi : O.contains i.val = true ↔ i ∈ members n O := by rw [List.contains_iff_mem,mem_members]
  have hj : O.contains j.val = true ↔ j ∈ members n O := by rw [List.contains_iff_mem,mem_members]
  simp only [deposit,writePart,Bool.or_eq_true,beq_iff_eq,← Fin.ext_iff,hi,hj]
  by_cases hr : i = r ∨ j = r
  · rcases hr with rfl|rfl <;> simp
  rw [ite_eq_right hr]
  obtain ⟨hir,hjr⟩ := not_or.mp hr
  by_cases hj' : j ∈ members n O
  · have hjb : j ∉ B := fun hb => disjoint_left.mp h hb hj'
    by_cases hib : i ∈ B <;> simp [hj',hjb,hib,singleton_city,hir,hjr]
  by_cases hi' : i ∈ members n O
  · by_cases hjb : j ∈ B <;> simp [hi',hj',hjb,singleton_city,hir,hjr]
  simp [hi',hj']

theorem ledger_eq {c x : Vec n} {d : Bands c x} (A : Adjacency d) (r : Fin n) (b : Bool)
    {f : Label n → ℝ} {P : List Part} (hp : RepresentsParts f P)
    (ho : members n O = sideOf A (!b)) (hd : Disjoint B (sideOf A (!b))) :
    amountAt n (ledger r.val O P) B = massIn A f r b B := by
  obtain ⟨X,rfl,hX⟩ := hp
  rw [amountAt,ledger,List.map_map,List.map_map]
  have h := hX (crossing r (members n O) B)
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg List.sum (List.map_congr_left fun p _ => deposit_eq r p (ho.symm ▸ hd))
  · rw [ho]
    unfold massIn crossing
    exact sum_congr rfl fun e _ => by split <;> simp

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.ledger_eq
