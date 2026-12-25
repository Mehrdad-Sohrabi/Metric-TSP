import CloudWallPhysical
import CloudWallTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compute the specified physical label, resolving cost ties by the ordered cities. -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600

def points (n : ℕ) (K : Cell) := (List.range n).filter K.contains

def crossings (v : Vectors) (U V : Cell) :=
  Receipt.pairs (points v.1 U) (points v.1 V)

def priorIndex (a b : Flex.Index) :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

def ask (v : Vectors) (a : Flex.Index) := Receipt.price (Receipt.tariff v) a

def lowerCost (v : Vectors) (b a : Flex.Index) :=
  let p := ask v a
  let q := ask v b
  decide (p < q) || (decide (p = q) && priorIndex a b)

def unbeaten (v : Vectors) (E : Rows) (b : Flex.Index) :=
  (E.filter (lowerCost v b)).isEmpty

def pioneer (v : Vectors) (U V : Cell) :=
  let F := crossings v U V
  (F.filter (unbeaten v F)).getD 0 (0,0)

noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {A : Board L j} {e : Edge L}
  {v : Vectors} {U V : Cell} {u w : Fin n}

def names (p : Fin n × Fin n) : Flex.Index := (p.1.val,p.2.val)
def valueKey (c : Vec n) (p : Fin n × Fin n) := toLex (c s(p.1,p.2),toLex p)

omit [NeZero n] in
theorem crossings_iff (sz : v.1 = n) {a : Flex.Index} :
    a ∈ crossings v U V ↔ ∃ p : Fin n × Fin n,
      p.1 ∈ members n U ∧ p.2 ∈ members n V ∧ names p = a := by
  rw [crossings,sz]
  constructor
  · intro h
    obtain ⟨i,hi,f⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp f
    simp only [points,List.mem_filter,List.mem_range,List.contains_iff_mem] at hi hk
    exact ⟨(⟨i,hi.1⟩,⟨k,hk.1⟩),mem_members.mpr hi.2,mem_members.mpr hk.2,rfl⟩
  rintro ⟨⟨i,k⟩,hi,hk,rfl⟩
  simp only [mem_members] at hi hk
  simp [Receipt.pairs,points,names,i.isLt,k.isLt,hi,hk]

omit [NeZero n] in
theorem price_name (sz : v.1 = n) (cost : edgeVec n v.2.1 = c) (p : Fin n × Fin n) :
    (ask v (names p):ℝ) = c s(p.1,p.2) := by
  obtain ⟨m,cs,xs⟩ := v
  change m = n at sz
  subst m
  have a : Names s(p.1,p.2) (names p) := ⟨_,_,rfl,rfl⟩
  rw [ask,Receipt.quote_value a,Market.vector_cast,←cost]

omit [NeZero n] in
theorem lowerCost_iff (sz : v.1 = n) (cost : edgeVec n v.2.1 = c) (p q : Fin n × Fin n) :
    lowerCost v (names q) (names p) = true ↔ valueKey c p < valueKey c q := by
  simp only [lowerCost,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,valueKey,
    Prod.Lex.lt_iff,ofLex_toLex,←price_name sz cost,Rat.cast_lt,Rat.cast_inj]
  simp only [priorIndex,Bool.or_eq_true,Bool.and_eq_true,names,
    Fin.ext_iff,Fin.lt_def]
  grind

theorem physical_least (he : e ∈ A.P.contacts)
    (p : Fin n × Fin n) (hu : p.1 ∈ e.2) (hw : p.2 ∈ A.P.B e.1) :
    valueKey c (A.point e) ≤ valueKey c p := by
  obtain ⟨_,_,eq,lo,up⟩ := A.point_spec he
  rcases lt_trichotomy (c (A.label e)) (c s(p.1,p.2)) with lt|same|bad
  · exact Prod.Lex.le_iff.mpr (Or.inl lt)
  · exact Prod.Lex.le_iff.mpr (Or.inr ⟨same,(A.point_choice he).2 p
      (mem_filter.mpr ⟨mem_univ _,hu,hw,same.symm.trans eq,lo.trans same.le,same.ge.trans_lt up⟩)⟩)
  exfalso
  have ne : p.1 ≠ p.2 := fun e' =>
    disjoint_left.mp (A.separate he (A.P.mem_contacts.mp he).1) hu (e'.symm ▸ hw)
  have valid : s(p.1,p.2) ∈ TSPGap.edgeFinset n :=
    mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp ne⟩
  have mem : s(p.1,p.2) ∈ L.contactEdges e.1 (A.P.B e.1) e.2 := by
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,p.2,hw,p.1,hu,Sym2.eq_swap ..⟩,?_⟩
    rw [A.level _ (A.P.mem_contacts.mp he).1]
    exact mem_filter.mpr ⟨valid,bad.trans up⟩
  exact bad.not_ge (eq.le.trans (Bands.least_le mem))

theorem pioneer_spec (sz : v.1 = n) (cost : edgeVec n v.2.1 = c)
    (he : e ∈ A.P.contacts) (hu : members n U = e.2) (hw : members n V = A.P.B e.1) :
    pioneer v U V = names (A.point e) := by
  let E := crossings v U V
  have mem (i) : i ∈ E ↔ ∃ p : Fin n × Fin n,
      p.1 ∈ e.2 ∧ p.2 ∈ A.P.B e.1 ∧ names p = i := by
    simp only [E,crossings_iff sz,hu,hw]
  have win : names (A.point e) ∈ E.filter (unbeaten v E) := by
    obtain ⟨a,b,_⟩ := A.point_spec he
    refine List.mem_filter.mpr ⟨(mem _).mpr ⟨_,a,b,rfl⟩,?_⟩
    rw [unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff]
    intro i hi ok
    obtain ⟨p,u,w,rfl⟩ := (mem _).mp hi
    exact (physical_least he p u w).not_gt ((lowerCost_iff sz cost _ _).mp ok)
  obtain ⟨m,h⟩ := List.mem_filter.mp (Receipt.head_mem (0,0) _ win)
  obtain ⟨p,u,w,rfl'⟩ := (mem _).mp m
  rw [←rfl'] at h
  rw [unbeaten,List.isEmpty_iff,List.filter_eq_nil_iff] at h
  have le : valueKey c p ≤ valueKey c (A.point e) :=
    le_of_not_gt fun lt => h _ (List.mem_filter.mp win).1 ((lowerCost_iff sz cost _ _).mpr lt)
  have eq := le_antisymm le (physical_least he p u w)
  have pp : p = A.point e := congrArg (fun z : ℝ ×ₗ (Fin n ×ₗ Fin n) => ofLex (ofLex z).2) eq
  exact rfl'.symm.trans (congrArg names pp)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.pioneer_spec
