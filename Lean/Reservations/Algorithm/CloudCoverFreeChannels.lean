import CloudCoverNumber
import CloudCoverFree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exactly one printed record per orientation of a zero-cost
tree edge. Finset equality of the edge support alone would allow
the same direction to be charged twice. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Classical TSPGap Flex SmallCut Laminar Grid RecursiveTSP Bands Purchase
set_option maxHeartbeats 1750000
set_option maxRecDepth 8700
variable {n : ℕ} {c : Prices n} {es : Edges} {T : Finset (Label n)}
  (ht : IsKruskal (-(realCost c)) T)

local notation "Z" => zeroEdges (realCost c) T

theorem distinct_free (h : Represents es T.val) (ht : IsKruskal (-(realCost c)) T) :
    (freeEdges (input c) es).Nodup := by
  have nd : (es.map (fun e => s(e.1,e.2))).Nodup := by
    change Multiset.Nodup ((es.map (fun e => s(e.1,e.2)) : List _) : Multiset (Sym2 ℕ))
    rw [show ((es.map (fun e => s(e.1,e.2)) : List _) : Multiset (Sym2 ℕ)) = _ from h]
    exact T.nodup.map (Sym2.map.injective Fin.val_injective)
  rw [List.Nodup,List.pairwise_map] at nd
  apply List.nodup_flatMap.mpr
  constructor
  · intro e he
    obtain ⟨i,j,hi,rfl⟩ := (edge_names h e).mp ⟨_,(List.mem_filter.mp he).1,rfl⟩
    have ne : i ≠ j := fun a => ht.1.1 _ hi (Sym2.mk_isDiag_iff.mpr a)
    simp [orientations,show i.val ≠ j.val from fun a => ne (Fin.ext a)]
  · apply (nd.filter _).imp
    intro u v ne z a b
    apply ne
    have key (e) (hz : z ∈ orientations e) :
        s(z.1.getD 0 0,z.2.getD 0 0) = s(e.1,e.2) := by
      simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · rfl
      exact Sym2.eq_swap
    exact (key _ a).symm.trans (key _ b)

theorem free_raw (h : Represents es T.val) (p : Cell × Cell) :
    p ∈ freeEdges (input c) es ↔
      ∃ i j : Fin n, s(i,j) ∈ Z ∧ ([i.val],[j.val]) = p := by
  constructor
  · intro hp
    obtain ⟨e,he,ho⟩ := List.mem_flatMap.mp hp
    obtain ⟨hm,hz⟩ := List.mem_filter.mp he
    obtain ⟨i,j,hi,rfl⟩ := (edge_names h e).mp ⟨e,hm,rfl⟩
    have eq : realCost c s(i,j) = 0 := by simpa [matrixAt_spec,realCost] using hz
    have mem : s(i,j) ∈ Z := mem_filter.mpr ⟨hi,eq⟩
    simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl
    · exact ⟨i,j,mem,rfl⟩
    exact ⟨j,i,by rw [Sym2.eq_swap];exact mem,rfl⟩
  · rintro ⟨i,j,hij,rfl⟩
    obtain ⟨hm,hz⟩ := mem_filter.mp hij
    obtain ⟨⟨u,v⟩,he,hp⟩ := (edge_names h (i.val,j.val)).mpr ⟨i,j,hm,rfl⟩
    have eq : c s(i,j) = 0 := by simpa [realCost] using hz
    change s(u,v) = s(i.val,j.val) at hp
    rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨he,
        by simp [matrixAt_spec,eq]⟩,by simp [orientations]⟩
    · have zj : c s(j,i) = 0 := by rw [Sym2.eq_swap];exact eq
      exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨he,
        by simp [matrixAt_spec,zj]⟩,by simp [orientations]⟩

def pointOf (T : Finset (Label n)) (c : Prices n) (k : Fin (zeroEdges (realCost c) T).card) (b : Bool) : Fin n :=
  if b then ((zeroEdges (realCost c) T).equivFin.symm k).val.out.2 else ((zeroEdges (realCost c) T).equivFin.symm k).val.out.1

def freeChannel (T : Finset (Label n)) (c : Prices n) (i : Dir (Fin (zeroEdges (realCost c) T).card)) : Cell × Cell :=
  ([ (pointOf T c i.1 i.2).val ],[ (pointOf T c i.1 (!i.2)).val ])

theorem point_label (k : Fin (Z).card) (b : Bool) :
    s(pointOf T c k b,pointOf T c k (!b)) = ((Z).equivFin.symm k).val := by
  cases b
  · exact Quot.out_eq _
  rw [Sym2.eq_swap]
  exact Quot.out_eq _

theorem free_list (h : Represents es T.val) (ht : IsKruskal (-(realCost c)) T) :
    Lists (freeEdges (input c) es) (freeChannel T c) := by
  apply lists_of_nodup (distinct_free h ht)
  · rintro ⟨i,b⟩ ⟨j,d⟩ e
    have hp : pointOf T c i b = pointOf T c j d ∧
        pointOf T c i (!b) = pointOf T c j (!d) := by simpa [freeChannel,Fin.ext_iff] using e
    have he : i = j := by
      apply (Z).equivFin.symm.injective
      apply Subtype.ext
      rw [←point_label i b,←point_label j d,hp.1,hp.2]
    subst j
    have ne := (zero_edge ht i).1
    cases b <;> cases d <;> simp [pointOf,ne,ne.symm] at hp ⊢
  intro p
  rw [free_raw h]
  constructor
  · rintro ⟨i,j,hij,rfl⟩
    let k := (Z).equivFin ⟨s(i,j),hij⟩
    have eq : s(pointOf T c k false,pointOf T c k true) = s(i,j) :=
      (point_label k false).trans (by simp [k])
    rcases Sym2.eq_iff.mp eq with he|he
    · exact ⟨(k,false),by simp [freeChannel,he.1,he.2]⟩
    exact ⟨(k,true),by simp [freeChannel,he.1,he.2]⟩
  · rintro ⟨⟨k,b⟩,rfl⟩
    exact ⟨pointOf T c k b,pointOf T c k (!b),by rw [point_label];exact ((Z).equivFin.symm k).property,rfl⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.free_list
