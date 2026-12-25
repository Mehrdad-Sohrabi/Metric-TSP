import CloudKeepBlueprint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact geometry of an emitted split pattern. Each stored pair of sides
comes from one edge of the original child tree. Conversely each such edge
is visited with every ordered pair of directions accepted at that head. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Flex SmallCut Finset Laminar Bands TSPGap Grid Classical Purchase Purchase.Offer RecursiveTSP Cover Twins
set_option maxHeartbeats 1250000
set_option maxRecDepth 8400
variable {n m : ℕ} {L : Family n} {U : Sides} {V K : Flex.Cells}
  {heads : Fin m → Heads L} {a : Dir (Fin m) ≃ Fin U.length}
  {w : Blueprint} {R : List Flex.Record}
  {c x : Vec n} {d : Bands c x} {C : ChildTrees d} {hn : 0 < n}
  {T : Finset (Label n)} {por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ}
  {r : Fin n} {amount : Piece n → ℝ}

structure PatternFor (C : ChildTrees d) (heads : Fin m → Heads L)
    (f : Dir (Fin m) → ℕ) (u : L.Node → ℕ)
    (Q : d.Region) (i j : Fin Q.children.card) (s : Bool → Dir (Fin m))
    (t : Bool → Fin n) (w : Blueprint) : Prop where
  header : w.1 = (u (heads (s false).1).owner,(t false).val,(t true).val)
  dirs : w.2.2 = (f (s false),f (s true))
  left : members n w.2.1.1 = regionSide C Q i j
  right : members n w.2.1.2 = regionSide C Q j i

theorem patterns_sound (hk : ListsFamily L K) (hd : Channels heads U a)
    (hv : Backs heads (U:=U) a V) (hr : Flex.Records (T:=T) hn C por r amount R)
    (hw : w ∈ patterns n K U V R) :
    ∃ Q : d.Region, ∃ i j : Fin Q.children.card, s(i,j) ∈ C.tree Q ∧ i ≠ j ∧
      ∃ dir : Bool → Dir (Fin m), ∃ z : Bool → Fin n,
      (∀ b, ((heads (dir b).1).head (dir b).2).val = Q.P) ∧
      (∀ b, z b ∈ ((heads (dir b).1).head (!(dir b).2)).val) ∧
      PatternFor C heads (fun t => (a t).val) (nodeNumbers hk).id Q i j dir z w := by
  obtain ⟨e,he,hwe⟩ := List.mem_flatMap.mp hw
  obtain ⟨Q,i,j,hij,ne,hp,hl,hr'⟩ := divisions_sound hr he
  obtain ⟨⟨l,v⟩,hlv,rfl⟩ := List.mem_map.mp hwe
  have both : l ∈ reps ((n,K),U,V) e.1 ∧ v ∈ reps ((n,K),U,V) e.1 :=
    List.mem_product.mp hlv
  obtain ⟨x,u,rfl,ex,hx⟩ := (reps_iff hd hv).mp both.1
  obtain ⟨y,v,rfl,ey,hy⟩ := (reps_iff hd hv).mp both.2
  have owner := ownerIndex_eq hk (heads x.1) x.2 ex
  refine ⟨Q,i,j,hij,ne,fun b => cond b y x,fun b => cond b v u,?_,?_,?_⟩
  · rintro (_|_)
    · exact ex.symm.trans hp
    · exact ey.symm.trans hp
  · rintro (_|_)
    · exact hx
    · exact hy
  · exact ⟨Prod.ext owner rfl,rfl,hl,hr'⟩

theorem patterns_complete (hk : ListsFamily L K) (hd : Channels heads U a)
    (hv : Backs heads (U:=U) a V) (hr : Flex.Records (T:=T) hn C por r amount R)
    (Q : d.Region) (i j : Fin Q.children.card) (edge : s(i,j) ∈ C.tree Q) (ne : i ≠ j)
    (dir : Bool → Dir (Fin m)) (z : Bool → Fin n)
    (head : ∀ b, ((heads (dir b).1).head (dir b).2).val = Q.P)
    (back : ∀ b, z b ∈ ((heads (dir b).1).head (!(dir b).2)).val) :
    ∃ w ∈ patterns n K U V R, PatternFor C heads (fun t => (a t).val) (nodeNumbers hk).id
      Q i j dir z w := by
  obtain ⟨e,he,hq,hl,hr'⟩ := divisions_complete hr Q i j edge ne
  have chosen (b : Bool) : ((a (dir b)).val,(z b).val) ∈ reps ((n,K),U,V) e.1 :=
    (reps_iff hd hv).mpr ⟨dir b,z b,rfl,hq.trans (head b).symm,back b⟩
  have owner := ownerIndex_eq hk (heads (dir false).1) (dir false).2 (hq.trans (head false).symm)
  let reps' := reps ((n,K),U,V) e.1
  let pair (b : Bool) := ((a (dir b)).val,(z b).val)
  have mem : (pair false,pair true) ∈ reps'.product reps' :=
    List.mem_product.mpr ⟨chosen false,chosen true⟩
  refine ⟨_,List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨_,mem,rfl⟩⟩,?_⟩
  exact ⟨Prod.ext owner rfl,rfl,hl,hr'⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.patterns_complete
#print axioms Reservations.Paper.DirectedLP.patterns_sound
