import CloudCoverCanonicalWalk
import CloudCoverDecode
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A fixed split of the printed graph. Its tree has one extra leaf
and every surviving extra is a distinct chord, including repeated
copies of a label. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

open Paths.Graphic

theorem pair_exists (e : Edge n) :
    ∃ a : Fin n × Fin n, e = s(a.1,a.2) ∧
      coordinates n (Scan.number e+1) = (a.1.val,a.2.val) := by
  obtain ⟨u,v,eq,p⟩ := coordinates_names e
  exact ⟨(u,v),eq,p⟩

def ends (e : Edge n) : Fin n × Fin n := (pair_exists e).choose

theorem ends_edge (e : Edge n) : e = s((ends e).1,(ends e).2) :=
  (pair_exists e).choose_spec.1

theorem ends_names (e : Edge n) :
    coordinates n (Scan.number e+1) = ((ends e).1.val,(ends e).2.val) :=
  (pair_exists e).choose_spec.2

def standard (G : Groups n I K) (u : Fin n) : Physical G (Option K) where
  l i := ends (G.left i)
  r i := ends (G.right i)
  extra k := k.elim (u.castSucc,Fin.last n) (fun j => Physical.liftPair (ends (G.extra j)))
  root := none
  head := u
  twin := rfl
  merge := mergeMap u
  old := mergeMap_castSucc u
  keep := ⟨some,fun _ _ h => Option.some.inj h⟩
  left i := ends_edge _
  right i := ends_edge _
  kept k := by
    change G.extra k = s(mergeMap u (ends (G.extra k)).1.castSucc,
      mergeMap u (ends (G.extra k)).2.castSucc)
    rw [mergeMap_castSucc,mergeMap_castSucc]
    exact ends_edge _
  drop e he := by
    cases e with
    | none => exact (mergeMap_castSucc u u).trans (mergeMap_last u).symm
    | some k => exact (he ⟨k,rfl⟩).elim

theorem crossing {e : Edge n} {x y : Fin n} (eq : e = s(x,y)) :
    Across (Physical.liftPair (ends e)) x.castSucc y.castSucc := by
  rcases Sym2.eq_iff.mp ((ends_edge e).symm.trans eq) with ⟨a,b⟩|⟨a,b⟩
  · exact .inl (Prod.ext (congrArg Fin.castSucc a) (congrArg Fin.castSucc b))
  exact .inr (Prod.ext (congrArg Fin.castSucc a) (congrArg Fin.castSucc b))

variable (u : Fin n)

theorem standard_link {i : I} {x y : Fin n} (h : Open G i x y) :
    (standard G u).basis.survives i x.castSucc y.castSucc := by
  rcases h with ⟨j,hj,e|e⟩ | ⟨k,e⟩
  · exact .inl ⟨some j,fun q => hj (Option.some.inj q),crossing e⟩
  · exact .inr ⟨.inl j,fun q => hj (Sum.inl.inj q),crossing e⟩
  exact .inr ⟨.inr ⟨some k,by simp [standard]⟩,by simp [Physical.basis],crossing e⟩

theorem standard_connected (H : ∀ i x y, Relation.ReflTransGen (Open G i) x y) :
    (standard G u).basis.Deletable := by
  intro i
  let R := (standard G u).basis.survives i
  have lift (x y : Fin n) : Relation.ReflTransGen R x.castSucc y.castSucc := by
    have hw := H i x y
    induction hw with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (standard_link u e)
  have a : R u.castSucc (Fin.last n) := .inl ⟨none,by simp,.inl rfl⟩
  have b : R (Fin.last n) u.castSucc := .inl ⟨none,by simp,.inr rfl⟩
  intro x y
  refine Fin.lastCases ?_ (fun z => ?_) x
  · exact Fin.lastCases Relation.ReflTransGen.refl
      (fun j => Relation.ReflTransGen.head b (lift u j)) y
  exact Fin.lastCases ((lift z u).tail a) (lift z) y

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.standard_connected
