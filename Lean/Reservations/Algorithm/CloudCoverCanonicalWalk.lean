import CloudCoverCanonicalSize
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Connectivity after dropping both members of a group descends
through the merge map. Extra loops can disappear during the merge. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

def Open (G : Groups n I K) (i : I) (x y : Fin n) : Prop :=
  (∃ j, j ≠ i ∧ (G.left j = s(x,y) ∨ G.right j = s(x,y))) ∨
    ∃ k, G.extra k = s(x,y)

theorem Open.turns (b : I → Bool) {i : I} {x y : Fin n} (h : Open G i x y) :
    Open (turn G b) i x y := by
  rcases h with ⟨j,ne,he⟩|ext
  · refine .inl ⟨j,ne,?_⟩
    cases hb : b j <;> simp only [turn,hb,ite_true,Bool.false_eq_true,ite_false]
    · exact he
    exact he.symm
  exact .inr ext

variable (A)

theorem extra_link (e : E) (i : I) {x y : Fin (n+1)} (ac : Across (A.extra e) x y) :
    Relation.ReflTransGen (Open G i) (A.merge x) (A.merge y) := by
  by_cases h : e ∈ Set.range A.keep
  · obtain ⟨k,rfl⟩ := h
    apply Relation.ReflTransGen.single
    refine .inr ⟨k,?_⟩
    rcases ac with eq|eq
    · rw [A.kept,eq]
    rw [A.kept,eq,Sym2.eq_swap]
  have eq := A.drop e h
  rcases ac with t|t <;> rw [t] at eq
  · exact eq ▸ Relation.ReflTransGen.refl
  exact eq.symm ▸ Relation.ReflTransGen.refl

theorem primary_link {i : I} {x y : Fin (n+1)}
    (h : A.basis.survives i x y) :
    Relation.ReflTransGen (Open G i) (A.merge x) (A.merge y) := by
  rcases h with ⟨_|j,hj,ac⟩|⟨j|e,hj,ac⟩
  · exact extra_link A A.root i ac
  · apply Relation.ReflTransGen.single
    refine .inl ⟨j,fun q => hj (congrArg some q),.inl ?_⟩
    change Across (Physical.liftPair (A.l j)) x y at ac
    rw [A.left]
    rcases ac with he|he
    · obtain rfl : (A.l j).1.castSucc = x := congrArg Prod.fst he
      obtain rfl : (A.l j).2.castSucc = y := congrArg Prod.snd he
      rw [A.old,A.old]
    obtain rfl : (A.l j).1.castSucc = y := congrArg Prod.fst he
    obtain rfl : (A.l j).2.castSucc = x := congrArg Prod.snd he
    rw [A.old,A.old,Sym2.eq_swap]
  · apply Relation.ReflTransGen.single
    refine .inl ⟨j,fun q => hj (congrArg Sum.inl q),.inr ?_⟩
    change Across (Physical.liftPair (A.r j)) x y at ac
    rw [A.right]
    rcases ac with he|he
    · obtain rfl : (A.r j).1.castSucc = x := congrArg Prod.fst he
      obtain rfl : (A.r j).2.castSucc = y := congrArg Prod.snd he
      rw [A.old,A.old]
    obtain rfl : (A.r j).1.castSucc = y := congrArg Prod.fst he
    obtain rfl : (A.r j).2.castSucc = x := congrArg Prod.snd he
    rw [A.old,A.old,Sym2.eq_swap]
  exact extra_link A e.val i ac

theorem reaches (del : A.basis.Deletable) (b : I → Bool) (i : I) (v w : Fin n) :
    Relation.ReflTransGen (Open (turn G b) i) v w := by
  have walk : ∀ x y, Relation.ReflTransGen (A.basis.survives i) x y →
      Relation.ReflTransGen (Open G i) (A.merge x) (A.merge y) := by
    intro x y path
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.trans (primary_link A edge)
  have hw := walk _ _ (del i v.castSucc w.castSucc)
  rw [A.old,A.old] at hw
  exact Relation.ReflTransGen.mono (r:=Open G i) (p:=Open (turn G b) i) (fun _ _ e => e.turns b) v w hw

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.reaches
