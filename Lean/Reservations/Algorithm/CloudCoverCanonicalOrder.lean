import CloudCoverCanonicalSize
import Reservations.SelectionGraph
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A group order without access to the original merge diagram.
In every nonempty set of groups the first merger of the set uses
no other tree edge of the set in its partner's fundamental path. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

open Relation

def Follow (A : Physical G E) (f : Physical.Sides (n:=n) (I:=I)) (i j : I) : Prop :=
  i ≠ j ∧ primaryRow A.basis f i (.inl j) ≠ 0

def Flat (S : Set I) (f : Physical.Sides (n:=n) (I:=I)) (X : Set (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ x ∈ X, ∀ y ∈ X, f (some i) x.castSucc = f (some i) y.castSucc

theorem crossing_flat (cut : A.Elementary f) {i j : I} (ne : i ≠ j)
    {X Y : Set (Fin n)} (link : Joins (G.left j) X Y)
    (hx : ∀ x ∈ X, ∀ y ∈ X, f (some i) x.castSucc = f (some i) y.castSucc)
    (hy : ∀ x ∈ Y, ∀ y ∈ Y, f (some i) x.castSucc = f (some i) y.castSucc) :
    ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, f (some i) x.castSucc = f (some i) y.castSucc := by
  have split : f (some i) (A.l j).1.castSucc = f (some i) (A.l j).2.castSucc :=
    sub_eq_zero.mp ((cut (some i) (some j)).trans (ite_eq_right (by simpa using ne.symm)))
  obtain ⟨x,hx',y,hy',eq⟩ := Physical.joins_const link (A.left j)
    (fun u => f (some i) u.castSucc) split
  intro u hu v hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact hx u hu v hv
  · exact (hx u hu x hx').trans (eq.trans (hy y hy' v hv))
  · exact (hy u hu y hy').trans (eq.symm.trans (hx x hx' v hv))
  exact hy u hu v hv

theorem first_or_flat (cut : A.Elementary f) (S : Set I)
    {X : Set (Fin n)} (hs : Spans G X) :
    (∃ j ∈ S, ∀ i ∈ S, ¬ Follow A f i j) ∨ Flat S f X := by
  induction hs with
  | singleton v =>
    right
    intro i _ x hx y hy
    rw [Set.mem_singleton_iff.mp hx,Set.mem_singleton_iff.mp hy]
  | @merge X Y j _ _ left right _ a b =>
    rcases a with done|a
    · exact .inl done
    rcases b with done|b
    · exact .inl done
    by_cases hj : j ∈ S
    · refine .inl ⟨j,hj,?_⟩
      intro i hi h
      have same := crossing_flat cut h.1 left (a i hi) (b i hi)
      obtain ⟨x,hx,y,hy,_,eq⟩ := right
      apply h.2
      change f (some i) (A.r j).1.castSucc - f (some i) (A.r j).2.castSucc = 0
      apply sub_eq_zero.mpr
      have hxy := same x (.inl hx) y (.inr hy)
      rcases Sym2.eq_iff.mp ((A.right j).symm.trans eq) with ⟨p,q⟩ | ⟨p,q⟩
      · rw [p,q]; exact hxy
      rw [p,q]; exact hxy.symm
    exact .inr (fun i hi => crossing_flat (i:=i) (j:=j) cut (fun eq => hj (eq ▸ hi)) left (a i hi) (b i hi))

theorem follows_wf (cut : A.Elementary f) (hs : Spans G Set.univ) :
    WellFounded (Follow A f) := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro S hS
  refine (first_or_flat cut S hs).resolve_right ?_
  intro flat
  obtain ⟨i,hi⟩ := hS
  have eq : diff (f (some i)) (A.basis.tree (some i)) = 0 :=
    sub_eq_zero.mpr (flat i hi _ (Set.mem_univ _) _ (Set.mem_univ _))
  rw [cut,ite_eq_left rfl] at eq
  exact one_ne_zero eq

variable [Fintype I]
def reachCount (A : Physical G E) (f : Physical.Sides (n:=n) (I:=I)) (i : I) :=
  (univ.filter fun j => ReflTransGen (Follow A f) i j).card

theorem reach_lt (cut : A.Elementary f) (hs : Spans G Set.univ)
    {i j : I} (h : Follow A f i j) : reachCount A f j < reachCount A f i := by
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,ReflTransGen.head h (mem_filter.mp ha).2⟩,?_⟩
  intro bad
  have e := (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,ReflTransGen.refl⟩))).2
  exact (follows_wf cut hs).transGen.irrefl.irrefl _ (TransGen.head' h e)

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.reach_lt
