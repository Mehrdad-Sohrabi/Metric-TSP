import CloudFlexAtlas
import CloudFlexInput
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Constructing all oriented rows from the undirected links

Only one entry per link is required, containing both original sides and
the rational portions indexed by the endpoints of each label. The same
list of cells supplies all the child menus, in both directions.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut
set_option maxHeartbeats 800000

abbrev Link := (Cell × Cell) × List Part

def oriented (J : List Link) := J.flatMap fun v => [v, (v.1.swap,v.2)]

def orient (v : Link) (b : Bool) : Link := if b then (v.1.swap,v.2) else v

def attachAtlas (A : Atlas) (v : Link) : InputRow := (v.1,A,v.2)

def rawRoutes (n r : ℕ) (M : Priority) (X : Cells) (J : List Link) :=
  initialRoutes n r M ((oriented J).map (attachAtlas (atlas n X)))

def rawSignals (n r : ℕ) (M : Priority) (X : Cells) (J : List Link) (D : Cell) :=
  signals n r D (rawRoutes n r M X J)

theorem oriented_map {α : Type} (I : List α) (f : α → Link) :
    oriented (I.map f) = (I ×ˢ [false,true]).map fun i => orient (f i.1) i.2 := by
  induction I with
  | nil => rfl
  | cons a l ih =>
    change _ = ((a,false) :: (a,true) :: (l ×ˢ [false,true])).map _
    simp only [List.map_cons]
    exact congrArg (fun m => f a :: ((f a).1.swap,(f a).2) :: m) ih

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    (hn : 0 < n) (C : ChildTrees d)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (r : Fin n)
    (M : Priority) (Z : Finset (Finset (Fin n)))

local notation "W" => paidWeights C por r
local notation "L" => ofBands d hn

abbrev LinkId := Fin (Fintype.card C.Edge)

structure LinkFor (j : LinkId C) (v : Link) : Prop where
  left : members n v.1.1 = sideOf (paidAdj C j) false
  right : members n v.1.2 = sideOf (paidAdj C j) true
  portions : RepresentsParts (W j) v.2

def ListsLinks (J : List Link) : Prop :=
  ∃ (I : List (LinkId C)) (f : LinkId C → Link), I.Nodup ∧ I.toFinset = univ ∧
    J = I.map f ∧ ∀ j, LinkFor C por r j (f j)

def FamilyOrder (X : Cells) : Prop :=
  ∀ i : Rows C, HonorsTies (L) (sideNode hn (paidAdj C i.1) i.2)
    (router C por r M Z i) (atlas n X)

theorem attachAtlas_spec {X : Cells} (hx : ListsFamily (L) X) (ho : FamilyOrder hn C por r M Z X)
    {j : LinkId C} {v : Link} (hv : LinkFor C por r j v) (b : Bool) :
    InputFor hn C por r M Z (j,b) (attachAtlas (atlas n X) (orient v b)) := by
  refine ⟨?_,?_,?_,atlas_spec hx _,ho (j,b)⟩
  · cases b
    · exact hv.left
    · exact hv.right
  · cases b
    · exact hv.right
    · exact hv.left
  · cases b <;> exact hv.portions

theorem rawRoutes_spec (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B)
    (hmode : Convention hn C por r M Z)
    {X : Cells} (hx : ListsFamily (L) X) (ho : FamilyOrder hn C por r M Z X)
    {J : List Link} (hj : ListsLinks C por r J) :
    Routed hn C por r (rawRoutes n r.val M X J) := by
  obtain ⟨I,f,hi,hall,rfl,hf⟩ := hj
  have hi' : (I ×ˢ [false,true]).Nodup := hi.product (by simp)
  have ha : (I ×ˢ [false,true]).toFinset = univ := by
    ext ⟨j,b⟩
    have h : j ∈ I := List.mem_toFinset.mp (by rw [hall]; exact mem_univ _)
    cases b <;> simp [h]
  unfold rawRoutes initialRoutes
  rw [oriented_map,List.map_map,List.map_map]
  refine routes_spec hn C por r hi' ha ?_
  exact fun i => seed_spec hn C por r M Z hz hmode
    (attachAtlas_spec hn C por r M Z hx ho (hf i.1) i.2)

theorem rawSignals_spec (hz : ∀ B, B ∈ Z ↔ ∃ q ∈ M.2, members n q = B)
    (hmode : Convention hn C por r M Z)
    {X : Cells} (hx : ListsFamily (L) X) (ho : FamilyOrder hn C por r M Z X)
    {J : List Link} (hj : ListsLinks C por r J)
    {D : Cell} (hd : (members n D).Nonempty) :
    Static hn C por r (members n D) (rawSignals n r.val M X J D) :=
  signals_static hn C por r (rawRoutes_spec hn C por r M Z hz hmode hx ho hj) hd

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.rawSignals_spec
