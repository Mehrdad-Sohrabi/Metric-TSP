import CloudKeepOrient
import CloudKeepMarket
import Reservations.PathAdvanceReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Explicit enumeration of pendant replacements. Coordinates are
the center and leaf, the two senders, and the two remaining neighbors. -/
namespace Reservations.Paper.Basis.Pendant
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600

abbrev Shape := Arc × Arc × Arc

def Matches (n : ℕ) (a : Shape) (U W V Y X Z : Piece n) : Prop :=
  members n a.1.1 = U ∧ members n a.1.2 = W ∧ members n a.2.1.1 = V ∧
  members n a.2.1.2 = Y ∧ members n a.2.2.1 = X ∧ members n a.2.2.2 = Z

def contained (n : ℕ) (K L : Cells) := !(sees K (fun w => !(listedIn n L w)))

def same (n : ℕ) (K L : Cells) := contained n K L && contained n L K

def three (p : History) (a : Shape) :=
  let v := p.1.1
  let neighbors := p.1.2.filter (fun b => adjacent v (a.1.1,b))
  same v.1.1 neighbors [a.2.2.1,a.2.2.2,a.1.2]

def branch (n : ℕ) (E : List Arc) (K : Cells) (U V X : Cell) :=
  listedIn n (Ribbon.access n E (avoids n U K) V) X

def test (p : History) (K : Cells) (E : List Arc) (a : Shape) :=
  let n := p.1.1.1.1
  let U := a.1.1
  let W := a.1.2
  let V := a.2.1.1
  let Y := a.2.1.2
  let X := a.2.2.1
  let Z := a.2.2.2
  ordinary p U && (!(equalCity n V U) && (!(equalCity n Y U) &&
    (!(equalCity n V W) && (!(equalCity n Y W) &&
      (Ribbon.adjacent n E (U,X) && (Ribbon.adjacent n E (U,Z) &&
        (Ribbon.adjacent n E (U,W) && (!(equalCity n X Z) && (!(equalCity n X W) &&
          (!(equalCity n Z W) && (three p a && (branch n E K U V X &&
            branch n E K U Y Z))))))))))))

def grid (K : Cells) : List Shape :=
  let E := K.product K
  E.product (E.product E)

def enumerated (p : History) (K : Cells) (T : List Row) :=
  (grid K).filter (test p K (Sections.links T))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {K L : Cells}

structure Forks (P : PriceRun S B) (J : Finset (Piece n)) (shapes : List Shape) : Prop where
  sound : ∀ a ∈ shapes, q.Fork (q.portion P.tree J) J (members n a.1.1)
    (members n a.1.2) (members n a.2.1.1) (members n a.2.1.2)
    (members n a.2.2.1) (members n a.2.2.2)
  complete : ∀ U W V Y X Z, q.Fork (q.portion P.tree J) J U W V Y X Z →
    ∃ a ∈ shapes, Matches n a U W V Y X Z

theorem contained_iff :
    contained n K L = true ↔ reads n K ⊆ reads n L := by
  simp only [contained,Bool.not_eq_true',← Bool.not_eq_true,sees_iff,listedIn_iff,← reads_iff]
  constructor
  · intro h v hv
    obtain ⟨U,hU,rfl⟩ := reads_iff.mp hv
    exact by_contra fun bad => h ⟨U,hU,bad⟩
  exact fun h ⟨U,hU,bad⟩ => bad (h (reads_iff.mpr ⟨_,hU,rfl⟩))

theorem same_iff : same n K L = true ↔ reads n K = reads n L := by
  rw [same,Bool.and_eq_true,contained_iff,contained_iff]
  exact le_antisymm_iff.symm

theorem product_iff {α β : Type} {a : α} {b : β} {U : List α} {V : List β} :
    (a,b) ∈ U.product V ↔ a ∈ U ∧ b ∈ V := List.mem_product

theorem grid_mem (a : Shape) :
    a ∈ grid K ↔ (a.1.1 ∈ K ∧ a.1.2 ∈ K) ∧
      (a.2.1.1 ∈ K ∧ a.2.1.2 ∈ K) ∧ a.2.2.1 ∈ K ∧ a.2.2.2 ∈ K := by
  rcases a with ⟨⟨u,w⟩,⟨v,y⟩,x,z⟩
  simp only [grid,product_iff]

end
end Reservations.Paper.Basis.Pendant
#print axioms Reservations.Paper.Basis.Pendant.same_iff
