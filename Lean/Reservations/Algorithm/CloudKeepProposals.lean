import CloudCoverPortfolio
import CloudKeepArmSearch
import CloudKeepArmList
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every arm quadruple retained by the enumeration defines a legal column.
For each original column we keep an exact copy, even when several original
columns have the same printed row. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Paths.Graphic Flex SmallCut Laminar
open Classical Purchase Purchase.Offer Purchase.Offer.Diagram
set_option maxHeartbeats 250000
set_option maxRecDepth 8100
variable {n m : ℕ} {L : Family n} {U : Sides}
  {heads : Fin m → Heads L} {labels : Fin m → Finset (Label n)}
  {r : Fin n} {D : Diagram (offer r heads labels) L.cells}
  {d : Dir (Fin m) → ℕ} {u : L.Node → ℕ} {x : Placed D} {w : Blueprint}

structure Blueprint.Reads (U : Sides) (d : Dir (Fin m) → ℕ) (u : L.Node → ℕ)
    (w : Blueprint) (x : Placed D) : Prop where
  header : w.1 = (u x.wall.q,(x.addr false).val,(x.addr true).val)
  dirs : w.2.2 = (d (x.wall.dir false),d (x.wall.dir true))
  side : ∀ b (i : Fin n), i.val ∈ cond b w.2.1.2 w.2.1.1 ↔ i.castSucc ∈ x.wall.side b
  opposite : ∀ b (i : Fin n), i.val ∈ (U.getD (d (x.wall.dir b)) ([],[])).2 ↔
    i.castSucc ∈ D.region (x.wall.dir b).1 (!(x.wall.dir b).2)

namespace Blueprint.Reads

theorem arm_iff (h : Blueprint.Reads U d u w x) (b v : Bool) (p : Pair) :
    p ∈ possibilities n U (cond v w.2.1.2 w.2.1.1) (d (x.wall.dir b)) ↔
      ∃ e : Fin n × Fin n, plainPair e = p ∧
        e.1.castSucc ∈ x.wall.side v ∧ e.2.castSucc ∈ D.region (x.wall.dir b).1 (!(x.wall.dir b).2) := by
  simp only [possibilities_iff,h.side,h.opposite]

theorem both (h : Blueprint.Reads U d u w x) (b : Bool) (p : Pair × Pair) :
    p ∈ choicesFor n U w.2.1 (d (x.wall.dir b)) ↔
      ∃ a : Bool → Fin n × Fin n, (plainPair (a false),plainPair (a true)) = p ∧
        (∀ v, (a v).1.castSucc ∈ x.wall.side v) ∧
        ∀ v, (a v).2.castSucc ∈ D.region (x.wall.dir b).1 (!(x.wall.dir b).2) := by
  have pair : p ∈ choicesFor n U w.2.1 (d (x.wall.dir b)) ↔
      p.1 ∈ possibilities n U w.2.1.1 (d (x.wall.dir b)) ∧
      p.2 ∈ possibilities n U w.2.1.2 (d (x.wall.dir b)) := List.mem_product
  rw [pair]
  constructor
  · intro z
    obtain ⟨l,hl,sl,tl⟩ := (h.arm_iff b false _).mp z.1
    obtain ⟨r,hr,sr,tr⟩ := (h.arm_iff b true _).mp z.2
    exact ⟨fun v => cond v r l,Prod.ext hl hr,by rintro (_|_); exact sl; exact sr,
      by rintro (_|_); exact tl; exact tr⟩
  · rintro ⟨a,rfl,s,t⟩
    exact ⟨(h.arm_iff b false _).mpr ⟨a false,rfl,s false,t false⟩,
      (h.arm_iff b true _).mpr ⟨a true,rfl,s true,t true⟩⟩

theorem present (h : Blueprint.Reads U d u w x) :
    x.proposal d u w.2.1.2 ∈ armRow n U w := by
  simp only [armRow,h.header,h.dirs]
  have z (b : Bool) := (h.both b (plainPair (x.wall.arm b false),plainPair (x.wall.arm b true))).mpr
    ⟨x.wall.arm b,rfl,x.wall.armIn b,x.wall.armOut b⟩
  exact List.mem_map.mpr ⟨_,List.mem_product.mpr ⟨z false,z true⟩,rfl⟩

theorem realize (h : Blueprint.Reads U d u w x) {p : Proposal}
    (hp : p ∈ armRow n U w) :
    ∃ y : Placed D, y.represents w.2.1.2 ∧ y.proposal d u w.2.1.2 = p ∧
      (x.proposal d u w.2.1.2 = p → y = x) := by
  by_cases hit : x.proposal d u w.2.1.2 = p
  · exact ⟨x,h.side true,hit,fun _ => rfl⟩
  simp only [armRow,h.header,h.dirs] at hp
  obtain ⟨⟨a,b⟩,hs,rfl⟩ := List.mem_map.mp hp
  obtain ⟨l,hl,sl,tl⟩ := (h.both false a).mp (List.mem_product.mp hs).1
  obtain ⟨r,hr,sr,tr⟩ := (h.both true b).mp (List.mem_product.mp hs).2
  let y : Placed D := {
    wall := { x.wall with
      arm := fun v => cond v r l
      armIn := by rintro (_|_); exact sl; exact sr
      armOut := by rintro (_|_); exact tl; exact tr }
    addr := x.addr
    valid := x.valid }
  refine ⟨y,h.side true,?_,fun e => (hit e).elim⟩
  subst a b
  rfl

end Blueprint.Reads

theorem arms_spec {J : Type} [Fintype J] {X : J → Placed D} {g : J → Blueprint}
    {W : List Blueprint} (hw : Lists W g) (h : ∀ j, Blueprint.Reads U d u (g j) (X j)) :
    ∃ A : Type, ∃ _ : Fintype A, ∃ Y : A → Placed D, Proposals Y d u (arms n U W) ∧
      ∃ ι : J → A, Function.Injective ι ∧ ∀ j, Y (ι j) = X j := by
  let row (j : J) := armRow n U (g j)
  let A := Σ j : J, Fin (row j).length
  let read (a : A) := (row a.1).get a.2
  choose Y valid matchRow keep using fun a : A =>
    (h a.1).realize (p:=read a) (List.get_mem _ _)
  choose idx indexEq using fun j => List.mem_iff_get.mp (h j).present
  refine ⟨A,inferInstance,Y,⟨fun a => (g a.1).2.1.2,valid,?_⟩,fun j => ⟨j,idx j⟩,?_,?_⟩
  · rw [show (fun a : A => (Y a).proposal d u (g a.1).2.1.2) = read from funext matchRow]
    exact hw.rows (armRow n U)
  · exact fun _ _ e => congrArg Sigma.fst e
  · intro j
    exact keep _ (indexEq j).symm

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.arms_spec
