import CloudJointMarkSwitch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Validity of the generated marker program and test menu -/
noncomputable section
namespace Reservations.Paper.Cable.MarkerBuild
open MetricTSP TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked Marker.Lifted
open Flex ChoicesAt
set_option maxHeartbeats 1500000
set_option maxRecDepth 10600
variable {m n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Selection W} {code : ℤ ↪ ℕ} {C : Context} {b : MarkerBuild.Setup}
  {p : Fin B.sites.card → Event} {old : Fin L.m → Past}
  {r : Fin B.sitesᶜ.card → Rest} (full : ∀ R, (L.localPlan R).Full)

local notation "F" => Switch.reversals B full
local notation "D" => Orient.layout B full (F)
local notation "P" => Rotation.plan W (F)

theorem descending_reverse {α : Type} (rows : Fin m → α) :
    ((descending m m).map rows).reverse = (List.finRange m).map rows := by
  have all : suffixSet m m = univ := by ext i; simp [suffixSet]
  have h := congrArg Multiset.card (descending_eq m m le_rfl)
  have len : (descending m m).length = m := by simpa [all] using h
  apply List.ext_getElem
  · simp [len]
  intro j hj hk
  have lt : j < m := by simpa using hk
  let i : Fin m := ⟨j,lt⟩
  have eq := Receipt.reverse_row rows (rows i) m le_rfl i (by omega)
  simp only [Nat.add_sub_cancel,List.getD_eq_getElem?_getD] at eq
  rw [List.getElem?_eq_getElem hj] at eq
  simpa [i,lt] using eq

namespace Input
variable (ok : Input B code C p old)
include ok

theorem effective : Prepared (D).pair (D).fixedOf
    (fun j => (P).U ((D).site j)) (fun j => (P).W ((D).site j))
    (fun j => (entry C (p j)).1) := by
  constructor
  · intro j
    unfold entry
    split <;> exact (ok.pins j).number
  · intro j
    unfold entry
    split <;> exact (ok.pins j).mate
  · intro j
    change Names (if B.pick j ∈ F then B.leftLink full j else B.rightLink full j)
      (entry C (p j)).1.2.1.2.1
    rw [entry,if_congr (ok.changes full j) rfl rfl]
    split
    · exact (ok.pins j).leftLink full
    exact (ok.pins j).rightLink full
  · intro j
    change Names (if B.pick j ∈ F then W.plan.alt (B.pick j) else W.plan.b (B.pick j))
      (entry C (p j)).1.2.1.2.2.1
    rw [entry,if_congr (ok.changes full j) rfl rfl]
    split
    · exact (ok.pins j).alt
    exact (ok.pins j).second
  · intro j
    change Names (if B.pick j ∈ F then W.plan.b (B.pick j) else W.plan.alt (B.pick j))
      (entry C (p j)).1.2.1.2.2.2
    rw [entry,if_congr (ok.changes full j) rfl rfl]
    split
    · exact (ok.pins j).second
    exact (ok.pins j).alt
  · intro j
    change Side ((P).U (B.pick j)) (entry C (p j)).1.2.2.1
    rw [entry,if_congr (ok.changes full j) rfl rfl]
    by_cases a : B.pick j ∈ F
    · rw [ite_eq_left a,(Rotation.rotated W a).1]
      exact (ok.pins j).right.member
    rw [ite_eq_right a,(Orient.unchanged W a).1]
    exact (ok.pins j).left.member
  intro j
  change Side ((P).W (B.pick j)) (entry C (p j)).1.2.2.2
  rw [entry,if_congr (ok.changes full j) rfl rfl]
  by_cases a : B.pick j ∈ F
  · rw [ite_eq_left a,(Rotation.rotated W a).2.1]
    exact (ok.pins j).left.member
  rw [ite_eq_right a,(Orient.unchanged W a).2.1]
  exact (ok.pins j).right.member

theorem labels (j : Fin B.sites.card) :
    (site C (p j)).1 = j.val ∧ ∀ a, Good ((D).reserved j a) ((D).tested j a)
      ((D).S j a) (point (site C (p j)) a) := by
  have cert := (ok.pins j).cardAt full
  constructor
  · unfold site
    split <;> exact cert.rank
  intro a
  change Good ((D).reserved j a) ((D).tested j a)
    ((if B.pick j ∈ F then Rotation.allow B j else B.allow j) a) _
  rw [site,if_congr (ok.changes full j) rfl rfl]
  by_cases rot : B.pick j ∈ F
  · simp only [ite_eq_left rot]
    cases a with
    | on =>
      change Good (if B.pick j ∈ F then B.rightLink full j else B.leftLink full j)
        ((P).U (B.pick j)) _ _
      rw [ite_eq_left rot,(Rotation.rotated W rot).1]
      exact cert.reverse
    | offLeft =>
      change Good (W.plan.a (B.pick j)) ((P).U (B.pick j)) _ _
      rw [(Rotation.rotated W rot).1]
      exact cert.right
    | offRight =>
      change Good (W.plan.a (B.pick j)) ((P).W (B.pick j)) _ _
      rw [(Rotation.rotated W rot).2.1]
      exact cert.left
  simp only [ite_eq_right rot]
  cases a with
  | on =>
    change Good (if B.pick j ∈ F then B.rightLink full j else B.leftLink full j)
      ((P).U (B.pick j)) _ _
    rw [ite_eq_right rot,(Orient.unchanged W rot).1]
    exact cert.plain
  | offLeft =>
    change Good (W.plan.a (B.pick j)) ((P).U (B.pick j)) _ _
    rw [(Orient.unchanged W rot).1]
    exact cert.left
  | offRight =>
    change Good (W.plan.a (B.pick j)) ((P).W (B.pick j)) _ _
    rw [(Orient.unchanged W rot).2.1]
    exact cert.right

end Input
end Reservations.Paper.Cable.MarkerBuild
#print axioms Reservations.Paper.Cable.MarkerBuild.Input.effective
#print axioms Reservations.Paper.Cable.MarkerBuild.Input.labels
