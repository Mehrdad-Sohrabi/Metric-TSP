import Reservations.IsoTodayCosts
import Reservations.TransferShares
/-!
# §13, the three isolated estimates in the manuscript coordinates

The first two inequalities hold even before deleting any primary.
The last is a joint inequality with a common primary event for every
type-zero neighbor. Here only the residual pairs and the actual
neighboring rows are supplied, with no auxiliary structural tests.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical Signed.Table
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
    (reg : D.Regular) (hh : D.Distinct)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
include hh in
theorem low_disjoint (B : LowerPair q) (off : ¬paired q) : q.i ≠ B.t := by
  intro eq
  have high : D.mark q.k = D.value B.u B.a + (D.value B.t B.b + D.value q.i q.b) := by
    rw [←add_assoc,←B.eq,tailRow,add_assoc,double_zero,add_zero]
  rw [←eq] at high
  by_cases b : B.b = q.b
  · rw [b,double_zero,add_zero] at high
    exact hh.sep _ _ _ high
  have e : B.b = !q.b := by cases g : B.b <;> cases f : q.b <;> simp_all
  rw [e,add_comm (D.value q.i _),D.partner] at high
  exact off ⟨B.u,B.a,cancelR high⟩

include reg hh
theorem edge_boundary (q : D.SinglePair j) (same : level D y = level D j)
    (un : ¬ D.Represented (D.mark y)) (link : D.mark j = D.mark y + D.value i b) :
    Boundary q y i b := by
  have ht : level D j = D.ht q.k :=
    D.unique_top (D.height_top reg (hh.nz _)) (top_owner q)
  refine ⟨?_,(shared_below reg hh link same).trans_eq ht,un,link⟩
  rw [←ht, ←same]
  exact D.height_top reg (hh.nz y)

variable (bd : Boundary q y i b)
include hg bd
theorem once_estimate (lo : D.ht q.i < D.height (D.mark q.k)) (off : ¬ paired q)
    (B : LowerPair q) (anomaly : D.mark B.u = D.value q.i (!q.b) + D.mark B.t) :
    16384 * charge q i b ≤ 2*(640:ℝ) := by
  have top : D.Top (D.height (D.mark q.k)) (tailRow q) :=
    top_add_below (D.height_top reg (hh.nz q.k)) (fun m hm => (D.top q.i q.b).1 m (lo.trans_le hm))
  have lt := lo.trans_eq (D.unique_top top (D.repr_top _ _ B.lt B.eq))
  exact low_640 hh B hg reg.complete bd lt (low_disjoint hh B off) anomaly

theorem unrepresented_estimate (tw : twice D (row q))
    (hi : D.height (D.mark q.k) = D.ht q.i)
    (un : ¬D.Represented (D.mark q.k)) (off : ¬D.Represented (D.mark q.i)) :
    16384 * charge q i b ≤ 2*(640:ℝ) := by
  have top : D.Top (D.ht q.i) (D.mark q.k) := hi ▸ D.height_top reg (hh.nz q.k)
  exact high_640 hh hg reg.complete bd tw.repr top un off

theorem joint_estimate (tw : twice D (row q))
    (hi : D.height (D.mark q.k) = D.ht q.i) (yes : D.Represented (D.mark q.k))
    {E P : Mask A → (J → Bool) → Prop}
    (dom : ∀ x s, E x s → eligible q i b x s ∧ ¬P x s) :
    counted D j P + 16384 * (2 * D.mean (fun x s => ind (E x s))) ≤
      counted D j (promoted q P) + 1440 := by
  obtain ⟨k,hk⟩ := tw
  obtain ⟨t,e,lt,he⟩ := hk false
  obtain ⟨z,f,lz,hf⟩ := hk true
  let B : LowerPair q := ⟨k,t,false,e,lt,he⟩
  let C : LowerPair q := ⟨k,z,true,f,lz,hf⟩
  have top : D.Top (D.ht q.i) (D.mark q.k) := hi ▸ D.height_top reg (hh.nz q.k)
  exact joint720 reg.complete hh B C bd hg top yes rfl rfl dom

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.once_estimate
#print axioms Reservations.Selection.System.Transfer.Isolated.unrepresented_estimate
#print axioms Reservations.Selection.System.Transfer.Isolated.joint_estimate
