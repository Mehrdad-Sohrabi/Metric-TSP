import Reservations.PrimaryLocalFixed

/-!
# The initial flow at marked type-zero vertices (§13)

The internal edge demand is the larger of the actual scaled costs.
Every incidence with a represented neighbor has unit demand, even
if the singleton never remains live. This permits signed savings
in the exceptional local capacity bounds.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family}

def zeroOwner (D : System I J A) (j : J) : Prop :=
  ¬D.Represented (D.mark j) ∧ ¬unmarked D j

def siteEdge (D : System I J A) (j k : J) (r : J × Bool) : Prop :=
  level D k = level D j ∧ D.mark j = D.mark k + D.value r.1 r.2

def representedPath (D : System I J A) (j : J) : Prop :=
  ∃ k, D.Represented (D.mark k) ∧ ∃ r, siteEdge D j k r

theorem siteEdge_symm (D : System I J A) (j k : J) (r : J × Bool) :
    siteEdge D j k r ↔ siteEdge D k j r :=
  ⟨fun h => ⟨h.1.symm,(cancel_right h.2).symm⟩,fun h => ⟨h.1.symm,(cancel_right h.2).symm⟩⟩

theorem no_site_mass (Z : D.Family) (j k : J) (r : J × Bool) (off : ¬siteEdge D j k r) :
    mass Z j k r.1 r.2 = 0 := by
  have no (x : Mask A) (s : J → Bool) : ¬live Z j k r.1 r.2 x s :=
    fun hit => off ⟨hit.1,hit.2.1.2.2.1⟩
  simp [mass,ind,no,D.mean_const]

theorem forced_repr {k : J} (h : StateTable.forced D k) : D.Represented (D.mark k) :=
  h.elim (D.double_repr _) (D.paired_repr _)

structure ZeroData (Z : D.Family) where
  scale : J → ℝ
  room : J → ℝ
  η : J → ℝ
  pos : ∀ j, 0 < scale j
  nn : ∀ j, 0 ≤ room j
  small : ∀ j, ¬zeroOwner D j → room j ≤ 1/2
  forced : ∀ j, StateTable.forced D j → room j = 0
  path : ∀ j, D.Represented (D.mark j) → representedPath D j → room j = 0
  shift : ∀ j, 0 ≤ η j ∧ η j ≤ 2/3

namespace ZeroData
variable (T : ZeroData Z)

def cost (Z : D.Family) (j k : J) (r : J × Bool) := 32 * mass Z j k r.1 r.2

theorem cost_nn (Z : D.Family) (j k : J) (r : J × Bool) : 0 ≤ cost Z j k r :=
  mul_nonneg (by norm_num) (mass_nn _ _ _ _ _)

def edge (j k : J) (r : J × Bool) : ℝ :=
  if siteEdge D j k r then
    if zeroOwner D j ∧ zeroOwner D k then
      max (cost Z j k r / T.scale j) (cost Z j k r / T.scale k)
    else if zeroOwner D j ∨ zeroOwner D k then 1 else 0
  else 0

theorem edge_nn (j k : J) (r : J × Bool) : 0 ≤ T.edge j k r := by
  unfold edge
  split_ifs
  · exact le_max_of_le_left (div_nonneg (cost_nn _ _ _ _) (T.pos _).le)
  all_goals norm_num

theorem edge_symm (j k : J) (r : J × Bool) : T.edge j k r = T.edge k j r := by
  unfold edge cost
  simp only [siteEdge_symm D j k,mass_symm Z j k,
    and_comm,or_comm,max_comm]

def routeData : Routing.Scheme J (J × Bool) where
  weight := T.edge
  capacity := T.room
  nonneg := T.edge_nn
  sym := T.edge_symm

def boundary (D : System I J A) (j k : J) (r : J × Bool) : Prop :=
  ¬zeroOwner D j ∧ zeroOwner D k ∧ siteEdge D j k r

theorem unit {j k : J} {r : J × Bool} (h : boundary D j k r) : T.edge j k r = 1 := by
  simp [edge,h.1,h.2.1,h.2.2]

variable (R : T.routeData.Route)

theorem single_budget (j k : J) (r : J × Bool) :
    T.edge j k r * R.part j k r ≤ T.room j := by
  have pos (k : J) (r : J × Bool) : 0 ≤ T.routeData.weight j k r * R.part j k r :=
    mul_nonneg (T.edge_nn _ _ _) (R.bounds _ _ _).1
  refine le_trans ?_ (R.budget j)
  exact (single_le_sum (fun r _ => pos k r) (mem_univ r)).trans
    (single_le_sum (fun k _ => sum_nonneg fun r _ => pos k r) (mem_univ k))

theorem part_room {j k : J} {r : J × Bool} (h : boundary D j k r) :
    R.part j k r ≤ T.room j := by
  have e := T.single_budget R j k r
  rwa [T.unit h,one_mul] at e

theorem part_small {j k : J} {r : J × Bool} (h : boundary D j k r) :
    R.part j k r ≤ 1/2 := (T.part_room R h).trans (T.small j h.1)

end ZeroData
end Reservations.Selection.System.Transfer
