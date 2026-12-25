import Reservations.PaperZeroFunded

/-!
# Constructing the scales, capacities and state factors from the chart

The represented capacities are fixed first. Special vertices are
identified on this geometry alone, before choosing the internal
demands. Thus no flow or feasibility assumption enters the chart.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k M : J} {r : J × Bool} {K N S : Finset J}

def peerRoom (D : System I J A) (j : J) : ℝ :=
  if StateTable.forced D j ∨ representedPath D j then 0 else 1/2

def configure (Z : D.Family) (d c η : J → ℝ) (hd : ∀ j, 0 < d j) (hc : ∀ j, 0 ≤ c j) :
    ZeroData Z where
  scale := d
  room j := if zeroOwner D j then c j else peerRoom D j
  η j := max 0 (min (2/3) (η j))
  pos := hd
  nn j := by
    split
    · exact hc j
    unfold peerRoom
    split <;> norm_num
  small j h := by simp only [ite_eq_right h,peerRoom]; split <;> norm_num
  forced j h := by
    have nz : ¬zeroOwner D j := fun u => u.1 (forced_repr h)
    simp [nz,peerRoom,h]
  path j yes h := by
    have nz : ¬zeroOwner D j := fun u => u.1 yes
    simp [nz,peerRoom,h]
  shift j := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem configure_ready (Z : D.Family) (d c η : J → ℝ) (hd : ∀ j, 0 < d j)
    (hc : ∀ j, 0 ≤ c j) : (configure Z d c η hd hc).Ready := by
  intro j yes no isolated
  have nz : ¬zeroOwner D j := fun u => u.1 yes
  simp [configure,nz,peerRoom,no,isolated]

def seed (Z : D.Family) : ZeroData Z :=
  configure Z (fun _ => 3) (fun _ => 2) (fun _ => 0)
    (fun _ => by norm_num) (fun _ => by norm_num)

theorem configure_burden (Z : D.Family) (d c η : J → ℝ) (hd : ∀ j, 0 < d j)
    (hc : ∀ j, 0 ≤ c j) (K : Finset J) (z : ∀ i ∈ K,zeroOwner D i) :
    (configure Z d c η hd hc).burden K = (seed Z).burden K := by
  refine sum_congr rfl fun j _ => ?_
  by_cases t : touched D K j
  swap
  · simp [net,t]
  have charge : (∑ k ∈ K,(configure Z d c η hd hc).bill j k) = ∑ k ∈ K,(seed Z).bill j k := by
    refine sum_congr rfl fun k hk => sum_congr rfl fun r _ => ?_
    simp [edge,t.1,z _ hk]
  rw [net,net,charge]
  simp [seed,configure,t.1]

/-- The exceptional complementary representations r=u+c, t=u'+c'. -/
def complementary (D : System I J A) (j : J) :=
  ∃ M u c : J, ∃ p f b : Bool, level D j = D.ht M ∧ D.ht c < D.ht u ∧
    D.mark j + D.value M p = D.value u f + D.value c b ∧
    D.mark j + D.value M (!p) = D.value u (!f) + D.value c (!b)

/-- H* has a double higher sum and a lower sum formed by the
partners of the two lower companion slots. -/
def starShape (D : System I J A) (j : J) :=
  ∃ M u c f : J, ∃ p d b e : Bool, level D j = D.ht M ∧
    D.ht c < D.ht u ∧ D.ht f < D.ht u ∧
    D.mark j + D.value M p = D.value u d + D.value c b ∧
    D.mark j + D.value M p = D.value u (!d) + D.value f e ∧
    D.mark j + D.value M (!p) = D.value c (!b) + D.value f (!e)

def doubleHigher (D : System I J A) (j : J) :=
  ∃ M : J, ∃ p : Bool, level D j = D.ht M ∧
    D.height (D.mark j + D.value M (!p)) < D.height (D.mark j + D.value M p) ∧
    twice D (D.mark j + D.value M p)

inductive Band where
  | E | H | star | M | B2 | B1 | L | base
deriving DecidableEq

def band (D : System I J A) (j : J) : Band :=
  if tripleRate D j ≤ 1/4 then .base
  else if complementary D j then .E
  else if 3/8 < tripleRate D j then if starShape D j then .star else .H
  else if 11/32 < tripleRate D j then .M
  else if 5/16 < tripleRate D j then if doubleHigher D j then .B2 else .B1
  else .L

def nextE (Z : D.Family) (j : J) := ∃ k,(seed Z).tightPair j k ∧ band D k = .E

def baseCap (t : ℝ) (next : Prop) : ℝ :=
  if t = 0 then 8/3
  else if t ≤ 1/8 then 13/6
  else if t ≤ 7/32 then if next then 17/8 else 25/12
  else 2

def Band.scale (B : Band) (special db : Prop) : ℝ :=
  if special then if B = .E then 5/2 else 3
  else match B with
  | .E => 2
  | .H => if db then 9/4 else 19/8
  | .star => 9/4
  | .M | .B1 | .L => 5/2
  | .B2 => 19/8
  | .base => 3

def Band.cap (B : Band) (special : Prop) (t : ℝ) (next : Prop) : ℝ :=
  if B = .base then baseCap t next
  else if special then match B with
    | .E => 19/10
    | .H | .B2 => 47/24
    | _ => 2
  else 2

theorem Band.positive (B : Band) (special db : Prop) : 0 < B.scale special db := by
  cases B <;> simp [Band.scale] <;> split_ifs <;> norm_num

theorem Band.nonneg (B : Band) (special : Prop) (t : ℝ) (next : Prop) : 0 ≤ B.cap special t next :=
  by cases B <;> simp [Band.cap,baseCap] <;> split_ifs <;> norm_num

def chart (Z : D.Family) (η : J → ℝ) :=
  configure Z (fun j => (band D j).scale ((seed Z).specialNode j) (doubleSide D j))
    (fun j => (band D j).cap ((seed Z).specialNode j) (tripleRate D j) (nextE Z j))
    η (fun _ => Band.positive ..) (fun _ => Band.nonneg ..)

theorem chart_ready (Z : D.Family) (η : J → ℝ) : (chart Z η).Ready := by unfold chart; apply configure_ready

theorem chart_d (Z : D.Family) (η : J → ℝ) (j : J) :
    (chart Z η).scale j = (band D j).scale ((seed Z).specialNode j) (doubleSide D j) := rfl

theorem chart_c (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j) :
    (chart Z η).room j =
    (band D j).cap ((seed Z).specialNode j) (tripleRate D j) (nextE Z j) := by
  simp [chart,configure,z]

theorem chart_tight (Z : D.Family) (η : J → ℝ) (j k : J) :
    (chart Z η).tightPair j k ↔ (seed Z).tightPair j k := by
  by_cases z : zeroOwner D j ∧ zeroOwner D k
  · have same : (chart Z η).burden {j,k} = (seed Z).burden {j,k} :=
      configure_burden _ _ _ _ _ _ _ (by simp [z.1,z.2])
    rw [tightPair,tightPair,same]
  exact ⟨fun h => (z ⟨h.1,h.2.1⟩).elim,fun h => (z ⟨h.1,h.2.1⟩).elim⟩

theorem chart_special (Z : D.Family) (η : J → ℝ) (j : J) :
    (chart Z η).specialNode j ↔ (seed Z).specialNode j :=
  exists_congr fun k => chart_tight Z η j k

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.chart_tight
