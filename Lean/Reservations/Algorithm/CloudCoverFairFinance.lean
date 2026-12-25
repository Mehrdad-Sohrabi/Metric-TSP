import CloudCoverFairSparse
import Reservations.IsoTodayRevised
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Retain both routing witnesses in the actual two-flow argument,
using an integral ticket choice in the first route. The second route
is unrestricted, since its support lies on represented paths. -/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical FixedShares Paper.Fair
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3600000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
section
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ}
    (F₀ : FixedShares Z) (c : PathHall.Room J)

theorem finance_with (zero : F₀.ZeroPaid) (one : bills F₀ c raw)
    (R : (F₀.schedule c).scheme.Route) : Solvency ((F₀.schedule c).table R) raw := by
  let S := F₀.schedule c
  constructor
  · intro j M top no inc C
    have room : S.Room j C 32 (8 - 8 * tripleRate D j) := by
      have hz : number (Z j).code = 0 := no_code no
      refine ⟨0,le_rfl,fun v e => ?_,?_⟩
      · have h := F₀.weight c j C v e
        change 16384 * _ = demand Z j v.1 e / 2 at h
        simp [demand,shared,hz] at h
        unfold S
        rw [h,mul_zero,zero_mul]
      unfold S
      rw [fixed_zero F₀ c j C hz,zero_mul,add_zero]
      exact zero j M top no inc C
    linarith only [S.pays R j C room]
  intro j q hz hp inc p C
  have room : S.Room j C 16384 (price q p C - primaryCount Z j) := by
    refine ⟨1,by norm_num,fun v e => ?_,?_⟩
    · unfold S
      rw [F₀.weight,one_mul]
    rw [one_mul]
    exact one j q hz hp inc C
  linarith only [S.pays R j C room]


end
open TwoFlows

variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {q : D.SinglePair j}
    (reg : D.Regular) (hh : D.Distinct) {raw : J → ℕ}
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
include reg hh hg

theorem sparse_revised (ex : TopExclusion D)
    (p : PrimaryRecords Z raw)
    (sel : ∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j))
    (pay : ∀ j (q : D.SinglePair j), Z j = .single q → paid Z q (raw j))
    (facts : FixedShares.PathFacts Z) (zero : ZeroData.LocalTests Z)
    (paths : FixedShares.Words Z (FixedShares.enlarged Z (revise Z raw))) :
    ∃ M : StateTable Z, Solvency M (revise Z raw) ∧ Sparse M peerLimit := by
  have z := zero.checks reg hh
  let T := ZeroData.chart Z (fun _ => 0)
  have loc : T.Local := ZeroData.chart_local reg hh _ z.saving z.high
  have hall : T.Test := ZeroData.chart_test reg hh hg ex _ z.neighbors
    (ZeroData.shared_geometry reg hh hg ex _ (ZeroData.chart_ready _ _))
  let raw' := revise Z raw
  let T' := reset Z raw' T
  have grid : Grid.OnChart T' := by
    have gc := Grid.chart_ticks Z (fun _ => 0)
    exact ⟨gc.denominators,gc.capacities⟩
  obtain ⟨R,small⟩ := grid.route reg hh (T'.fits hall)
  have covered : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
      primaryCount Z j ≤ localCount Z raw' j := fun _ q hz hp => (revise_records reg hh p).primary_le reg hh q hz hp
  have ad := revise_owners reg hh (owner_pass reg hh hg p sel pay)
  have room := available_enlarged Z raw'
  have bill := variable_bills reg hh ex T R covered ad room
  let c := FixedShares.enlarged Z raw'
  have path := FixedShares.words_fit facts paths
  have fits : ((T'.fixed R).schedule c).scheme.Fits :=
    PathHall.sufficient _ c (demand_nn Z) (demand_symm Z) path
  obtain ⟨R'⟩ := ((T'.fixed R).schedule c).scheme.route fits
  exact ⟨_,finance_with (T'.fixed R) c (T'.zero_paid R reg hh loc) bill R',
    sparse_table reg hh ex facts R small c R'⟩

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.sparse_revised
