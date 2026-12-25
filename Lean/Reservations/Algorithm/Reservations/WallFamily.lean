import Reservations.WallEntries
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A common auxiliary column list for all three retention rules.
The entire advance and supplementary part of the threshold price
is charged at most once per actual special cell. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
local notation "rt" => Fin.last n
local notation "E" => everyEdge d hx
local notation "por" => portionAt (T:=T) C (E) hc ht
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (rt) enable (other) pick

variable (z : ℝ) (hn2 : 2 ≤ n+1)
local notation "K" => procKeep x (rt) (rule) z
local notation "Ws" => procWalls x (rt) (rule) z
local notation "F" => Ret d hn (K) (procKeep_top x (rt) (rule) z) (procKeep_single x (rt) (rule) z)
local notation "spec" => procChainSpec hn C (E) hc ht hT (rt) (rule) z
local notation "pool" => procChainPool hn C (E) hc ht hT (rt) (rule) z
local notation "cheap" => procChainPool_cheap hn C (E) hc ht hT (rt) (rule) z
local notation "B" => PoolWallWith hn C (E) hc ht (rt) (pool)
local notation "diag" => headDiag hn C hc hn2 hT (rt) (spec)
local notation "tests" => headTests hn C hc hn2 hT (rt) (spec)
local notation "sps" => poolSpsWith hn2 hT (spec) (cheap)
local notation "paid" => fixed (T:=T) hn C L hc ht enable pick (K)
local notation "fee" => unitFee (T:=T) hn C L hc ht enable pick (K)
local notation "allowed" => (fun U => (Column.J:ℝ) * fee U)


theorem family
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (e1 : ∀ K' (P : d.Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : d.Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2) :
    ∃ (m : ℕ) (walls : Fin m → B) (m₂ m₃ : ℕ)
      (walls2 : Fin m₂ → RuleTwo (diag) (tests) (sps walls) x c)
      (walls3 : Fin m₃ → WideWall (diag) (tests) (sps walls) x c)
      (wall : (F).Node × Finset (Cities (n+1)) → ℝ),
      (∀ k, 0 ≤ wall k) ∧
      (∀ D ∈ Ws,
        (∃ i, (walls2 i).w.val.val = D ∧ (walls2 i).price ≤ wall ((walls2 i).q,Family.lift D)) ∨
        (∃ i, (walls3 i).w.val.val = D)) ∧
      (∑ k ∈ allWallKeys (F).cells (tests), bigWall x (rt) z k.2 (wall k) *
         PrimaryFlow.Program.volumeCap x (rt) z k.2) + (∑ i, (walls3 i).budget) ≤
        (Column.J:ℝ) * bill (T:=T) hn C L hc ht enable pick (K) (Ws) := by
  obtain ⟨m,walls,haveD⟩ := entries hn C L hc ht hT enable pick z hn2 e1 e3
  let A₂ := (Ws).filter fun D => ¬ paid D
  let A₃ := (Ws).filter (paid)
  have twoAt (i : Fin A₂.card) :=
    let j := A₂.equivFin.symm i
    (haveD j.val (mem_filter.mp j.property).1).2 (mem_filter.mp j.property).2
  have threeAt (i : Fin A₃.card) :=
    let j := A₃.equivFin.symm i
    (haveD j.val (mem_filter.mp j.property).1).1 (mem_filter.mp j.property).2
  let w₂ := fun i => (twoAt i).choose
  let w₃ := fun i => (threeAt i).choose
  have extra : ∑ i, (w₃ i).budget ≤ ∑ D ∈ A₃, allowed D := by
    rw [← sum_equivFin A₃ (allowed)]
    exact sum_le_sum fun i _ => (threeAt i).choose_spec.2
  obtain ⟨wall,nn,raised,spent⟩ := key_sum (x:=x) (root:=rt) z
    (allWallKeys (F).cells (tests)) A₂ (fun i => (w₂ i).q) (fun i => (w₂ i).price)
    (allowed) (fun i => (twoAt i).choose_spec.2.1)
    (fun _ => mul_nonneg J_nonneg (le_max_left _ _))
    (fun _ h => (procWalls_eligible (rt) (rule) z (mem_filter.mp h).1).1)
    (fun i => (twoAt i).choose_spec.2.2)
  refine ⟨m,walls,A₂.card,A₃.card,w₂,w₃,wall,nn,?_,?_⟩
  · intro D hD
    by_cases on : paid D
    · let j : A₃ := ⟨D,mem_filter.mpr ⟨hD,on⟩⟩
      let i := A₃.equivFin j
      have hit : (A₃.equivFin.symm i).val = D := by simp [i,j]
      exact .inr ⟨i,(threeAt i).choose_spec.1.trans hit⟩
    let j : A₂ := ⟨D,mem_filter.mpr ⟨hD,on⟩⟩
    let i := A₂.equivFin j
    have hit : (A₂.equivFin.symm i).val = D := by simp [i,j]
    exact .inl ⟨i,(twoAt i).choose_spec.1.trans hit,by simpa only [hit] using raised i⟩
  refine (add_le_add spent extra).trans ?_
  unfold bill
  rw [mul_sum,add_comm]
  exact (sum_filter_add_sum_filter_not (Ws) (paid) (allowed)).le

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.family
