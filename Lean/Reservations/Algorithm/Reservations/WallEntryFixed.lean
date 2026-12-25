import Reservations.WallBill
import Reservations.WallCatalog
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! For each special cell a finite subset of the pool suffices.
The certificate remains valid for any enlarged list of columns. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 740000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
local notation "root" => Fin.last n
local notation "E" => everyEdge d hx
local notation "por" => portionAt (T:=T) C (E) hc ht
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick

variable (z : ℝ) (hn2 : 2 ≤ n+1)
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "F" => Ret d hn (K) (procKeep_top x (root) (rule) z) (procKeep_single x (root) (rule) z)
local notation "spec" => procChainSpec hn C (E) hc ht hT (root) (rule) z
local notation "pool" => procChainPool hn C (E) hc ht hT (root) (rule) z
local notation "cheap" => procChainPool_cheap hn C (E) hc ht hT (root) (rule) z
local notation "B" => PoolWallWith hn C (E) hc ht (root) (pool)
local notation "diag" => headDiag hn C hc hn2 hT (root) (spec)
local notation "tests" => headTests hn C hc hn2 hT (root) (spec)
local notation "sps" => poolSpsWith hn2 hT (spec) (cheap)
local notation "paid" => fixed (T:=T) hn C L hc ht enable pick (K)
local notation "fee" => unitFee (T:=T) hn C L hc ht enable pick (K)
local notation "allowed" => (fun U => (Column.J:ℝ) * fee U)


def supplied (D : Piece (n+1)) (m : ℕ) (walls : Fin m → B) : Prop :=
  (paid D → ∃ W : WideWall (diag) (tests) (sps walls) x c,
    W.w.val.val = D ∧ W.budget ≤ allowed D) ∧
  (¬ paid D → ∃ W : RuleTwo (diag) (tests) (sps walls) x c,
    W.w.val.val = D ∧ 0 ≤ W.price ∧ W.price * ((cutSum x D - 2) / 2) ≤ allowed D)

variable {D : Piece (n+1)}
local notation "goal" => supplied hn C L hc ht hT enable pick z hn2

theorem as_child (P : d.Region) (hr : (root) ∉ P.P) (kept : K P.P) :
    ∃ (u : (F).Node) (w : (F).Child u), w.val.val = P.P := by
  have mem : P.P ∈ (F).sets :=
    mem_filter.mpr ⟨(mem_ofBands d hn).mpr (.inl ⟨_,P.upper⟩),kept⟩
  let a : (F).Node := ⟨P.P,mem⟩
  let b : (F).Node := ⟨univ,(F).top⟩
  have lt : a < b := (F).lt_iff.mpr ⟨subset_univ _,fun h => hr (h (mem_univ _))⟩
  obtain ⟨u,hu⟩ := (F).exists_parent lt
  exact ⟨u,⟨a,hu⟩,rfl⟩

theorem fixed_entry (hr : (root) ∉ D) (kept : K D) (on : paid D)
    (e1 : ∀ K' (P : d.Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : d.Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2) :
    ∃ w : Finset B, ∀ (m : ℕ) (walls : Fin m → B), lists w walls → goal D m walls := by
  let s := on.choose
  let P := s.R
  have eq : P.P = D := s.hR
  have hp : (root) ∉ P.P := by rwa [eq]
  obtain ⟨u,w,hw⟩ := as_child (T:=T) hn C L hc ht enable pick z P hp (by rwa [eq])
  have adj : (edgeGraph (C.tree P)).Adj s.a s.a' := edgeGraph_adj.mpr ⟨s.hab,s.hne⟩
  let M := wall hn C (E) hc ht hT (root) (rule) z w P hw adj
  have pass := selected_pass (T:=T) hn C L hc ht enable pick (K) D hr s on.choose_spec
  have hi := selected_bound (T:=T) hn C L hc ht enable pick (K) D hr e1 e3 s on.choose_spec
  have lo : 2 ≤ cutSum (splitPoint x (root)) (Family.lift D) := by
    rw [cutSum_splitPoint_lift (root) D hr]
    exact Admissible.cut_ge hx (eq ▸ P.upper.nonempty) hr
  have cap : M.budget3 (arrival hc d.u P.P) ≤ allowed D := by
    unfold M
    rw [price_exact hn C (E) hc ht hT (root) (rule) z w P hw adj hp,eq]
    exact fixed_fee (T:=T) hn C L hc ht enable pick (K) D hr on
  refine ⟨{M},fun m walls sub => ⟨fun _ => ?_,fun no => (no on).elim⟩⟩
  obtain ⟨i,hi'⟩ := sub M (mem_singleton_self _)
  refine ⟨PoolWallWith.toWide hn2 hT (spec) (cheap) walls i (Family.last_not _) ?_ ?_
    (arrival hc d.u P.P) (base_nn hc (root) P hp) ?_ ?_ ?_,?_,?_⟩
  · rw [hi']
    change cutSum (splitPoint x (root)) (Family.lift w.val.val) ≤ 4
    rwa [hw,eq]
  · rw [hi']
    change 2 ≤ cutSum (splitPoint x (root)) (Family.lift w.val.val)
    rwa [hw,eq]
  · rw [hi']
    exact floor hn C (E) hc ht hT (root) (rule) z w P hw adj
  · rw [hi']
    exact nowit3 hn C (E) hc ht hT (root) (rule) z w P hw adj hp pass hn2
  · rw [hi']
    exact big3 hn C (E) hc ht hT (root) (rule) z w P hw adj hp pass
  · change (walls i).w.val.val = D
    rw [hi']
    exact hw.trans eq
  change (walls i).budget3 (arrival hc d.u P.P) ≤ _
  rwa [hi']

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.fixed_entry
