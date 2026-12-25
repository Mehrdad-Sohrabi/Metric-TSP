import Reservations.WallCommon
import Reservations.WallAdmissible
import Reservations.WallPool
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Rule (ii) with the pair of directions chosen for the current
admissible test. The auxiliary column family can include many splits
at a single retained wall. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (rule : RetRule (n+1)) (z : ℝ)
local notation "root" => Fin.last n
local notation "L" => everyEdge d hx
local notation "K" => procKeep x (root) rule z
local notation "F" => Ret d hn (K) (procKeep_top x (root) rule z) (procKeep_single x (root) rule z)
local notation "headsAt" => procChainHeads hn C (L) hc ht hT (root) rule z
local notation "A" => procChainPool hn C (L) hc ht hT (root) rule z
local notation "B" => PoolWallWith hn C (L) hc ht (root) (A)
local notation "spec" => procChainSpec hn C (L) hc ht hT (root) rule z
variable {u : (Ret d hn (procKeep x (Fin.last n) rule z) (procKeep_top x (Fin.last n) rule z) (procKeep_single x (Fin.last n) rule z)).Node}
  (w : (Ret d hn (procKeep x (Fin.last n) rule z) (procKeep_top x (Fin.last n) rule z) (procKeep_single x (Fin.last n) rule z)).Child u) (P : d.Region)
  (hw : w.val.val = P.P) (hr : Fin.last n ∉ P.P)
  (pass : commonAt (T:=T) (hx:=hx) hn C hc ht P (aboveKeep (procKeep x (Fin.last n) rule z) P.P))
  (hn2 : 2 ≤ n+1)
local notation "tests" => headTests hn C hc hn2 hT (root) (spec)

def suitable (X : ↥(tests u)) : Prop :=
  X.val.outside = insert w X.val.inside ∧
    Admissible.Side (splitPoint x (root)) (Family.lift w.val.val)
      (Fin.last (n+1)) ((F).cells.expand X.val.inside)

def joins (X : ↥(tests u)) (M : B) : Prop :=
  M.q = u ∧ ∃ j l, M.opp j ⊆ (F).cells.expand X.val.inside ∧
    M.opp l ⊆ ((F).cells.expand X.val.outside)ᶜ ∧
    ((C.fullPrescription T).links (L) hc ht).s (M.dir j).1 = arrival hc d.u P.P ∧ ((C.fullPrescription T).links (L) hc ht).s (M.dir l).1 = arrival hc d.u P.P

include hw hr pass in
theorem for_test (X : ↥(tests u)) (ok : suitable (hx:=hx) hn C hc ht hT rule z w hn2 X) :
    ∃ M, joins (hx:=hx) hn C hc ht hT rule z P hn2 X M := by
  obtain ⟨out,side⟩ := ok
  have valid := (all_with hn (root) (fullLabels d C (T:=T)) (spec) hn2 hT hc u X.val).mp X.property
  have near : ∀ a ∈ X.val.inside, ∀ e, virtualAdj (headsAt) u a e → e ∈ insert w X.val.inside := by
    rw [← out]
    exact valid.1.near
  have away : (root) ∉ w.val.val := by rwa [hw]
  have test := WallCut.admissible_inner hn (spec) hT hc w X.val.inside hx away near side
  rw [hw] at test
  obtain ⟨a,b,adj,i,hi,j,hj,_,si,sj,_,_,pi,pj⟩ := pass _ test
  let M := wall hn C (L) hc ht hT (root) rule z w P hw adj
  obtain ⟨k,hk⟩ := of_mem hn C (L) hc ht hT (root) rule z w P hw adj hi
  obtain ⟨l,hl⟩ := of_mem hn C (L) hc ht hT (root) rule z w P hw adj hj
  change M.dir k = _ at hk
  change M.dir l = _ at hl
  rw [← hw] at sj
  obtain ⟨left,right⟩ := WallCut.lift_sides hn w X.val.inside si sj
  have opp (r : HeadTripod.Rows C) (t : Fin M.k) (eq : M.dir t = (Fin.castAdd _ r.1,r.2)) :
      M.opp t = Family.lift (source C r) := by
    unfold PoolWallWith.opp
    rw [eq]
    exact congrArg Family.lift (chainHeads_side_paid hn (keep:=K)
      (htop:=procKeep_top x (root) rule z) (hsingle:=procKeep_single x (root) rule z)
      C (L) hc ht hT (root) r.1 (!r.2))
  refine ⟨M,rfl,k,l,?_,?_,?_,?_⟩
  · rwa [opp i k hk]
  · rw [opp j l hl,expand_insert_wall (H:=(F).cells) (w:=w)
      (Z:=X.val.inside) (Z':=X.val.outside) (by rw [out]; ext; simp),union_comm]
    exact right
  · rw [hk]
    exact pi
  · rw [hl]
    exact pj

local notation "cheap" => procChainPool_cheap hn C (L) hc ht hT (root) rule z
local notation "D" => headDiag hn C hc hn2 hT (root) (spec)
local notation "rows" => suitable (hx:=hx) hn C hc ht hT rule z w hn2

/-- Make one RuleTwo record for this retained child. The list may be
enlarged to include other walls, provided every successful test keeps
its original entry in the list. -/
def record {m : ℕ} (walls : Fin m → B)
    (covered : ∀ X, rows X → ∃ i, joins (hx:=hx) hn C hc ht hT rule z P hn2 X (walls i)) :
    RuleTwo (D) (tests) (poolSpsWith hn2 hT (spec) (cheap) walls) x c where
  q := u
  w := w
  price := 2 * (Column.J:ℝ) * arrival hc d.u P.P
  pairs X out side := by
    obtain ⟨i,owner,j,l,left,right,pj,pl⟩ := covered X ⟨by rw [out]; ext; simp,side⟩
    refine ⟨⟨i,(j,l)⟩,owner,fun v hv => left hv,fun v hv => mem_compl.mp (right hv),
      (poolSpsWith_cost hn2 hT (spec) (cheap) walls ⟨i,(j,l)⟩).trans ?_⟩
    change (Column.J:ℝ)*(((C.fullPrescription T).links (L) hc ht).s ((walls i).dir j).1 + ((C.fullPrescription T).links (L) hc ht).s ((walls i).dir l).1) ≤ _
    rw [pj,pl]
    exact le_of_eq (by ring)

include hw hr pass in
theorem two :
    ∃ (m : ℕ) (walls : Fin m → B)
      (R : RuleTwo (D) (tests) (poolSpsWith hn2 hT (spec) (cheap) walls) x c),
      R.q = u ∧ R.w.val = w.val ∧ R.price = 2 * (Column.J:ℝ) * arrival hc d.u P.P := by
  let I := { X : ↥(tests u) // rows X }
  have one (i : I) := for_test hn C hc ht hT rule z w P hw hr pass hn2 i.val i.property
  let e := Fintype.equivFin I
  let walls : Fin (Fintype.card I) → B := fun i => (one (e.symm i)).choose
  have covered : ∀ X, rows X → ∃ i, joins (hx:=hx) hn C hc ht hT rule z P hn2 X (walls i) := by
    intro X ok
    let i : I := ⟨X,ok⟩
    refine ⟨e i,?_⟩
    unfold walls
    rw [e.symm_apply_apply]
    exact (one i).choose_spec
  exact ⟨_,walls,record hn C hc ht hT rule z w P hn2 walls covered,rfl,rfl,rfl⟩

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.for_test
#print axioms Reservations.Laminar.ChainWalls.two
