import Reservations.PaperZeroLocal
import Reservations.PrimaryLocalPath
import Reservations.TransferMassThree
import Reservations.TransferPartnerSource

/-!
# Boundary payments at type one

A represented neighbor is itself a path vertex. Every fixed charge
therefore comes from a type-zero neighbor and is bounded by twice
the half-capacity price times the adjusted share. In particular the
fixed charge vanishes identically on a represented path.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z) (R : T.routeData.Route)
    {j k : J} {r : J × Bool}

theorem represented_one (one : number (Z j).code = 100) : D.Represented (D.mark j) := by
  by_contra h
  have z := no_code (Z:=Z) h
  omega

theorem peer_one (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (Z : D.Family) (a : D.Represented (D.mark j)) (b : D.Represented (D.mark k))
    (e : siteEdge D j k r) : number (Z k).code = 100 := by
  cases Z k with
  | empty no => exact (no b).elim
  | single p => exact code_single p (ex k p j _ _ (cancel_right e.2).symm e.1.ge)
  | double P =>
    obtain ⟨u,t,d,v,lt,h⟩ := a
    have hu : D.ht u = level D j := D.unique_top (D.repr_top _ _ lt h) (D.height_top reg (hh.nz _))
    have hP : D.ht P.i = level D k :=
      D.unique_top (D.repr_top _ _ P.lt P.left) (D.height_top reg (hh.nz _))
    have same := D.inj ((hu.trans e.1.symm).trans hP.symm)
    obtain ⟨y,c,_,hy⟩ := P.rep_any d
    have rel := e.2
    rw [h,same,hy,add_assoc] at rel
    exact (slot_add_slot_ne hh _ _ _ _ _ _ (add_left_cancel rel).symm).elim

theorem peer_top (reg : D.Regular) (hh : D.Distinct)
    (a : D.Represented (D.mark j)) (e : siteEdge D j k r) :
    ∃ u, D.Top (D.ht u) (D.mark k) := by
  obtain ⟨u,t,d,v,lt,h⟩ := a
  have hu : D.ht u = level D j := D.unique_top (D.repr_top _ _ lt h) (D.height_top reg (hh.nz _))
  refine ⟨u,?_⟩
  rw [hu,← e.1]
  exact D.height_top reg (hh.nz _)

def Limit (Z : D.Family) (j : J) (M : ℝ) := ∀ k r, boundary D j k r →
  16384 * mass Z j k r.1 r.2 ≤ 2*M

theorem ordinary (reg : D.Regular) (hh : D.Distinct) (one : number (Z j).code = 100) :
    Limit Z j 768 := by
  intro k r h
  obtain ⟨u,top⟩ := peer_top reg hh (represented_one one) h.2.2
  rw [mass_symm Z j k]
  linarith only [mass_three reg hh Z (k:=j) (i:=r.1) r.2 top h.2.1.1]

theorem fixed_edge (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (c : PathHall.Room J) (one : number (Z j).code = 100) (C : Bool)
    {M : ℝ} (cap : Limit Z j M) (k : J) (r : J × Bool) :
    16384 * (∑ B : Bool,mass Z j k r.1 r.2 / 2 *
      ((T.fixed R).schedule c).flat j k r.1 r.2 C B) ≤
    2 * M * T.factor j C * (T.edge j k r * R.part j k r) := by
  by_cases e : siteEdge D j k r
  case neg => simp [no_site_mass Z _ _ _ e,edge,e]
  have a := represented_one one
  have z : ¬ zeroOwner D j := fun h => h.1 a
  by_cases b : D.Represented (D.mark k)
  · have code := peer_one reg hh ex Z a b e
    have h : FixedShares.shared Z j k := ⟨one,code⟩
    have y : ¬zeroOwner D k := fun u => u.1 b
    have nf := StateTable.clear_forced (Z:=Z) code
    simp [Schedule.flat,FixedShares.schedule,FixedShares.portion,h,nf,edge,z,y]
  obtain ⟨u,top⟩ := peer_top reg hh a e
  have no : ¬unmarked D k := fun p => p u (D.unique_top top (D.height_top reg (hh.nz _)))
  have h : boundary D j k r := ⟨z,⟨b,no⟩,e⟩
  have ns : ¬FixedShares.shared Z j k := fun p => b (represented_one p.2)
  have nf : ¬StateTable.forced D k := fun f => b (forced_repr f)
  simp only [Fintype.sum_bool,Schedule.flat,FixedShares.schedule,FixedShares.portion,
    ns,nf,fixed,initial,h,↓reduceIte,Prod.mk.eta,T.unit h]
  have u := mul_le_mul_of_nonneg_right (cap _ _ h)
    (mul_nonneg (T.factor_bounds j C).1 (R.bounds j k r).1)
  linarith only [u]

theorem overhead_bound (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (c : PathHall.Room J) (one : number (Z j).code = 100) (C : Bool)
    {M : ℝ} (mn : 0 ≤ M) (cap : Limit Z j M) :
    16384 * ((T.fixed R).schedule c).overhead j C ≤ 2*M*T.factor j C*T.room j := by
  have nn := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) mn) (T.factor_bounds j C).1
  have scaled : 2*M*T.factor j C * (∑ k, ∑ r, T.edge j k r * R.part j k r) ≤
      2*M*T.factor j C*T.room j := mul_le_mul_of_nonneg_left (R.budget j) nn
  refine le_trans ?_ scaled
  rw [Schedule.overhead,Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun r _ => T.fixed_edge R reg hh ex c one C cap k r

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.overhead_bound
