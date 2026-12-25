import Reservations.DonorAdvanceSheet
import Reservations.DonorAdvanceRebate

/-! # §13. Choose one witness per dependent double owner

Replacing a record lowers its reserved primary count. Both state
budgets are unchanged, since the new cap still pays the whole primary
union and the exceptional 1760 source cannot occur on these witnesses.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {f : Witness.Form}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

structure Change (Z : D.Family) (j : J) where
  p : D.SinglePair j
  hp : Z j = .single p
  good : Boost p
  B : ResidualPair D (row p)
  f : Witness.Form
  rel : LowerPanel.Related B f

def active (Z : D.Family) (j : J) := Nonempty (Change Z j)
def witness (h : active Z j) : Change Z j := Classical.choice h

def select (Z : D.Family) (M : J → Menu (A:=A)) (j : J) : Menu (A:=A) :=
  if h : active Z j then menu (witness h).B (witness h).f else M j

def count (Z : D.Family) (raw : J → ℕ) (j : J) :=
  if h : active Z j then (witness h).f.cap else RSingle.raised Z raw j

def chosen (h : active Z j) (k : J) :=
  singletonRow D j k = D.value (witness h).B.k (witness h).B.d

def pay (Z : D.Family) (raw : J → ℕ) (j k : J) :=
  if h : active Z j then
    if chosen h k then surplus Z (Isolated.revise Z (count Z raw)) j else 0
  else HighRebate.cost Z raw j k

theorem pay_nonneg (raw : J → ℕ) (h : active Z j) (k : J) : 0 ≤ pay Z raw j k := by
  rw [pay,dite_eq_left h]
  split
  · exact surplus_nn ..
  exact le_rfl

theorem unchanged (hp : Z j = .single p) (h : ¬Boost p) : ¬active Z j := by
  rintro ⟨⟨p',hp',g,_⟩⟩
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  exact h g

theorem count_off (off : ¬ active Z j) :
    Isolated.revise Z (count Z raw) j = Isolated.revise Z (RSingle.raised Z raw) j := by
  simp only [Isolated.revise,count,dite_eq_right off]

theorem count_on (h : active Z j) :
    Isolated.revise Z (count Z raw) j = (witness h).f.cap := by
  rw [Isolated.revise_off _ (witness h).hp (fun u => (witness h).good.1.asymm u.1)]
  exact dite_eq_left h

theorem changed (hp : Z j = .single p) (h : active Z j) :
    ∃ (B : ResidualPair D (row p)) (f : Witness.Form), Boost p ∧
      LowerPanel.Related B f ∧ select Z M j = menu B f ∧
      Isolated.revise Z (count Z raw) j = f.cap := by
  rw [select,dite_eq_left h,count_on h]
  obtain ⟨p',hp',good,B,f,rel⟩ := witness h
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  exact ⟨B,f,good,rel,rfl,rfl⟩

include hh in
theorem same_hk (B C : ResidualPair D (row p)) : B.form .HK = C.form .HK := by
  have sides (U : RowPair D (row p)) : U.t = B.t ∨ U.t = B.z := by
    rcases B.cases_pair hh U with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  have l : C.t = B.t ∨ C.t = B.z := sides C.first
  have r : C.z = B.t ∨ C.z = B.z := sides C.second
  change D.mark B.t + D.mark B.z = D.mark C.t + D.mark C.z
  rcases l with l|l <;> rcases r with r|r
  · exact (C.distinct hh (l.trans r.symm)).elim
  · rw [l,r]
  · rw [l,r,add_comm]
  exact (C.distinct hh (l.trans r.symm)).elim

include hh in
theorem no_hk (rel : LowerPanel.Related B f) :
    D.value p.i p.b ≠ B.form .HK := by
  intro h
  change D.value p.i p.b = D.mark B.t + D.mark B.z at h
  cases f
  · change D.mark p.i = D.value B.t B.e + D.mark B.t + D.value B.z B.f at rel
    rw [D.mark_partner] at rel
    obtain ⟨u,v⟩ := LowerPanel.both_below (B.distinct hh) rel
    have eq := (D.top p.i p.b).2
    rw [h,map_add,D.mark_lower _ _ u.le,D.mark_lower _ _ v.le,add_zero] at eq
    exact zero_ne_one eq
  change D.value p.i (!p.b) = D.mark B.t + D.value B.z B.f at rel
  have eq := D.partner p.i p.b
  rw [h,rel,add_add_add_comm,double_zero,zero_add,add_comm,D.mark_partner] at eq
  exact hh.sep _ _ _ eq.symm

include reg hh
theorem local_menus (v : LocalMenus Z (RSingle.raised Z raw) M) :
    LocalMenus Z (count Z raw) (select Z M) := by
  intro j k a p hp r
  by_cases h : active Z j
  · obtain ⟨B,f,good,rel,m,c⟩ := changed (raw:=raw) (M:=M) hp h
    rw [m,c,firstCount,ite_eq_left r]
    exact realizes reg hh good
  rw [select,dite_eq_right h,count_off h]
  exact v a p hp r

theorem room (a : Adj Z j k) (hp : Z j = .single p) (off : ¬D.pairedChild j)
    (sel : Pick Z p (raw j)) (C : Bool) :
    enlarged Z (Isolated.revise Z (count Z raw)) j C =
    enlarged Z (Isolated.revise Z raw) j C := by
  by_cases h : active Z j
  swap
  · refine Eq.trans ?_ (RSingle.ordinary_room reg hh hp off sel a.actual_path
      (RSingle.ceiling reg hh hp) C)
    simp only [enlarged,surplus,TwoFlows.reserved,local_single _ p hp,hp,count_off h]
  obtain ⟨B,f,good,rel,_,c⟩ := changed (raw:=raw) (M:=fun _ => menu (witness h).B (witness h).f) hp h
  have r := good.2.1.repr
  have none : raw j ≠ 1760 := by
    intro eq
    obtain ⟨T,y,_⟩ := (sel.low good.2.1 good.1 good.2.2).special eq
    exact no_hk hh rel (y.trans (same_hk hh T B))
  have eq : price p f.cap C = price p (raw j) C := by
    have lt : D.ht p.i < D.height (D.mark p.k) := good.1
    have ne : f.cap ≠ 1760 := by cases f <;> decide
    simp [price,sourceTarget,r,lt,good.2.2,good.2.1,none,ne]
  have act := (remaining_upper reg hh p hp off r).trans sel.count
  have act' := primary_bound reg hh good rel hp off
  have u := lift_floor good (raw j) C
  have g := (sel.low good.2.1 good.1 good.2.2).grid
  rw [liftCount,ite_eq_right none] at u
  have ub : (raw j : ℝ) ≤ price p (raw j) C :=
    le_trans (by exact_mod_cast (show raw j ≤ 1744 by omega)) u
  have ub' : (f.cap : ℝ) ≤ price p (raw j) C :=
    le_trans (by exact_mod_cast (show f.cap ≤ 1744 by cases f <;> decide)) u
  simp only [enlarged,TwoFlows.reserved,surplus,hp,a.actual_path,↓reduceIte,
    local_single _ p hp,c,Isolated.revise_off raw hp (fun w => good.1.asymm w.1),
    firstCount,r,eq,max_eq_right (sub_nonneg.mpr ub),max_eq_right (sub_nonneg.mpr act),
    max_eq_right (sub_nonneg.mpr act'),max_eq_right (sub_nonneg.mpr ub')]
  ring

theorem splits [Fintype I] {g : I → V × V} (hg : Represents g D.raw univ)
    (pre : PrimaryRecords Z raw) :
    Splits Z (Isolated.revise Z (count Z raw)) (pay Z raw) := by
  have base := HighRebate.splits reg hh hg pre
  constructor
  · intro j k a
    by_cases h : active Z j
    · exact pay_nonneg raw h k
    rw [pay,dite_eq_right h]
    exact base.nn a
  · intro j k a
    obtain ⟨p,hp⟩ := a.is_single
    by_cases h : active Z j
    · rw [pay,dite_eq_left h]
      split
      · exact le_rfl
      exact surplus_nn ..
    simpa only [pay,dite_eq_right h,surplus,local_single _ p hp,count_off h] using base.one a
  intro j k l a v ne
  obtain ⟨p,hp⟩ := a.is_single
  by_cases h : active Z j
  · simp only [pay,dite_eq_left h]
    by_cases v : chosen h k
    · have off : ¬ chosen h l := fun u => nonsingleton hh ne (v.trans u.symm)
      rw [ite_eq_left v,ite_eq_right off,add_zero]
    rw [ite_eq_right v,zero_add]
    split
    · exact le_rfl
    exact surplus_nn ..
  simpa only [pay,dite_eq_right h,surplus,local_single _ p hp,count_off h] using base.two a v ne

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.splits
