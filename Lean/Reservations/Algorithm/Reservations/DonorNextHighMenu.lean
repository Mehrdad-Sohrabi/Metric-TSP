import Reservations.DonorNextHighKey

/-! # §13. Realizing all high single records, including the unowned branch -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HigherOne
open OneHigh
variable {n : ℕ} (hp : Z j = .single p) (rep : D.Represented (row p))
    (hi : high p) (once : ¬twice D (row p))

include hi in
theorem regular (reg : D.Regular) (hh : D.Distinct) : ¬paired p := by
  intro pair
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  exact (Paired.separated hh pair reg).elim eq.not_gt eq.not_lt

include hp rep hi
theorem unchanged (raw : J → ℕ) : Paired.current Z raw p = raw j := by
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  rw [Paired.current,firstCount,ite_eq_left rep,Isolated.revise_off _ hp (fun h => eq.not_lt h.1)]
  have no : ¬PartnerCharge.lowPair p := fun h => eq.not_gt h.1
  simp [PartnerCharge.changeAt,hp,no]

include once reg hh in
theorem price_limit (pick : Pick Z p (raw j)) :
    Limit p (raw j) := by
  unfold Limit
  rw [pick.tight (.inl once)]
  have eq : D.height (D.mark p.k) = D.ht p.i := hi
  by_cases own : owned p
  · have bound := (single_high reg hh once hp rep hi own).1
    rw [decide_eq_true own,ite_eq_left rfl,Nat.ceil_le]
    by_cases yes : D.Represented (D.mark p.k) <;>
      simpa [TwoFlows.threshold,eq,yes,EmptyRow.col] using bound
  rw [decide_eq_false own,ite_eq_right Bool.false_ne_true,Nat.ceil_le]
  obtain ⟨u,t,a,b,lt,e⟩ := rep
  let B : RowPair D (row p) := ⟨u,t,a,b,lt,e⟩
  exact_mod_cast unowned_bound B reg hh (OneHigh.lower B reg hh hi) once hp own

omit hp
include once

theorem valid_port {v : Port} {b : Band} {l : Bool} {t : J}
    (a : ValidCode p n b.code)
    (tag : conforms v b.code.off (role p i t)
      (if t = i then true else if p.i = i then decide (D.Represented (D.mark p.i)) else false) l)
    (bit : t ≠ i → l = decide (D.ht i < D.ht t)) : Matches p i t v := by
  obtain ⟨label,f,cat,r,os,lb,_⟩ := tag
  have c := (cat_five rep).mpr hi
  exact ⟨label,f,fun _ => hi,cat.trans c.symm,by rw [r,ite_eq_right once],os.trans a.off,
    fun h => lb.trans (bit h),fun h => by omega,fun h => by omega⟩

include reg hh
theorem accepts (B : RowPair D (row p)) (lim : Limit p n) : Accepts p B (band p n).sheet := by
  let s := band p n
  have a : ValidCode p n s.code := code hi rep once lim
  obtain ⟨u,l,f⟩ := s.tags
  have lt := OneHigh.lower B reg hh hi
  have ut : B.t ≠ B.u := fun h => B.lt.ne (congrArg D.ht h)
  have up : p.i ≠ B.u := fun h => lt.ne (congrArg D.ht h.symm)
  have low : p.i ≠ B.t := fun h => (B.lt.trans lt).ne (congrArg D.ht h.symm)
  have actual : s.code.has = true ↔ owned p := by rw [a.has,decide_eq_true_eq]
  refine ⟨fun _ => ⟨s.upper,?_⟩,fun _ => ⟨s.lower,?_⟩,?_,?_,fun h => s.turn (actual.mpr h)⟩
  · apply valid_port rep hi once a (l:=false)
    · simpa [role,ut,up,low] using u
    exact fun _ => (decide_eq_false B.lt.not_gt).symm
  · apply valid_port rep hi once a (l:=true)
    · simpa [role,ut.symm,up,low] using l
    exact fun _ => (decide_eq_true B.lt).symm
  · intro own y _
    refine ⟨s.complete (actual.mpr own),?_⟩
    apply valid_port rep hi once a (l:=false)
    · simpa [role] using f
    exact fun h => (h rfl).elim
  intro h
  exact .inr (.inl ⟨rep,actual.mp (s.complement h)⟩)

def menu (p : D.SinglePair j) (n : ℕ) := ((band p n).sheet.plan p).menu

theorem realize (lim : Limit p n) : Realizes p n (menu p n) := by
  have a := code hi rep once lim
  obtain ⟨u,t,b,d,lt,e⟩ := id rep
  let B : RowPair D (row p) := ⟨u,t,b,d,lt,e⟩
  have m := (band p n).member
  rw [a.col] at m
  exact ((accepts reg hh rep hi once B lim).valid hh once m a.price).realizes hh

theorem rated (lim : Limit p n) : DoubleSheet.Rate p (menu p n) (tariff n) := by
  intro i b mark vis
  let e : Entry p := ⟨i,i,b,!b,mark.trans ((D.partner i b).symm.trans (add_comm _ _)),vis⟩
  let s := band p n
  have info : ValidCode p n s.code := code hi rep once lim
  have lookup : (menu p n).pick (D.value i b) = s.sheet.full := by
    refine ((s.sheet.plan p).pick hh e).trans ?_
    exact ite_eq_left (show e.i = e.t from rfl)
  rw [lookup,←info.col,←info.rate]
  exact s.pays

include hp in
theorem physical (pick : Pick Z p (raw j)) :
    Realizes p (Paired.current Z raw p) (menu p (raw j)) ∧
      DoubleSheet.Rate p (menu p (raw j)) (tariff (raw j)) := by
  have h := price_limit reg hh hp rep hi once pick
  rw [unchanged hp rep hi]
  exact ⟨realize reg hh rep hi once h,rated reg hh rep hi once h⟩

end HigherOne

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HigherOne.physical
