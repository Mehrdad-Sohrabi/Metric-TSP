import Reservations.IsoTodayRevise
import Reservations.DonorPivot
import Reservations.DonorRestore
/-!
# §13, category 1 at P with represented opposite Q

The singleton is the partner of the lower slot at P. Consequently
the opposite residual is the mark of that lower slot. A represented
opposite therefore puts P in the absent upper-donor column. Its
actual Q incidence determines both exceptional increases of α.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.CategoryOne
open Finset Parity LocalBits Classical FixedShares DonorTickets
set_option maxHeartbeats 3400000
set_option maxRecDepth 19000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k : J} {Z : D.Family} {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct) (adj : Adj Z j k)
    (link : D.mark j = D.mark k + D.value p.i (!p.b))
    (one : category p = 1) (rep : D.Represented (row q))

def sheet : Score.Record :=
  ⟨⟨1576,2618⟩,[⟨0,Absent.g9⟩,⟨0,Absent.g5⟩,⟨1,Absent.g19⟩,⟨1,Absent.g20⟩]⟩

theorem listed : sheet ∈ Score.actual.rows false :=
  List.mem_of_getElem? (i:=144) rfl

theorem cat_one (one : category p = 1) :
    D.Represented (row p) ∧ D.height (D.mark p.k) < D.ht p.i ∧
      ¬(D.Represented (D.mark p.k) ∧ D.Represented (D.mark p.i)) := by
  unfold category at one
  split_ifs at one <;> first | contradiction | exact ⟨by assumption,by assumption,by assumption⟩

include reg hh adj link
theorem reverse_row (q : D.SinglePair k) : row q = D.mark p.i := by
  rw [EmptyRow.lower_sum reg hh adj.symm q p (cancel_right link).symm,D.partner]

theorem turn (q : D.SinglePair k) : D.mark p.k + D.mark p.i = D.value q.i q.b := by
  have h := EmptyRow.lower_sum reg hh adj p q link
  rw [row] at h
  rw [←D.partner p.i p.b,←add_assoc,h,add_assoc,double_zero,add_zero]

theorem other_mark (q : D.SinglePair k) :
    D.mark k = D.value p.k (!p.c) + (D.mark p.k + D.mark p.i) := by
  obtain ⟨same,op⟩ := upper_opposite reg hh adj p q
  rw [turn reg hh adj link q,same,op,Bool.not_not,add_comm,←q.pair]

include rep
theorem opposite_iff (n : ℕ) : oppositeQ p n ↔ category q = n := by
  obtain ⟨same,op⟩ := upper_opposite reg hh adj p q
  have mark := other_mark reg hh adj link q
  have sq : q.k = p.k := same.symm
  have cq : q.c = !p.c := by rw [op,Bool.not_not]
  refine ⟨?_,fun c => ⟨k,q,mark,sq,cq,rep,c⟩⟩
  rintro ⟨l,r,e,sk,sc,rp,cat⟩
  have id := hh.inj (e.trans mark.symm)
  subst l
  have u := q.pair.symm.trans r.pair
  rw [sk,sc,sq,cq] at u
  obtain ⟨i,_⟩ := value_inj hh (add_right_cancel u)
  rw [←cat]
  simp only [category,rep,rp,sq,sk,i,↓reduceIte]

include one

theorem layout : D.Represented (D.mark p.i) ∧ ¬D.Represented (D.mark p.k) := by
  have h : D.Represented (D.mark p.i) := (reverse_row reg hh adj link q) ▸ rep
  exact ⟨h,fun z => (cat_one one).2.2 ⟨z,h⟩⟩

theorem opposite_cases : category q = 0 ∨ category q = 1 ∨ category q = 5 := by
  have no := (layout reg hh adj link one rep).2
  have same := (upper_opposite reg hh adj p q).1
  simp only [category,rep,←same,no,false_and,↓reduceIte]
  split_ifs <;> decide

theorem category_five (five : category q = 5) :
    D.height (D.mark p.k) = D.ht q.i ∧ D.height (D.mark p.i) < D.ht q.i := by
  have no := (layout reg hh adj link one rep).2
  have same := (upper_opposite reg hh adj p q).1
  have eq : D.height (D.mark q.k) = D.ht q.i := by
    simp only [category,rep,←same,no,false_and,↓reduceIte] at five
    rw [← same]
    split_ifs at five <;> omega
  refine ⟨by rwa [same],?_⟩
  have top : D.Top (D.ht q.i) (D.mark q.k) := eq ▸ D.height_top reg (hh.nz q.k)
  apply D.lower_top (D.height_top reg (hh.nz p.i))
  rw [← reverse_row reg hh adj link q]
  exact D.translate _ top q.b

theorem category_one (cat : category q = 1) :
    D.height (D.mark p.k) < D.ht q.i ∧ D.height (D.mark p.i) = D.ht q.i ∧
      ∃ z f, D.ht z < D.ht q.i ∧ D.mark p.i = D.value q.i (!q.b) + D.value z f ∧
        D.mark p.k = D.mark q.i + D.value z f := by
  have same := (upper_opposite reg hh adj p q).1
  have hi := (cat_one cat).2.1
  obtain ⟨z,f,e⟩ := high_paired q reg hh hi rep
  have lo := Third.below reg hh q hi e
  have pair := (reverse_row reg hh adj link q).symm.trans (Third.eq_pair q e)
  refine ⟨by rwa [same],D.unique_top (D.height_top reg (hh.nz _)) (D.repr_top _ _ lo pair),
    z,f,lo,pair,?_⟩
  rw [same,←e,add_comm (D.mark q.k),←add_assoc,double_zero,zero_add]

def bonus (n : ℕ) := if n = 5 then 64 else if n = 1 then 48 else 0

theorem source (n : ℕ) : (sourceTarget p n).α = 128 + (bonus (category q) : ℝ) ∧
    (sourceTarget p n).β = 96 := by
  obtain ⟨rp,hi,_⟩ := cat_one one
  have off := (layout reg hh adj link one rep).2
  simp only [sourceTarget,rp,hi,hi.not_gt,off,not_true_eq_false,not_false_eq_true,
    false_and,and_true,opposite_iff reg hh adj link rep,↓reduceIte]
  rcases opposite_cases reg hh adj link one rep with a|a|a <;>
    norm_num [a,bonus,targets]

end Reservations.Selection.System.Transfer.CategoryOne
#print axioms Reservations.Selection.System.Transfer.CategoryOne.source
#print axioms Reservations.Selection.System.Transfer.CategoryOne.category_one
#print axioms Reservations.Selection.System.Transfer.CategoryOne.category_five
