import CloudAward35
import CloudAwardStop
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The count 35 under bounded refresh

Average the product of the stopping event with two mask equations.
One equation can be removed by a single local refresh. The other is
controlled either by slot acceptance or by the homogeneous estimate.
-/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t v : J} {b c : Bool}
    {d : A}


namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem stop35 (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i)) (R : Readable C) :
    Stop35Facts C μ := ⟨fun q below stop => H.stop_bound g hb R q below stop⟩

theorem from_upper (g : D.Regular) (acc : AcceptFacts C μ)
    (_zero : ZeroFacts C μ) (st : Stop35Facts C μ)
    {j : J} (q : D.SinglePair j) (hi : D.height (D.mark q.k) < D.height (D.mark q.i))
    (hr : D.Represented (D.mark q.k)) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have hh := C.hh
  have S := C.δ.scan_shapes hh g.complete
  obtain ⟨t,c,ht,stop⟩ := (C.δ.scan C.hh).blocker hh g S hr q.c
  have lt := ht.trans_lt hi
  have hn := D.lower_top (D.height_top g (hh.nz q.i)) (D.mark_lower q.i)
  have low : D.Below (D.height (D.mark q.i)) (D.mark q.k) := fun k hk =>
    (D.height_top g (hh.nz q.k)).1 k (by omega)
  exact H.fresh_count g st q (lt.trans hn) (fun ω => Or.inl (stop ω)) lt.le low ((Short.mark _ _).mono (by decide))
    (fun x => mul_comm _ _) (H.free_cost g acc t c ht)

theorem equal_marks (g : D.Regular) (_acc : AcceptFacts C μ)
    (zero : ZeroFacts C μ) (st : Stop35Facts C μ)
    {j k : J} {b : Bool} (q : D.SinglePair j)
    (eq : D.height (D.mark q.i) = D.height (D.mark q.k))
    (hr : D.Represented (D.mark q.i))
    (slot : D.mark q.i + D.mark q.k = D.value k b) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have hh := C.hh
  have S := C.δ.scan_shapes hh g.complete
  obtain ⟨t,c,ht,stop⟩ := (C.δ.scan C.hh).blocker hh g S hr q.b
  have hn := D.height_top g (hh.nz q.i)
  have hm : D.Top (D.height (D.mark q.i)) (D.mark q.k) := by
    rw [eq]
    exact D.height_top g (hh.nz q.k)
  have lower : D.Below (D.height (D.mark q.i)) (D.value k b) := by
    intro l hl
    rw [← slot,map_add]
    rcases hl.eq_or_lt with e|e
    · subst l
      rw [hn.2,hm.2,double_zero]
    rw [hn.1 l e,hm.1 l e,add_zero]
  have same (x) : miss (D.mark q.k) x * miss (D.mark q.i) x =
      miss (D.mark q.i) x * miss (D.value k b) x := by
    by_cases h : x (D.mark q.i) = 0
    · simp [← slot,miss,ind,h]
    simp [miss,ind,h]
  exact H.fresh_count g st q (ht.trans_lt (D.lower_top hn (D.mark_lower q.i)))
    (fun ω => Or.inr (stop ω)) ht lower ((Short.value _ _ _).mono (by decide)) same (zero.zero_slot t c k b)

theorem unrep_upper (g : D.Regular) (_acc : AcceptFacts C μ)
    (zero : ZeroFacts C μ) (st : Stop35Facts C μ)
    {j k : J} {b : Bool} (q : D.SinglePair j)
    (hi : D.height (D.mark q.k) < D.height (D.mark q.i))
    (hr : D.Represented (D.mark q.i)) (hu : ¬D.Represented (D.mark q.k))
    (slot : D.mark q.i + D.mark q.k = D.value k b) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have hh := C.hh
  have S := C.δ.scan_shapes hh g.complete
  have hn := D.height_top g (hh.nz q.i)
  have low : D.Below (D.height (D.mark q.i)) (D.mark q.k) := fun l hl =>
    (D.height_top g (hh.nz q.k)).1 l (by omega)
  have ht : D.Top (D.height (D.mark q.i)) (D.value k b) := slot ▸ D.top_add_belowP hn low
  have tk := D.unique_top (D.top k b) ht
  have nk := tk.trans_lt (D.lower_top hn (D.mark_lower q.i))
  have no (i : J) (c : Bool) : D.mark q.i ≠ D.value k b + D.value i c := by
    intro h
    have e : D.mark q.k = D.value k b + D.mark q.i := by
      rw [← slot,add_comm (D.mark q.i),add_assoc,double_zero,add_zero]
    rw [h,←add_assoc,double_zero,zero_add] at e
    exact hh.sep q.k i c e
  have nd : ¬D.Double q.i := by
    intro dbl
    obtain ⟨p⟩ := D.doubled hh dbl
    have ek := D.inj ((D.unique_top (D.repr_top p.d p.b p.lt p.left) hn).trans tk.symm)
    by_cases e : p.d = b
    · apply no p.k p.b
      exact p.left.trans (by rw [ek,e])
    have e' : (!p.d) = b := by cases b <;> cases h : p.d <;> simp_all
    apply no p.l p.c
    exact p.right.trans (by rw [ek,e'])
  obtain ⟨p,-⟩ := S.singles q.i q.b nd hr
  have pr := p.pair.trans (add_comm _ _)
  have pk := D.inj ((D.unique_top (D.repr_top p.c p.b p.earlier pr) hn).trans tk.symm)
  have pb : p.c ≠ b := fun e => no p.i p.b (pr.trans (by rw [pk,e]))
  have pb' : p.c = !b := by cases b <;> cases h : p.c <;> simp_all
  have eq : D.mark q.k + D.mark p.k = D.value p.i p.b := by
    have he : D.mark q.k = D.value k b + D.mark q.i := by
      rw [← slot,add_comm (D.mark q.i),add_assoc,double_zero,add_zero]
    rw [he,pr,pk,pb',←add_assoc,D.partner,add_comm (D.mark k),add_assoc,double_zero,add_zero]
  have z : D.ZeroRow p.k (D.mark q.k) := by
    refine ⟨D.mark_below _,hh.nz _,?_,hu⟩
    intro i le e
    have ne := hh.inj e
    exact (D.ht_ne (le.trans_lt (p.below.trans q.earlier))) ne
  have cost : 1/32 ≤ μ (fun z => miss (D.mark q.k) z.x * ind (C.inSpan z (D.value p.k p.c))) := by
    apply zero.zero_mass p.c ((Short.mark _ _).mono (by decide)) z
    intro _ i _ he
    exact hh.sep i p.i p.b (he.trans eq)
  have stop : (C.δ.scan C.hh).EitherStop q p.k p.c := fun ω => Or.inr (Or.inl (S.upper q.i p ω))
  exact H.fresh_count g st q p.below stop ((congrArg D.ht pk).trans tk).le low ((Short.mark _ _).mono (by decide))
    (fun _ => mul_comm _ _) cost

theorem count35_represented (g : D.Regular) (acc : AcceptFacts C μ)
    (zero : ZeroFacts C μ) (st : Stop35Facts C μ)
    {j k : J} {b : Bool} (q : D.SinglePair j)
    (hr : D.Represented (D.mark q.i))
    (slot : D.mark q.i + D.mark q.k = D.value k b) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  rcases lt_trichotomy (D.height (D.mark q.i)) (D.height (D.mark q.k)) with h|h|h
  · exact H.count35_lower g acc st q h hr
  · exact H.equal_marks g acc zero st q h hr slot
  by_cases hu : D.Represented (D.mark q.k)
  · exact H.from_upper g acc zero st q h hu
  exact H.unrep_upper g acc zero st q h hr hu slot


theorem count35_unrepresented (g : D.Regular) (acc : AcceptFacts C μ)
    (zero : ZeroFacts C μ) (st : Stop35Facts C μ)
    {j : J} (q : D.SinglePair j) (p : D.SinglePair q.k) (same : p.k = q.i)
    (hu : ¬D.Represented (D.mark q.i))
    (hr : D.Represented (D.mark q.i + D.value p.i p.b)) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have hh := C.hh
  have S := C.δ.scan_shapes hh g.complete
  have ht : D.ht p.i < D.ht q.i := same ▸ p.earlier
  have top := D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _))
  have hm : D.ht q.i = D.height (D.mark q.k) := by
    rw [← same]
    exact D.unique_top top (D.height_top g (hh.nz q.k))
  have low : D.Below (D.height (D.mark q.k)) (D.mark q.i) := by
    rw [← hm]
    exact D.mark_lower q.i
  have z : D.ZeroRow p.i (D.mark q.i) := by
    refine ⟨D.mark_below _,hh.nz _,?_,hu⟩
    intro i le e
    exact (D.ht_ne (le.trans_lt ht)) (hh.inj e)
  have cost : 1/32 ≤ μ (fun z => miss (D.mark q.i) z.x * ind (C.inSpan z (D.value p.i p.b))) := by
    rcases le_or_gt (D.ht p.i) (D.height (D.mark q.i)) with h|h
    · exact H.free_cost g acc p.i p.b h
    apply zero.zero_mass p.b ((Short.mark _ _).mono (by decide)) z
    intro _ mm _ he
    have tv : D.Top (D.ht p.i) (D.mark q.i + D.value p.i p.b) := by
      rw [add_comm]
      exact D.top_add_belowP (D.top p.i p.b) (fun l hl => (D.height_top g (hh.nz q.i)).1 l
        (by omega))
    obtain ⟨c,k,d,e⟩ := (D.represented_iff tv).mp hr
    by_cases b : c = p.b
    · rw [b,add_assoc,double_zero,add_zero] at e
      exact hh.sep q.i k d e
    have b' : c = !p.b := by cases c <;> cases h : p.b <;> simp_all
    rw [b',add_assoc,D.partner] at e
    exact hh.sep mm k d (he.trans e)
  have stop : (C.δ.scan C.hh).EitherStop q p.i p.b := fun ω => Or.inl (Or.inl (S.lower q.k p ω))
  exact H.fresh_count g st q ht stop (ht.le.trans_eq hm) low ((Short.mark _ _).mono (by decide)) (fun _ => rfl) cost

theorem count35_all (g : D.Regular) (acc : AcceptFacts C μ)
    (zero : ZeroFacts C μ) (st : Stop35Facts C μ)
    {j : J} (q : D.SinglePair j) (h : SelectiveScan.Case35 q) :
    C.collapse μ j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  rcases h with ⟨hr,k,b,eq⟩|⟨hu,p,same,hr⟩
  · exact H.count35_represented g acc zero st q hr eq
  exact H.count35_unrepresented g acc zero st q p same hu hr


end FairLaw
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.count35_all
