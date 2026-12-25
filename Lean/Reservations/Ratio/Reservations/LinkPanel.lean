import Reservations.PanelChild

/-!
# Physical agreement of the child key and the selected parent transition
-/
noncomputable section
namespace Reservations.Selection.System.Doubled
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 950000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}
   (p : D.Doubled j)

theorem matches_single (q : D.SinglePair p.i) (hh : D.Distinct)
    (x : Mask A) (s : J → Bool) :
    ∃ f, p.MatchesParent (Profile.single q) x s false f := by
  have lt : D.ht p.k < D.ht p.l := by simpa [q.single] using p.order
  obtain ⟨hk,hb,hl,hc⟩ := D.one_unique hh q.single q.earlier lt
    (q.pair.trans (add_comm _ _)) (p.parent.trans (add_comm _ _))
  let z := Profile.single q
  have key : (z.item x s).key = 10*D.symbol x s p.k p.b + D.symbol x s p.l p.c := by
    rw [← hk,← hb,← hl,← hc]
    exact (z.transition x s).1
  have size : number z.code = 100 ∨ number z.code = 200 := by
    simp only [z,Profile.code]
    split <;> decide
  have pair : readPair (number z.code) (z.item x s) false =
      10*D.symbol x s p.k p.b + D.symbol x s p.l p.c := by
    have a : D.symbol x s p.k p.b ≤ 6 := (digit_range _ _ _).2
    have b : D.symbol x s p.l p.c ≤ 6 := (digit_range _ _ _).2
    rcases size with he|he <;> simp [readPair,he,key] <;> omega
  have ok := z.item_ok x s (by omega)
  simp only [checkTransition,Bool.and_eq_true] at ok
  by_cases ch : D.pairedChild p.i
  · have he : number z.code = 200 := by simp [z,Profile.code,ch,number]
    have yes := ok.2
    rw [he] at yes
    simp at yes
    by_cases eq : z.zero = p.d
    · exact ⟨false,by simpa using eq,pair,ok.1.2⟩
    · refine ⟨true,?_,pair,?_⟩
      · change (z.zero ^^ true) = p.d
        cases h0 : z.zero <;> cases h1 : p.d <;> simp_all
      · change checkChild (number z.code) _ _ _ _ _ = true
        rw [he]
        exact yes
  · have child : D.HasChild p.i p.d (D.value q.i q.b) := by rw [hl,hc]; exact ⟨j,p.left⟩
    exact ⟨false,by simpa [Profile.zero] using (q.orient hh ch child).symm,pair,ok.1.2⟩

theorem matches_double (q : D.Doubled p.i) (hh : D.Distinct)
    (rest : D.ChildRestriction) (x : Mask A) (s : J → Bool) :
    ∃ e f, p.MatchesParent (Profile.double q) x s e f ∧
      Signed.Table.symbol (unusedLabel ((Profile.double q).item x s) e) =
      (p.symbol q x s).val := by
  let z := Profile.double q
  have hi : number z.code / 100 = 3 := q.bounds.2.2.1
  have hf : (number z.code % 10 == 1) = q.flag := q.bounds.2.2.2
  have ok := z.item_ok x s (by omega)
  simp only [checkTransition,Bool.and_eq_true] at ok
  have h2 := ok.2
  rw [ite_eq_right (show ¬(number z.code == 100) = true by simp; omega),
    ite_eq_right (show ¬(number z.code == 200) = true by simp; omega),hf] at h2
  have key : (z.item x s).key = 1000*D.symbol x s q.i q.d + 100*D.symbol x s q.k q.b +
      10*D.symbol x s q.i (!q.d) + D.symbol x s q.l q.c := (z.transition x s).1
  have a : D.symbol x s q.i q.d ≤ 6 := (digit_range _ _ _).2
  have b : D.symbol x s q.k q.b ≤ 6 := (digit_range _ _ _).2
  have c : D.symbol x s q.i (!q.d) ≤ 6 := (digit_range _ _ _).2
  have d : D.symbol x s q.l q.c ≤ 6 := (digit_range _ _ _).2
  obtain ⟨e,hs⟩ := p.align q hh
  rcases hs with ⟨h,l,u⟩|⟨h,l,u⟩
  · have ch : D.HasChild p.i p.d (D.value q.i q.d) := ⟨j,by rw [← e,← h]; exact p.left⟩
    refine ⟨false,false,⟨by simpa [Profile.zero] using (q.orient_left rest ch).symm,?_,ok.1.2⟩,?_⟩
    · change readPair (number z.code) (z.item x s) false = _
      simp [readPair,hi,key,e,h,l,u]
      omega
    · have lab : unusedLabel (z.item x s) false = D.symbol x s q.l q.c := by
        simp [unusedLabel,key]; omega
      rw [lab]
      simp [Doubled.symbol,unused,h,System.symbol,label_history]
  · have ch : D.HasChild p.i p.d (D.value q.i (!q.d)) := ⟨j,by rw [← e,← h]; exact p.left⟩
    refine ⟨true,q.flag,⟨(q.orient_right rest ch).symm,?_,h2⟩,?_⟩
    · change readPair (number z.code) (z.item x s) true = _
      simp [readPair,key,e,h,l,u]
      omega
    · have lab : unusedLabel (z.item x s) true = D.symbol x s q.k q.b := by
        simp [unusedLabel,key]; omega
      rw [lab]
      simp [Doubled.symbol,unused,h,System.symbol,label_history]

end Reservations.Selection.System.Doubled
#print axioms Reservations.Selection.System.Doubled.matches_double
#print axioms Reservations.Selection.System.Doubled.matches_single
