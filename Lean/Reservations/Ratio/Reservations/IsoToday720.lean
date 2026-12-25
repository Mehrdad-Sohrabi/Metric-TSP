import Reservations.IsoTodaySigns
import Reservations.IsoTodayEdge

/-!
# §13, the 720 comparison before dropping funded triples

Use only the active upper triples at p = 1 with the lower donor inactive.
They are part of the preliminary manuscript charge in the high case with
represented upper donor. Keeping them in this event is important when
comparing with the actual live edge after other slot funding.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical Signed.Table
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
  (hh : D.Distinct) (B C : LowerPair q) (bd : Boundary q y i b)
  [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
  (top : D.Top (D.ht q.i) (D.mark q.k)) (w : W q = D.value i (!b))
  (u : C.u = B.u) (bit : C.a = !B.a)

/-- These are precisely the extra full units needed in this argument. -/
def extra (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :=
  x (D.mark q.k) = 0 ∧ x (D.value q.k q.c) = 1 ∧ x (D.mark q.i) = 1 ∧
  D.TripleEvent x s j

def remainder (q : D.SinglePair j) (i : J) (b : Bool) :=
  2 * D.mean (fun x s => ind (eligible q i b x s ∧ ¬extra q x s))

theorem parity_even (a b c : Bool) (h : a = (b != c)) :
    Even (pop a + pop b + pop c) := by
  subst a
  cases b <;> cases c <;> norm_num [pop]

theorem partner_mask {x : Mask A} (w : W q = D.value i (!b))
    (hs : x (D.value i b) = 0) (hm : x (D.mark i) = 0) :
    x (D.mark q.k) = x (D.value q.i q.b) + x (D.mark q.i) := by
  have both : x (W q) = 0 := by rw [w, ← D.mark_partner,map_add,hs,hm,add_zero]
  rw [W_eq,← D.mark_partner,map_add,map_add] at both
  exact add_right_cancel (both.trans (double_zero _).symm)

include w in
theorem ticket_saves {x : Mask A} {s : J → Bool} (e : ticket B i b x s) :
    eligible q i b x s ∧ extra q x s := by
  have obs : observe (displayed B i b) x = aim := e.1
  have zp : x (D.value q.k q.c) = 1 := congrFun obs 0
  have za : x (D.value q.i q.b) = 1 := congrFun obs 1
  have zr : x (tailRow q) = 1 := congrFun obs 2
  have zs : x (D.value i b) = 0 := congrFun obs 3
  have zy : x (D.mark i) = 0 := congrFun obs 4
  have zu : x (D.mark B.u) = 0 := congrFun obs 5
  have zc : x (D.mark B.t) = 0 := congrFun obs 6
  have act : x (D.mark j) = 0 := by rw [q.pair,map_add,zp,za,double_zero]
  have mark : x (D.mark q.k) = 0 := by
    rw [tailRow,map_add,za] at zr
    exact add_right_cancel (zr.trans (zero_add _).symm)
  have low : x (D.mark q.i) = 1 := by
    have eq := partner_mask w zs zy
    rw [mark,za] at eq
    exact add_left_cancel (eq.symm.trans (double_zero _).symm)
  refine ⟨⟨act,zy,zs,e.2.1,by simp [zp],?_⟩,mark,zp,low,
    act,q.k,B.u,B.t,!q.c,B.a,B.b,index_ne (pivot_low B),index_ne (B.lt.trans (pivot_low B)),
    index_ne B.lt,?_,mark,zu,zc,parity_even _ _ _ e.2.2⟩
  · simp [protectedKey,System.symbol,digit,za,low,paidPair]
  rw [←B.eq,identity,add_comm _ (D.mark _ + _),add_assoc,double_zero,add_zero]

include hh bd top w in
theorem partner_base (reg : D.Coordinates) : 16384 * charge q i b ≤ 2 * (768:ℝ) := by
  have ne := index_ne (slot_lower q top w)
  have fr := D.single_fresh hh ne q.earlier bd.earlier q.c q.b b
  have hf : Function.Injective (ids q i) := D.classify3 ne q.earlier bd.earlier
  refine mass_table reg fr (ids q i) hf (tags q b) (dependentGrid 1 1)
    64 768 (by norm_num) exception_sum.le ?_
  intro x s ev
  have ok := live_hit ev
  rw [partner_mask w ev.2.2.1 ev.2.1] at ok
  change indicator (x (D.value q.k q.c))
    (1*x (D.value q.i q.b) + 1*x (D.mark q.i)) (observe (D.pairRows q.i i q.b b) x)
    (fun t => decide (s (ids q i t) = tags q b t)) = 1
  rwa [one_mul,one_mul]

include hh bd top hg u bit in
theorem bound720 (reg : D.Coordinates) (yes : D.Represented (D.mark q.k)) :
    16384 * remainder q i b ≤ 2 * (720:ℝ) := by
  by_cases eq : W q = D.value i (!b)
  swap
  · have rep : D.Represented (tailRow q) := ⟨_,_,_,_,B.lt,B.eq⟩
    have bound := off_partner hh bd hg reg rep top yes eq
    have cmp : remainder q i b ≤ charge q i b :=
      mul_le_mul_of_nonneg_left (D.mean_mono (fun _ _ => ind_imp And.left)) (by norm_num)
    linarith only [bound,cmp]
  have base := partner_base hh bd top eq reg
  have saved := union_prob B C reg hh bd hg top eq u bit
  have h : D.mean (fun x s => ind (eligible q i b x s ∧ ¬extra q x s) +
      ind (ticket B i b x s ∨ ticket C i b x s)) ≤
      D.mean (fun x s => ind (eligible q i b x s)) := by
    apply D.mean_mono
    intro x s
    by_cases e : ticket B i b x s ∨ ticket C i b x s
    · obtain ⟨a,t⟩ := e.elim (ticket_saves B eq) (ticket_saves C eq)
      simp [ind,a,t,e]
    rw [show ind (ticket B i b x s ∨ ticket C i b x s) = 0 from by simp [ind,e], add_zero]
    exact ind_imp And.left
  rw [D.mean_add] at h
  unfold charge at base
  unfold remainder
  linarith only [h,base,saved]

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.bound720
