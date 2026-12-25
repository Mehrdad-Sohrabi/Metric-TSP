import Reservations.PaperDeletionRule

/-!
# The supplementary opposite test of §13

Complementary representations produce a slot below both marked tops.
The higher summand of a representation is fixed by the mark. The
slot sum rules out a double representation, so at most one extra
test occurs at a given lower index and designation.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

structure SupplementRow (j : J) where
  q : D.SinglePair j
  m : J
  a : J
  u : Bool
  v : Bool
  am : D.ht a < D.ht m
  earlierSlot : D.ht m < D.ht q.i
  higher : D.mark q.k = D.value m u + D.value a v
  lower : D.mark q.i = D.value m (!u) + D.value a (!v)
  slot : ∃ t e, D.mark q.k + D.mark q.i = D.value t e

namespace SupplementRow
variable {D} {j : J} (S : D.SupplementRow j)

def test := D.mark S.q.k + D.mark S.q.i

def target := D.value S.q.i (!S.q.b) + S.test

theorem test_eq : S.test = D.mark S.m + D.mark S.a := by
  rw [test,S.higher,S.lower,add_add_add_comm,D.partner,D.partner]

theorem earlier : D.Below (D.ht S.m) S.test := by
  rw [S.test_eq]
  exact D.below_add (D.mark_lower _) (fun k h => D.mark_lower S.a k (S.am.le.trans h))

theorem low : D.Below (D.ht S.q.i) S.test :=
  fun t h => S.earlier t (S.earlierSlot.le.trans h)

theorem old : D.Below (D.ht S.q.i) (D.mark S.q.k) :=
  fun t h => (D.repr_top S.u S.v S.am S.higher).1 _ (S.earlierSlot.trans_le h)

theorem target_eq : S.target = D.value S.q.i S.q.b + D.mark S.q.k := by
  rw [target,test,←D.partner S.q.i S.q.b]
  calc D.value S.q.i (!S.q.b) + (D.mark S.q.k +
          (D.value S.q.i S.q.b + D.value S.q.i (!S.q.b))) =
        D.value S.q.i S.q.b + D.mark S.q.k +
          (D.value S.q.i (!S.q.b) + D.value S.q.i (!S.q.b)) := by abel
    _ = _ := by rw [double_zero,add_zero]

theorem top : D.Top (D.ht S.q.i) S.target :=
  D.top_add_belowP (D.top _ _) S.low

theorem appears (H : Set A) (mem : S.target ∈ H) :
    S.test ∈ D.opposite H S.q.i S.q.b := by
  obtain ⟨t,e,eq⟩ := S.slot
  have ht : D.Top (D.ht t) S.test := by rw [test,eq]; exact D.top _ _
  exact ⟨⟨t,e,D.lower_top ht S.low,eq⟩,mem⟩

theorem fixed (hh : D.Distinct) (g : D.Regular) : ¬D.Double S.q.i := by
  have same := (D.unique_top (D.height_top g (hh.nz S.q.i))
    (D.repr_top (!S.u) (!S.v) S.am S.lower)).trans
      (D.unique_top (D.repr_top S.u S.v S.am S.higher) (D.height_top g (hh.nz S.q.k)))
  exact D.equal_single hh g (by rw [add_comm]; exact S.slot) same ⟨_,_,_,_,S.am,S.higher⟩

theorem unique (hh : D.Distinct) (g : D.Regular) {j' : J} (S' : D.SupplementRow j')
    (eq : S'.q.i = S.q.i) : S'.test = S.test := by
  have rep := S'.lower
  rw [eq] at rep
  obtain ⟨m,_,a,_⟩ := D.one_unique hh (S.fixed hh g) S'.am S.am rep S.lower
  rw [S'.test_eq,S.test_eq,m,a]

theorem hit (hh : D.Distinct) {i t : J} {r e : Bool} (ti : D.ht t < D.ht i)
    (eq : D.value i (!r) + D.value t e = S.target) :
    i = S.q.i ∧ r = S.q.b ∧ D.value t e = S.test := by
  have top' : D.Top (D.ht i) S.target := D.repr_top (!r) e ti eq.symm
  have hi := D.inj (D.unique_top top' S.top)
  subst i
  refine ⟨rfl,?_⟩
  by_cases same : r = S.q.b
  · rw [same,target] at eq
    exact ⟨same,add_left_cancel eq⟩
  rw [bool_neP same,Bool.not_not,S.target_eq] at eq
  exact (hh.sep S.q.k t e (add_left_cancel eq).symm).elim

theorem not_high (hh : D.Distinct) (g : D.Regular) {i t : J} {r e : Bool}
    (ti : D.ht t < D.ht i) (ht : D.height (D.mark i) ≤ D.ht t) :
    D.value i (!r) + D.value t e ≠ S.target := by
  intro eq
  obtain ⟨hi,_,he⟩ := S.hit hh ti eq
  subst i
  have topm := D.unique_top (D.height_top g (hh.nz S.q.i))
    (D.repr_top (!S.u) (!S.v) S.am S.lower)
  rw [topm] at ht
  have ht' : D.Top (D.ht t) S.test := he ▸ D.top t e
  exact (D.lower_top ht' S.earlier).not_ge ht

end SupplementRow

def ActiveRows (d : J → Bool) : Set A := {x | x ∈ D.BaseRows d ∨
  ∃ (j : J) (S : D.SupplementRow j), x = S.target}

theorem supplement_exists (hh : D.Distinct) (g : D.Regular)
    {j : J} (q : D.SinglePair j) (high : D.height (D.mark q.k) < D.ht q.i)
    (slot : ∃ t f, D.mark q.k + D.mark q.i = D.value t f)
    (nc : ¬D.NoComplement q.i q.k) :
    ∃ S : D.SupplementRow j, S.q = q := by
  by_contra no
  apply nc
  intro m a u v am lower
  have eq : D.mark q.i + (D.mark m + D.mark a) = D.value m (!u) + D.value a (!v) := by
    rw [lower,add_add_add_comm,←D.partner m u,←D.partner a v,←add_assoc (D.value m u),
      double_zero,zero_add,←add_assoc (D.value a v),double_zero,zero_add]
  constructor
  · intro bad
    obtain ⟨t,e,ht⟩ := slot
    rw [bad,add_comm (D.mark q.i),ht] at eq
    exact D.two_slots_neP hh _ _ _ _ _ _ eq.symm
  intro comp
  rw [comp,←add_assoc,double_zero,zero_add] at eq
  have mk := (D.unique_top (D.repr_top (!u) (!v) am eq) (D.height_top g (hh.nz q.k))).trans_lt high
  exact no ⟨⟨q,m,a,!u,!v,am,mk,eq,by rw [Bool.not_not,Bool.not_not];exact lower,slot⟩,rfl⟩

theorem active_lone (hh : D.Distinct) (g : D.Regular) {d : J → Bool} (good : D.Follows d)
    {j m a : J} {u v b : Bool} (am : D.ht a < D.ht m)
    (rep : D.mark j = D.value m u + D.value a v) (one : ¬D.Double j)
    (adj : D.value m (!u) ∈ D.opposite (D.ActiveRows d) j b)
    (has : D.Represented (D.mark m + D.value a v)) :
    D.mark m + D.value a v ∈ D.ActiveRows d := by
  refine Or.inl (D.lone_present hh good am rep one (b:=b) ?_ has)
  rcases adj.2 with orig|⟨l,S,he⟩
  · exact orig
  have top := D.repr_top u v am rep
  have eq := D.unique_top (D.height_top g (hh.nz j)) top
  exact (S.not_high hh g (D.lower_top top (D.mark_lower j)) eq.le he).elim

end Reservations.Selection.System
