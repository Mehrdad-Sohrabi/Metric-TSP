import CloudAwardLateBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A postponed test uses the same two membership statements as the
actual comparison at its owner. Convert the scan's finite exclusion
lists to a covering event. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {n : ℕ}
    {j t m a : J} {e u v : Bool} {y : A} {f : Price J A}
namespace Late
open Award
variable {q : D.SinglePair j}

theorem opp_iff {i : J} {b : Bool} {c : A} (hc : c ∈ C.δ.red i b) (z : Outcome J A) :
    opp C i c z ↔ D.rawFail (C.δ.tests C.hh z.ω) i c z.x z.s := by
  obtain ⟨t,e,lt,rfl⟩ := C.δ.slots i b _ hc
  have low : D.Below (D.ht i) (D.value t e) := fun l h => (D.top t e).1 l (by omega)
  exact and_congr (D.stableR (C.rule z) z.x z.s (D.below_add (D.mark_lower i) low) (D.bound i).le)
    (not_congr (D.stableR (C.rule z) z.x z.s (D.mark_lower i) (D.bound i).le))

theorem covered {V : Event J A}
    (h : ∀ z, ind (fails C q.k q.c z) ≤ ind (V z) +
      ∑ c ∈ C.δ.red q.k q.c, ind (D.rawFail (C.δ.tests C.hh z.ω) q.k c z.x z.s ∧ ¬V z)) :
    covers C q V := by
  intro z hz
  specialize h z
  by_contra! no
  have zero : ∑ c ∈ C.δ.red q.k q.c, ind (D.rawFail (C.δ.tests C.hh z.ω) q.k c z.x z.s ∧ ¬V z) = 0 :=
    sum_eq_zero fun c hc => ind_zeroP fun u => no.2 c hc ((opp_iff hc z).mpr u.1)
  rw [ind_oneP hz,ind_zeroP no.1,zero] at h
  norm_num at h

theorem single_cover (C : Source D) (p : D.SinglePair q.k)
    (V : Mask A → (J → Bool) → Prop)
    (hV : ∀ x s, D.designPair p.k p.i p.c p.b x s → V x s) :
    covers C q (fun z => V z.x z.s) := by
  apply covered
  intro z
  exact D.excl_designP (C.δ.tests C.hh z.ω) C.δ.toDescentM (fun _ _ => Subset.rfl) q.k q.c
    p.earlier (p.pair.trans (add_comm _ _)) (by simp [Descending.tests,p.single])
    (fun _ hs => D.common_single C.hh p hs) V hV z.x z.s

theorem double_cover {l : J} {w : Bool} (hd : D.Double q.k)
    (am : D.ht a < D.ht m) (lm : D.ht l < D.ht m)
    (rep : D.mark q.k = D.value m u + D.value a v)
    (rep' : D.mark q.k = D.value m (!u) + D.value l w)
    (wit : ∀ ω, (C.δ.tests C.hh ω).wit q.k q.c ⊆ {D.value m u,D.value a v}) :
    covers C q (fun z => D.designPair m a u v z.x z.s) := by
  apply covered
  intro z
  refine D.excl_double_repP C.hh (C.δ.tests C.hh z.ω) C.δ.toDescentM (fun _ _ => Subset.rfl)
    q.k q.c am lm rep rep' ?_ (wit z.ω) z.x z.s
  intro S hs
  rw [D.common_double hd (D.repr_top _ _ am rep) hs]
  exact mem_insert_self ..

theorem special_zero (p : D.SinglePair q.k)
    (hs : D.mark p.k + D.mark p.i ∈ C.δ.red q.k q.c) (z : Outcome J A)
    (h : opp C q.k (D.mark p.k + D.mark p.i) z) :
    D.SpecW z.x z.s p.k p.i p.c p.b := by
  by_contra no
  exact D.special_zeroP (C.rule z) p.earlier (p.pair.trans (add_comm _ _)) z.x z.s
    ⟨(opp_iff hs z).mp h,no⟩

end Late
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.Late.special_zero
#print axioms Reservations.Paper.Fair.Search.Select.Late.double_cover
