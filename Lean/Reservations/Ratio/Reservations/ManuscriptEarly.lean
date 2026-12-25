import Reservations.ManuscriptGains

/-!
# Freshness of the upper witness tests in §13
All common exclusions and all witnesses of the upper slot lie below
the lower slot when its index exceeds the top of the upper mark.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1450000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {a : A}

theorem Doubled.member_pair (h : D.Doubled j) (hh : D.Distinct) {O : Finset A}
    (ho : ∀ c ∈ O, ∃ i e, D.ht i < D.ht j ∧ c = D.value i e)
    {ω : TrialWords J} {ds : Bool} (ha : a ∈ h.witnesses (D.forcedW O j) ω ds) :
    a ∈ h.firstPair ∨ a ∈ h.otherPair := by
  unfold Doubled.witnesses at ha
  split at ha
  · exact .inl ha
  split at ha
  · exact .inr ha
  split at ha
  · exact h.forced_in_pair hh ho ha
  next k e he =>
    split at ha
    · rcases mem_insert.mp ha with rfl|ha
      · exact mem_union.mp (h.optional_mem he).2
      · exact h.forced_in_pair hh ho ha
    exact h.forced_in_pair hh ho ha

namespace Descending
variable (δ : D.Descending) (hh : D.Distinct) [Fintype J]

theorem early (g : D.Regular) (q : D.SinglePair j)
    (lt : D.height (D.mark q.k) < D.ht q.i) : (δ.scan hh).EarlyTests q := by
  have top := D.height_top g (hh.nz q.k)
  have low {m : J} (ht : D.Top (D.ht m) (D.mark q.k)) : D.ht m < D.ht q.i :=
    (D.unique_top ht top).trans_lt lt
  have slot {m : J} (e : Bool) (h : D.ht m < D.ht q.i) :
      D.Below (D.ht q.i) (D.value m e) := fun _ hn => (D.top m e).1 _ (h.trans_le hn)
  have sum {m : J} (e : Bool) (h : D.ht m < D.ht q.i) :
      D.Below (D.ht q.i) (D.mark q.k + D.value m e) := by
    intro u hu
    rw [map_add,top.1 u (lt.trans_le hu),slot e h u hu,add_zero]
  constructor
  · intro ω S hS v hv
    rcases D.mem_common.mp hS with ⟨m,ht,rfl⟩ | ⟨_,m,e,ht,rfl⟩ | ⟨p,hp⟩
    · rcases mem_insert.mp hv with rfl|he
      · exact fun _ hn => D.mark_lower m _ ((low ht).le.trans hn)
      rw [mem_singleton.mp he]
      exact sum _ (low ht)
    · rw [mem_singleton.mp hv]
      exact sum _ (low ht)
    · have h := low (D.repr_top _ _ p.earlier (p.pair.trans (add_comm _ _)))
      rcases hp with rfl|rfl <;> rw [mem_singleton.mp hv]
      · exact slot _ (p.earlier.trans h)
      · exact slot _ h
  · intro ω v hv
    change v ∈ (δ.tests hh ω).wit q.k q.c at hv
    simp only [tests] at hv
    split at hv
    next hd =>
      let h := (D.doubled hh hd).some
      have l := low (D.repr_top _ _ h.lt h.left)
      have mem := h.member_pair hh (δ.slots _ _) hv
      simp only [Doubled.firstPair,Doubled.otherPair,mem_insert,mem_singleton] at mem
      rcases mem with (rfl|rfl)|(rfl|rfl)
      · exact slot _ l
      · exact slot _ (h.lt.trans l)
      · exact slot _ l
      · exact slot _ (h.lt'.trans l)
    exact (notMem_empty v hv).elim
end Descending
end Reservations.Selection.System
