import CloudDeletionProject
import CloudSecondAssemble
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Choosing the descending deletions

Prefer the true slot when there is a matching request. A double mark
never has a request, so computing a preference for it is harmless. The
decision at a layer is independent of all later changes at lower layers.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false

def reprCode (p : Book) (o : Owner) (z : AdviceRow) (b : Bool) :=
  markWord p.1.1 o == xorBits p.1.1 (slotWord z.1 b) (slotWord z.2.1 z.2.2)

def requestCode (p : Book) (d : Bits) (o : Owner) (z : AdviceRow) :=
  (List.range p.1.1).any (atLayer false p.1.1 z) &&
  [true,false].any fun b => reprCode p o z b &&
    presentCode p d o (shiftSlot p.1.1 (slotWord o false) z.1 (!b))

def preferTrue (p : Book) (d : Bits) (o : Owner) :=
  (advicePairs p).any (requestCode p d o)

def deletionStep (p : Book) (d : Bits) (k : ℕ) :=
  d ++ (p.2.1.2.filter fun o =>
    leading k o.2.1.2.1 && preferTrue p d o).map fun o => o.1.1

def deletionFrom (p : Book) (d : Bits) (t : ℕ) :=
  (List.range t).reverse.foldl (deletionStep p) d

def deletions (p : Book) := deletionFrom p [] p.1.1

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

theorem deletion_next (p : Book) (d : Bits) (k : ℕ) :
    deletionFrom p d (k+1) = deletionFrom p (deletionStep p d k) k := by
  simp only [deletionFrom,List.range_succ,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.foldl_cons]

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i))
include h hb hc

theorem reprCode_iff (j i a : J) (b v : Bool) :
    reprCode p (own j) (own i,own a,v) b = true ↔
      D.mark j = D.value i b + D.value a v := by
  rw [reprCode,beq_iff_eq,h.markWord_eq hb,h.slotWord_eq,h.slotWord_eq,h.width,
    query_sum (below_value hb i b) (below_value hb a v)]
  exact query_eq_iff hc (D.mark_below j) (below_sum (below_value hb i b) (below_value hb a v))

theorem requestCode_iff (d : Bits) (j i a : J) (v : Bool) :
    requestCode p d (own j) (own i,own a,v) = true ↔
    D.ht a < D.ht i ∧ ∃ b, D.mark j = D.value i b + D.value a v ∧
      D.PresentAt (removed own d) (D.ht j) (D.value j false + D.value i (!b)) := by
  rw [requestCode,Bool.and_eq_true,h.layer_eq hb,both_bits]
  apply and_congr (by simp)
  apply exists_congr
  intro b
  rw [Bool.and_eq_true,h.reprCode_iff hc hb,h.slotWord_eq,h.shiftSlot_eq hb (below_value hb _ _)]
  exact and_congr Iff.rfl (h.presentCode_iff hb hc d j
    (below_sum (below_value hb _ _) (below_value hb _ _)))

theorem preferTrue_iff (d : Bits) (j : J) (hj : ¬D.Double j) :
    preferTrue p d (own j) = true ↔ D.Asked (removed own d) j true := by
  rw [preferTrue,List.any_eq_true]
  constructor
  · rintro ⟨z,hz,ok⟩
    obtain ⟨i,a,v,rfl⟩ := (h.pair_mem z).mp hz
    obtain ⟨lt,b,eq,hit⟩ := (h.requestCode_iff hc hb d j i a v).mp ok
    exact ⟨i,a,b,v,lt,eq,hj,hit⟩
  rintro ⟨i,a,b,v,lt,eq,_,hit⟩
  exact ⟨_,(h.pair_mem _).mpr ⟨i,a,v,rfl⟩,
    (h.requestCode_iff hc hb d j i a v).mpr ⟨lt,b,eq,hit⟩⟩

omit hc in
theorem deletionStep_eq (d : Bits) (k : ℕ) (j : J) :
    removed own (deletionStep p d k) j = true ↔ removed own d j = true ∨
      D.ht j = k ∧ preferTrue p d (own j) = true := by
  simp only [removed,List.contains_iff_mem,deletionStep,List.mem_append,List.mem_map,
    List.mem_filter,h.owner_mem,Bool.and_eq_true]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨o,⟨⟨i,rfl⟩,hl,ht⟩,eq⟩
    obtain rfl := h.coin_id eq
    exact ⟨(h.head_layer hb _ _).mp hl,ht⟩
  rintro ⟨hl,ht⟩
  exact ⟨_,⟨⟨j,rfl⟩,(h.head_layer hb _ _).mpr hl,ht⟩,rfl⟩

omit hc in
theorem deletion_stable (d : Bits) (k : ℕ) (j : J) (high : k ≤ D.ht j) :
    removed own (deletionFrom p d k) j = removed own d j := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [deletion_next,ih _ (by omega)]
    apply Bool.eq_iff_iff.mpr
    rw [h.deletionStep_eq hb]
    simp [show D.ht j ≠ k by omega]

theorem deletion_at (d : Bits) (k : ℕ) (j : J) (low : D.ht j < k)
    (fresh : removed own d j = false) (hj : ¬D.Double j) :
    removed own (deletionFrom p d k) j = true ↔
      D.Asked (removed own (deletionFrom p d k)) j true := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [deletion_next]
    rcases (Nat.le_of_lt_succ low).eq_or_lt with eq|lt
    · have same (i : J) (hi : D.ht j < D.ht i) :
          removed own (deletionFrom p (deletionStep p d k) k) i = removed own d i := by
        rw [h.deletion_stable hb _ _ _ (by omega)]
        apply Bool.eq_iff_iff.mpr
        rw [h.deletionStep_eq hb]
        simp [show D.ht i ≠ k by omega]
      rw [h.deletion_stable hb _ _ _ eq.symm.le,h.deletionStep_eq hb,
        D.asked_congr same,h.preferTrue_iff hc hb d j hj]
      simp [eq,fresh]
    apply ih _ lt
    rw [← Bool.not_eq_true,h.deletionStep_eq hb]
    simp [fresh,lt.ne]

theorem deletions_follows : D.Follows (removed own (deletions p)) := by
  intro j hq
  obtain ⟨b,req⟩ := hq
  have single : ¬D.Double j := by
    obtain ⟨_,_,_,_,_,_,h',_⟩ := req
    exact h'
  have low := (D.bound j).trans_le (show D.n ≤ p.1.1 by rw [h.width];omega)
  have pref : removed own (deletions p) j = true ↔ D.Asked (removed own (deletions p)) j true :=
    h.deletion_at hc hb [] p.1.1 j low (by simp [removed]) single
  cases he : removed own (deletions p) j with
  | true => exact pref.mp he
  | false =>
    cases b
    · exact req
    exact (Bool.false_ne_true (he.symm.trans (pref.mpr req))).elim

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.deletions_follows
