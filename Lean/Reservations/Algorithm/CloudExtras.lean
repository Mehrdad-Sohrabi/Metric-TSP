import CloudDeletion
import Reservations.PaperSupplement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Supplementary opposite tests in the second comparison

Enumerate both complementary representations. This uses no ordering of
equal witnesses, and every listed target is justified by a supplement.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false

def complementMatch (p : Book) (q z : AdviceRow) :=
  (List.range p.1.1).any (atLayer false p.1.1 (q.2.1,z.1,true)) &&
  [true,false].any fun u =>
    occurs p.1.1 q.1 u z && reprCode p q.2.1 (z.1,z.2.1,!z.2.2) (!u)

def extraAccept (p : Book) (j : Owner) (q : AdviceRow) :=
  !hasDouble p j &&
  ([true,false].any fun c => occurs p.1.1 j c q) &&
  wordIsSlot p (xorBits p.1.1 (markWord p.1.1 q.1) (markWord p.1.1 q.2.1)) &&
  (advicePairs p).any (complementMatch p q)

def extraWord (p : Book) (q : AdviceRow) :=
  shiftSlot p.1.1 (markWord p.1.1 q.1) q.2.1 q.2.2

def extrasAt (p : Book) (j : Owner) :=
  ((advicePairs p).filter (extraAccept p j)).map (extraWord p)

def supplementRows (p : Book) : Rows := p.2.1.2.flatMap (extrasAt p)

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

namespace Reads
variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i,D.Below D.n (D.raw i))
include h hc hb

theorem complementMatch_iff (k i : J) (b : Bool) (t a : J) (v : Bool) :
    complementMatch p (own k,own i,b) (own t,own a,v) = true ↔
    D.ht t < D.ht i ∧ ∃ u, (D.ht a < D.ht t ∧ D.mark k = D.value t u + D.value a v) ∧
      D.mark i = D.value t (!u) + D.value a (!v) := by
  rw [complementMatch,Bool.and_eq_true,h.layer_eq hb,both_bits]
  apply and_congr (by simp)
  apply exists_congr
  intro u
  rw [Bool.and_eq_true,h.occurs_eq hc hb,h.reprCode_iff hc hb]

theorem extraAccept_iff (j k i : J) (b : Bool) :
    extraAccept p (own j) (own k,own i,b) = true ↔
      ∃ S : D.SupplementRow j, S.q.k = k ∧ S.q.i = i ∧ S.q.b = b := by
  simp only [extraAccept,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,h.hasDouble_iff hc hb,
    both_bits,h.occurs_eq hc hb,h.markWord_eq hb]
  have eq := query_sum (m:=m) (D.mark_below k) (D.mark_below i)
  rw [← h.width] at eq
  rw [eq,h.wordIsSlot_iff hb hc (below_sum (D.mark_below k) (D.mark_below i)),List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨hn,c,lo,repr⟩,slot⟩,z,hz,hit⟩
    obtain ⟨t,a,v,rfl⟩ := (h.pair_mem z).mp hz
    obtain ⟨ti,u,⟨at',hi⟩,lower⟩ := (h.complementMatch_iff hc hb k i b t a v).mp hit
    let q : D.SinglePair j := ⟨i,k,b,c,lo,D.lower_top (D.repr_top _ _ lo repr) (D.mark_lower j),
      repr.trans (add_comm _ _),hn⟩
    exact ⟨⟨q,t,a,u,v,at',ti,hi,lower,slot⟩,rfl,rfl,rfl⟩
  rintro ⟨S,rfl,rfl,rfl⟩
  exact ⟨⟨⟨S.q.single,S.q.c,S.q.earlier,S.q.pair.trans (add_comm _ _)⟩,S.slot⟩,
    _,(h.pair_mem _).mpr ⟨S.m,S.a,S.v,rfl⟩,
    (h.complementMatch_iff hc hb _ _ _ _ _ _).mpr ⟨S.earlierSlot,S.u,⟨S.am,S.higher⟩,S.lower⟩⟩

omit hc in
theorem extraWord_eq {j : J} (S : D.SupplementRow j) :
    extraWord p (own S.q.k,own S.q.i,S.q.b) = queryAt D D.n S.target := by
  rw [extraWord,h.markWord_eq hb,h.shiftSlot_eq hb (D.mark_below _),S.target_eq,add_comm]

theorem extrasAt_mem (j : J) (u : Bits) :
    u ∈ extrasAt p (own j) ↔ ∃ S : D.SupplementRow j, u = queryAt D D.n S.target := by
  simp only [extrasAt,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨q,⟨hq,hit⟩,rfl⟩
    obtain ⟨k,i,b,rfl⟩ := (h.pair_mem q).mp hq
    obtain ⟨S,rfl,rfl,rfl⟩ := (h.extraAccept_iff hc hb j k i b).mp hit
    exact ⟨S,h.extraWord_eq hb S⟩
  rintro ⟨S,rfl⟩
  exact ⟨_,⟨(h.pair_mem _).mpr ⟨S.q.k,S.q.i,S.q.b,rfl⟩,
    (h.extraAccept_iff hc hb j _ _ _).mpr ⟨S,rfl,rfl,rfl⟩⟩,h.extraWord_eq hb S⟩

theorem extras_words [Fintype A] :
    Words D {x | ∃ (j : J) (S : D.SupplementRow j), x = S.target}.toFinset (supplementRows p) := by
  constructor
  · intro a ha
    obtain ⟨j,S,rfl⟩ := Set.mem_toFinset.mp ha
    exact fun i hi => S.top.1 _ ((D.bound S.q.i).trans_le hi)
  intro u
  simp only [supplementRows,List.mem_flatMap,h.owner_mem,Set.mem_toFinset,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨o,⟨j,rfl⟩,hu⟩
    obtain ⟨S,rfl⟩ := (h.extrasAt_mem hc hb j u).mp hu
    exact ⟨_,⟨j,S,rfl⟩,rfl⟩
  rintro ⟨a,⟨j,S,rfl⟩,rfl⟩
  exact ⟨_,⟨j,rfl⟩,(h.extrasAt_mem hc hb _ _).mpr ⟨S,rfl⟩⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.extras_words
