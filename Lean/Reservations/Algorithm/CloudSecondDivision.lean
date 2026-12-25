import CloudCoverFairProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Row reduction for the quotient comparisons.  The pins have distinct leading
coordinates.  A downward pass consequently requires just one XOR per coordinate. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

def leading (k : ℕ) (u : Bits) := settled (k+1) u && u.contains k

def divideStep (c : ℕ × Rows) (u : Bits) (k : ℕ) :=
  if u.contains k then xorBits c.1 u ((c.2.filter (leading k)).headD []) else u

def divides (n : ℕ) (L : Rows) (u : Bits) :=
  ((List.range n).reverse.foldl (divideStep (n,L)) u).isEmpty

def lanes (p : Book) (P : Bits) : Rows :=
  (p.2.1.1.filter fun a => P.contains a.1).map fun a => a.2.1

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {S : Finset I} {a b : A} {L : Rows} {k m : ℕ}

def Separated (D : System I J A) (S : Finset I) : Prop :=
  ∀ k, ∀ i ∈ S, ∀ j ∈ S, D.Top k (D.raw i) → D.Top k (D.raw j) → i = j

theorem separated_of_slots (s : J → Bool) (h : ∀ i ∈ S, ∃ j, i = D.slot j (s j)) :
    Separated D S := by
  intro k i hi l hl t u
  obtain ⟨j,rfl⟩ := h _ hi
  obtain ⟨b,rfl⟩ := h _ hl
  have eq : j = b := D.inj ((D.unique_top (D.top j (s j)) t).trans (D.unique_top u (D.top b (s b))))
  rw [eq]

def cut (D : System I J A) (S : Finset I) (k : ℕ) :=
  S.filter fun i => D.Below k (D.raw i)

theorem below_sum (ha : D.Below k a) (hb : D.Below k b) : D.Below k (a+b) := by
  intro i hi
  rw [map_add,ha i hi,hb i hi,add_zero]

theorem query_contains (ha : D.Below D.n a) (i : ℕ) :
    (queryAt D D.n a).contains i = true ↔ D.test i a = 1 := by
  simp only [queryAt,List.contains_iff_mem,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact and_iff_right_of_imp fun eq => lt_of_not_ge fun ge => zero_ne_one ((ha _ ge).symm.trans eq)

theorem query_leading (ha : D.Below D.n a) (i : ℕ) :
    leading i (queryAt D D.n a) = true ↔ D.Top i a := by
  rw [leading,Bool.and_eq_true,query_contains ha,settled_iff]
  apply and_congr_left
  intro _
  constructor
  · intro ht j hj
    rcases binary (D.test j a) with h|h
    · exact h
    exact ((ht j (List.contains_iff_mem.mp ((query_contains ha _).mpr h))).not_ge hj).elim
  intro ht j hj
  exact lt_of_not_ge fun le => zero_ne_one ((ht j le).symm.trans
    ((query_contains ha _).mp (List.contains_iff_mem.mpr hj)))

theorem query_sum (ha : D.Below D.n a) (hb : D.Below D.n b) :
    xorBits (D.n+m) (queryAt D D.n a) (queryAt D D.n b) = queryAt D D.n (a+b) := by
  have h : support (D.n+m) (queryAt D D.n (a+b)) = queryAt D D.n (a+b) :=
    support_prefix D.n m _
  refine Eq.trans ?_ h
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  have h₁ := query_contains ha i
  have h₂ := query_contains hb i
  have h₃ := query_contains (below_sum ha hb) i
  rw [h₃,map_add]
  rcases binary (D.test i a) with u|u <;> rcases binary (D.test i b) with v|v <;>
    cases e₁ : (queryAt D D.n a).contains i <;> cases e₂ : (queryAt D D.n b).contains i <;>
    simp only [e₁,e₂] at h₁ h₂ <;> simp [u,v,double_zero] at h₁ h₂ ⊢

theorem query_zero (hc : D.Coordinates) (ha : D.Below D.n a) :
    (queryAt D D.n a).isEmpty = true ↔ a = 0 := by
  constructor
  · intro eq
    by_contra h
    obtain ⟨i,t⟩ := hc _ h
    have := (query_contains ha i).mpr t.2
    simp [List.isEmpty_iff.mp eq] at this
  rintro rfl
  simp [queryAt]

theorem cut_zero (hc : D.Coordinates) :
    a ∈ pins D.raw (cut D S 0) ↔ a = 0 := by
  constructor
  · intro h
    suffices le : pins D.raw (cut D S 0) ≤ ⊥ by exact (Submodule.mem_bot F).mp (le h)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_contra ne
    obtain ⟨k,t⟩ := hc (D.raw i) (fun he => ne ((Submodule.mem_bot F).mpr he))
    exact one_ne_zero (t.2.symm.trans ((mem_filter.mp hi).2 k (Nat.zero_le _)))
  rintro rfl
  exact Submodule.zero_mem _

theorem cut_next (hs : Separated D S) {i : I} (hi : i ∈ S) (ht : D.Top k (D.raw i)) :
    cut D S (k+1) = insert i (cut D S k) := by
  ext j
  simp only [cut,mem_insert,mem_filter]
  constructor
  · rintro ⟨hj,h⟩
    rcases binary (D.test k (D.raw j)) with hj0|hj1
    · right
      refine ⟨hj,fun t le => ?_⟩
      rcases le.eq_or_lt with e|lt
      · rw [← e,hj0]
      exact h t lt
    exact Or.inl (hs _ _ hj _ hi ⟨h,hj1⟩ ht)
  rintro (rfl|⟨hj,h⟩)
  · exact ⟨hi,ht.1⟩
  exact ⟨hj,fun t le => h t (by omega)⟩

theorem cut_skip (he : ¬ ∃ i ∈ S, D.Top k (D.raw i)) :
    cut D S (k+1) = cut D S k := by
  ext i
  simp only [cut,mem_filter]
  refine and_congr_right fun hi => ⟨fun h t le => ?_, fun h t le => h _ (by omega)⟩
  rcases le.eq_or_lt with e|lt
  · rw [← e]
    exact (binary _).resolve_right (fun eq => he ⟨i,hi,h,eq⟩)
  exact h _ lt

theorem cut_lower (h : a ∈ pins D.raw (cut D S k)) : D.test k a = 0 := by
  have q : pins D.raw (cut D S k) ≤ LinearMap.ker (D.test k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2 _ le_rfl
  exact q h

theorem cut_pivot (hs : Separated D S) {i : I} (hi : i ∈ S) (ht : D.Top k (D.raw i)) :
    a ∈ pins D.raw (cut D S (k+1)) ↔
      (if D.test k a = 1 then a + D.raw i else a) ∈ pins D.raw (cut D S k) := by
  have split : a ∈ pins D.raw (cut D S (k+1)) ↔
      a ∈ pins D.raw (cut D S k) ∨ a + D.raw i ∈ pins D.raw (cut D S k) := by
    rw [cut_next hs hi ht]
    simp only [pins,coe_insert,Set.image_insert_eq,Submodule.mem_span_insert']
    constructor
    · rintro ⟨b,hb⟩
      rcases binary b with rfl|rfl
      · left; simpa using hb
      right; simpa using hb
    rintro (hm|hm)
    · exact ⟨0,by simpa using hm⟩
    exact ⟨1,by simpa using hm⟩
  rw [split]
  split
  · next h => exact or_iff_right (fun q => one_ne_zero (h.symm.trans (cut_lower q)))
  next h =>
    refine or_iff_left fun q => ?_
    have e := cut_lower q
    rw [map_add,ht.2] at e
    rcases binary (D.test k a) with e'|e'
    · rw [e',zero_add] at e
      exact one_ne_zero e
    exact h e'

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.cut_pivot



