import Reservations.TypeTwoEvents

/-!
# Paired children never pay a shared pair

With the child law, a paired child `j` (layout 200, representation `p + a₀` with upper slot `p`)
has no strict pair event below its top (`no_strict_paired`) and no pair event with a partner of
the same top (`no_level_paired`): in both cases the partner's mark is `p + a₀ + t` for a lower slot
`t`, which with the partner's mark (if the partner is above `j`) or its two slots (if below) is a
circuit through both summands (`no_mark_three`; Draft 6583–6663). So in every pair event of a
paired child the partner sees the slot and has layout 000 or 100 (`paired_pair_partner`), the
shares can be moved off the paired children (`dropTwo`), and then a paired child holds no share
(`pairShare_two`). This discharges protection at layout 200 (`twoProtected_of_dropTwo`).

`allocations_of_canonical_two`: `Allocations` follows from canonical data whose shares are moved
off the paired children, together with its mean bounds. The event cover and `early` are no longer
hypotheses.
-/

noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace Order
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]

/-- A mark that is the sum of the two summands of a paired child's representation and one more
lower slot gives a circuit through both summands. -/
theorem no_mark_three (law : o.ChildLaw) (hh : o.system.Distinct)
    {j : Owners B s} (q : o.system.SinglePair j) (hp : o.system.pairedChild j)
    {k m : Owners B s} {d : Bool} (hm : o.system.ht m < o.system.ht j)
    (t1 : o.system.value m d ≠ o.system.value q.k q.c)
    (t2 : o.system.value m d ≠ o.system.value q.i q.b) (hk : k ≠ j)
    (eq : o.system.mark k =
      o.system.value q.k q.c + o.system.value q.i q.b + o.system.value m d) : False := by
  have hlaw := (law j true _ _ (paired_branching o hh q hp)).2
  have nzv : ∀ (m : Owners B s) (d : Bool), o.system.value m d ≠ 0 := by
    intro m d h
    have t := (o.system.top m d).2
    rw [h, map_zero] at t
    exact zero_ne_one t
  have hka : o.system.value q.k q.c ≠ o.system.value q.i q.b := by
    intro h
    have := o.system.unique_top (o.system.top q.k q.c) (h ▸ o.system.top q.i q.b)
    have := q.earlier
    omega
  have hk' := q.below
  have hi' := q.earlier
  have lowP : o.system.Below (o.system.ht j) (o.system.value q.k q.c) := value_below_of_lt _ hk'
  have lowA : o.system.Below (o.system.ht j) (o.system.value q.i q.b) :=
    value_below_of_lt _ (hi'.trans hk')
  have lowT : o.system.Below (o.system.ht j) (o.system.value m d) := value_below_of_lt _ hm
  have hne : o.system.ht k ≠ o.system.ht j := fun h => hk (o.system.inj h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- the partner is lower: replace its mark by its two slots
    have other : ∀ e, o.system.value k (!e) = o.system.mark k + o.system.value k e := by
      intro e
      rw [← o.system.partner k e, add_comm (o.system.value k e), add_assoc, double_zero, add_zero]
    have notP : ∀ e, o.system.value k e ≠ o.system.value q.k q.c := by
      intro e h
      have h2 : o.system.value k (!e) = o.system.value q.i q.b + o.system.value m d := by
        rw [other, h, eq]
        have : o.system.value q.k q.c + o.system.value q.i q.b + o.system.value m d +
            o.system.value q.k q.c = (o.system.value q.k q.c + o.system.value q.k q.c) +
            (o.system.value q.i q.b + o.system.value m d) := by abel
        rw [this, double_zero, zero_add]
      exact slot_add_slot_ne hh _ _ _ _ _ _ h2.symm
    have notA : ∀ e, o.system.value k e ≠ o.system.value q.i q.b := by
      intro e h
      have h2 : o.system.value k (!e) = o.system.value q.k q.c + o.system.value m d := by
        rw [other, h, eq]
        have : o.system.value q.k q.c + o.system.value q.i q.b + o.system.value m d +
            o.system.value q.i q.b = (o.system.value q.i q.b + o.system.value q.i q.b) +
            (o.system.value q.k q.c + o.system.value m d) := by abel
        rw [this, double_zero, zero_add]
      exact slot_add_slot_ne hh _ _ _ _ _ _ h2.symm
    have notT : ∀ e, o.system.value k e ≠ o.system.value m d := by
      intro e h
      have h2 : o.system.value k (!e) = o.system.value q.k q.c + o.system.value q.i q.b := by
        rw [other, h, eq]
        have : o.system.value q.k q.c + o.system.value q.i q.b + o.system.value m d +
            o.system.value m d = (o.system.value m d + o.system.value m d) +
            (o.system.value q.k q.c + o.system.value q.i q.b) := by abel
        rw [this, double_zero, zero_add]
      exact slot_add_slot_ne hh _ _ _ _ _ _ h2.symm
    have hpk : o.system.value k true + o.system.value k false = o.system.mark k :=
      o.system.partner k true
    have k12 : o.system.value k true ≠ o.system.value k false := by
      intro h
      apply hh.nz k
      rw [← hpk, h, double_zero]
    let C : Finset (J → F) := insert (o.system.value q.k q.c) (insert (o.system.value q.i q.b)
      (insert (o.system.value m d) (insert (o.system.value k true) {o.system.value k false})))
    have m1 : o.system.value q.k q.c ∉ insert (o.system.value q.i q.b)
        (insert (o.system.value m d) (insert (o.system.value k true)
          ({o.system.value k false} : Finset (J → F)))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hka, t1.symm, (notP true).symm, (notP false).symm⟩
    have m2 : o.system.value q.i q.b ∉ insert (o.system.value m d) (insert (o.system.value k true)
        ({o.system.value k false} : Finset (J → F))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨t2.symm, (notA true).symm, (notA false).symm⟩
    have m3 : o.system.value m d ∉ insert (o.system.value k true)
        ({o.system.value k false} : Finset (J → F)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(notT true).symm, (notT false).symm⟩
    have m4 : o.system.value k true ∉ ({o.system.value k false} : Finset (J → F)) := by
      simp only [Finset.mem_singleton]
      exact k12
    have hsum : ∑ c ∈ C, c = 0 := by
      simp only [C]
      rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_insert m4,
        Finset.sum_singleton]
      have h : o.system.value q.k q.c + (o.system.value q.i q.b + (o.system.value m d +
          (o.system.value k true + o.system.value k false))) =
          (o.system.value q.k q.c + o.system.value q.i q.b + o.system.value m d) +
          (o.system.value k true + o.system.value k false) := by abel
      rw [h, ← eq, hpk, double_zero]
    have h0 : (0 : J → F) ∉ C := by
      simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm⟩
    have hc : C.card ≤ 5 := by
      have c1 := Finset.card_insert_le (o.system.value q.k q.c) (insert (o.system.value q.i q.b)
        (insert (o.system.value m d) (insert (o.system.value k true)
          ({o.system.value k false} : Finset (J → F)))))
      have c2 := Finset.card_insert_le (o.system.value q.i q.b) (insert (o.system.value m d)
        (insert (o.system.value k true) ({o.system.value k false} : Finset (J → F))))
      have c3 := Finset.card_insert_le (o.system.value m d)
        (insert (o.system.value k true) ({o.system.value k false} : Finset (J → F)))
      have c4 := Finset.card_insert_le (o.system.value k true)
        ({o.system.value k false} : Finset (J → F))
      rw [Finset.card_singleton] at c4
      simp only [C]
      omega
    have hlow : ∀ x ∈ C, o.system.Below (o.system.ht j) x := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact lowP
      · exact lowA
      · exact lowT
      · exact value_below_of_lt _ hlt
      · exact value_below_of_lt _ hlt
    have hadm : ∀ x ∈ C, o.Admitted (o.system.ht j) x := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
    exact hlaw C hlow hadm (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (circuit_of_card_le_five ⟨_, Finset.mem_insert_self _ _⟩ hsum h0 hc)
  · -- the partner is higher: its mark is admitted
    have sepK : ∀ (m' : Owners B s) (d' : Bool), o.system.value m' d' ≠ o.system.mark k :=
      fun m' d' h => hh.sep k m' d' h.symm
    let C : Finset (J → F) := insert (o.system.value q.k q.c) (insert (o.system.value q.i q.b)
      (insert (o.system.value m d) {o.system.mark k}))
    have m1 : o.system.value q.k q.c ∉ insert (o.system.value q.i q.b)
        (insert (o.system.value m d) ({o.system.mark k} : Finset (J → F))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hka, t1.symm, sepK _ _⟩
    have m2 : o.system.value q.i q.b ∉ insert (o.system.value m d)
        ({o.system.mark k} : Finset (J → F)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨t2.symm, sepK _ _⟩
    have m3 : o.system.value m d ∉ ({o.system.mark k} : Finset (J → F)) := by
      simp only [Finset.mem_singleton]
      exact sepK _ _
    have hsum : ∑ c ∈ C, c = 0 := by
      simp only [C]
      rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_singleton]
      have h : o.system.value q.k q.c + (o.system.value q.i q.b + (o.system.value m d +
          o.system.mark k)) = (o.system.value q.k q.c + o.system.value q.i q.b +
          o.system.value m d) + o.system.mark k := by abel
      rw [h, ← eq, double_zero]
    have h0 : (0 : J → F) ∉ C := by
      simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm, (hh.nz k).symm⟩
    have hc : C.card ≤ 5 := by
      have c1 := Finset.card_insert_le (o.system.value q.k q.c) (insert (o.system.value q.i q.b)
        (insert (o.system.value m d) ({o.system.mark k} : Finset (J → F))))
      have c2 := Finset.card_insert_le (o.system.value q.i q.b)
        (insert (o.system.value m d) ({o.system.mark k} : Finset (J → F)))
      have c3 := Finset.card_insert_le (o.system.value m d) ({o.system.mark k} : Finset (J → F))
      rw [Finset.card_singleton] at c3
      simp only [C]
      omega
    have hlow : ∀ x ∈ C, o.system.Below (o.system.ht j) x := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact lowP
      · exact lowA
      · exact lowT
      · rw [eq]
        exact below_add (D := o.system) (below_add (D := o.system) lowP lowA) lowT
    have hadm : ∀ x ∈ C, o.Admitted (o.system.ht j) x := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨k, hgt, rfl⟩
    exact hlaw C hlow hadm (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (circuit_of_card_le_five ⟨_, Finset.mem_insert_self _ _⟩ hsum h0 hc)

/-- A paired child that is not double is singly represented. -/
theorem pairedSingle {j : Owners B s} (hp : o.system.pairedChild j) (hd : ¬ o.system.Double j) :
    Nonempty (o.system.SinglePair j) := by
  obtain ⟨i, k, b, c, lt, he, -, -⟩ := hp
  exact ⟨⟨k, i, c, b, lt, o.system.lower_top (o.system.repr_top b c lt he) (o.system.mark_lower j),
    he.trans (add_comm _ _), hd⟩⟩

/-- The owners of layout 200. -/
def TwoOwner (j : Owners B s) : Prop := o.system.pairedChild j ∧ ¬ o.system.Double j

theorem pair_ne {j k i : Owners B s} {b : Bool}
    (eq : o.system.mark j = o.system.mark k + o.system.value i b) : k ≠ j := by
  rintro rfl
  have h : o.system.mark k + 0 = o.system.mark k + o.system.value i b := by rw [add_zero]; exact eq
  have h0 := (add_left_cancel h).symm
  have t := (o.system.top i b).2
  rw [h0, map_zero] at t
  exact zero_ne_one t

/-- **A paired child has no strict pair event below its top.** -/
theorem no_strict_paired (law : o.ChildLaw) (hh : o.system.Distinct)
    {j : Owners B s} (q : o.system.SinglePair j) (hp : o.system.pairedChild j)
    {k i : Owners B s} {b : Bool} (eq : o.system.mark j = o.system.mark k + o.system.value i b)
    {t : ℕ} (hT : o.system.Top t (o.system.mark k)) (hlt : t < o.system.ht q.k) : False := by
  have hm : o.system.Top (o.system.ht q.k) (o.system.mark j) :=
    o.system.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  have hk := pair_ne o eq
  have hs : o.system.value i b = o.system.mark j + o.system.mark k := by
    rw [eq, add_comm (o.system.mark k), add_assoc, double_zero, add_zero]
  have hk2 : o.system.mark k = o.system.mark j + o.system.value i b := by
    rw [eq, add_assoc, double_zero, add_zero]
  have T := top_add_below hm (fun l hl => hT.1 l (by omega))
  rw [← hs] at T
  have hi : q.k = i := o.system.inj (o.system.unique_top T (o.system.top i b))
  rw [← hi] at hk2
  by_cases hb : b = q.c
  · rw [hb, q.pair, add_assoc, double_zero, add_zero] at hk2
    exact hh.sep k q.i q.b hk2
  · have hb' : b = !q.c := by revert hb; generalize q.c = c; cases b <;> cases c <;> decide
    rw [hb', q.pair] at hk2
    have t1 : o.system.value q.k (!q.c) ≠ o.system.value q.k q.c := by
      intro h
      apply hh.nz q.k
      rw [← o.system.partner q.k q.c, ← h, double_zero]
    have t2 : o.system.value q.k (!q.c) ≠ o.system.value q.i q.b := by
      intro h
      have := o.system.unique_top (o.system.top q.k (!q.c)) (h ▸ o.system.top q.i q.b)
      have := q.earlier
      omega
    exact no_mark_three o law hh q hp q.below t1 t2 hk (by rw [hk2]; abel)

/-- **A paired child has no pair event with a partner of the same top.** -/
theorem no_level_paired (law : o.ChildLaw) (hh : o.system.Distinct)
    {j : Owners B s} (q : o.system.SinglePair j) (hp : o.system.pairedChild j)
    {k i : Owners B s} {b : Bool} (eq : o.system.mark j = o.system.mark k + o.system.value i b)
    (hT : o.system.Top (o.system.ht q.k) (o.system.mark k)) : False := by
  have hm : o.system.Top (o.system.ht q.k) (o.system.mark j) :=
    o.system.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  have hk := pair_ne o eq
  have hs : o.system.value i b = o.system.mark j + o.system.mark k := by
    rw [eq, add_comm (o.system.mark k), add_assoc, double_zero, add_zero]
  have hk2 : o.system.mark k = o.system.mark j + o.system.value i b := by
    rw [eq, add_assoc, double_zero, add_zero]
  have hb : o.system.Below (o.system.ht q.k) (o.system.value i b) := by
    intro l hl
    rw [hs, map_add]
    rcases eq_or_lt_of_le hl with h | h
    · rw [← h, hm.2, hT.2]
      decide +kernel
    · rw [hm.1 l h, hT.1 l h, add_zero]
  have hlow := o.system.lower_top (o.system.top i b) hb
  have t1 : o.system.value i b ≠ o.system.value q.k q.c := by
    intro h
    have := o.system.unique_top (o.system.top i b) (h ▸ o.system.top q.k q.c)
    omega
  have t2 : o.system.value i b ≠ o.system.value q.i q.b := by
    intro h
    rw [h, q.pair, add_comm (o.system.value q.i q.b), add_assoc, double_zero, add_zero] at hk2
    exact hh.sep k q.k q.c hk2
  rw [q.pair] at hk2
  exact no_mark_three o law hh q hp (hlow.trans q.below) t1 t2 hk (by rw [hk2]; abel)

/-- **In a pair event of a paired child the partner sees the slot and has layout 000 or 100.** -/
theorem paired_pair_partner (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    {j : Owners B s} (q : o.system.SinglePair j) (hp : o.system.pairedChild j)
    {k i : Owners B s} {b : Bool} (eq : o.system.mark j = o.system.mark k + o.system.value i b) :
    o.system.ht i < o.system.ht k ∧ ¬ o.system.Double k ∧ ¬ o.TwoOwner k := by
  have hm : o.system.Top (o.system.ht q.k) (o.system.mark j) :=
    o.system.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  obtain ⟨t, hT⟩ := reg.complete (o.system.mark k) (hh.nz k)
  have hgt : o.system.ht q.k < t := by
    rcases lt_trichotomy t (o.system.ht q.k) with h | h | h
    · exact (no_strict_paired o law hh q hp eq hT h).elim
    · rw [h] at hT
      exact (no_level_paired o law hh q hp eq hT).elim
    · exact h
  have hs : o.system.value i b = o.system.mark k + o.system.mark j := by
    rw [eq, ← add_assoc, double_zero, zero_add]
  have hk2 : o.system.mark k = o.system.mark j + o.system.value i b := by
    rw [eq, add_assoc, double_zero, add_zero]
  have T := top_add_below hT (fun l hl => hm.1 l (by omega))
  rw [← hs] at T
  have hti : t = o.system.ht i := o.system.unique_top T (o.system.top i b)
  have hk := o.system.lower_top hT (o.system.mark_lower k)
  refine ⟨by omega, ?_, ?_⟩
  · intro hd
    obtain ⟨P⟩ := o.system.doubled hh hd
    have := double_pair_le_top hh P hk2 hm
    omega
  · rintro ⟨hp', hd'⟩
    obtain ⟨q'⟩ := pairedSingle o hp' hd'
    have hq' : o.system.Top (o.system.ht q'.k) (o.system.mark k) :=
      o.system.repr_top q'.c q'.b q'.earlier (q'.pair.trans (add_comm _ _))
    have e := o.system.unique_top hT hq'
    exact no_strict_paired o law hh q' hp' hk2 hm (by omega)

/-- Move every shared pair off the paired children: the partner, which sees the slot and has
layout 000 or 100, takes the whole pair. -/
def dropTwo (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.PairShares) : o.system.PairShares where
  σ j k i b := if o.TwoOwner j then 0
    else if o.TwoOwner k then (if o.system.ht i < o.system.ht j then 1 else 0) else S.σ j k i b
  nonneg j k i b := by
    split_ifs <;> first | exact S.nonneg _ _ _ _ | norm_num
  le_one j k i b := by
    split_ifs <;> first | exact S.le_one _ _ _ _ | norm_num
  sees j k i b eq h := by
    by_cases hj : o.TwoOwner j
    · simp only [hj, ↓reduceIte]
    · by_cases hk : o.TwoOwner k
      · simp only [hj, hk, h, ↓reduceIte]
      · simp only [hj, hk, ↓reduceIte]
        exact S.sees j k i b eq h
  cover j k i b eq := by
    have eq' : o.system.mark k = o.system.mark j + o.system.value i b := by
      rw [eq, add_assoc, double_zero, add_zero]
    by_cases hj : o.TwoOwner j
    · obtain ⟨q⟩ := pairedSingle o hj.1 hj.2
      obtain ⟨hs, -, hk⟩ := paired_pair_partner o law reg hh q hj.1 eq
      norm_num [hj, hk, hs]
    · by_cases hk : o.TwoOwner k
      · obtain ⟨q⟩ := pairedSingle o hk.1 hk.2
        obtain ⟨hs, -, -⟩ := paired_pair_partner o law reg hh q hk.1 eq'
        norm_num [hj, hk, hs]
      · simp only [hj, hk, ↓reduceIte]
        exact S.cover j k i b eq

theorem dropTwo_σ (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.PairShares) (j k i : Owners B s) (b : Bool) :
    (o.dropTwo law reg hh S).σ j k i b = if o.TwoOwner j then 0
      else if o.TwoOwner k then (if o.system.ht i < o.system.ht j then 1 else 0)
      else S.σ j k i b := rfl

/-- After moving the pairs off the paired children and the doubles, a paired child holds no
pair share. -/
theorem pairShare_two (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.PairShares) {j : Owners B s} (hj : o.TwoOwner j)
    (x : Reservations.Selection.Mask (J → F)) (s' : Owners B s → Bool) :
    pairShare ((o.dropTwo law reg hh S).dropDouble reg hh) j x s' = 0 := by
  unfold pairShare
  have : Nonempty (Owners B s × Owners B s × Bool) := ⟨(j, j, true)⟩
  obtain ⟨q⟩ := pairedSingle o hj.1 hj.2
  have hz : ∀ w : Owners B s × Owners B s × Bool,
      (if o.system.PairEventAt x s' j w.1 w.2.1 w.2.2 then
        ((o.dropTwo law reg hh S).dropDouble reg hh).σ j w.1 w.2.1 w.2.2 else 0) = 0 := by
    intro w
    split_ifs with hev
    · obtain ⟨-, -, eq, -⟩ := hev
      have hk := (paired_pair_partner o law reg hh q hj.1 eq).2.1
      rw [PairShares.dropDouble_σ, dropTwo_σ]
      simp only [hj.2, hk, hj, ↓reduceIte]
    · rfl
  simp only [hz, ciSup_const]

/-- **Protection at layout 200 holds for canonical data whose shares are moved off the paired
children.** -/
theorem twoProtected_of_dropTwo (law : o.ChildLaw) {reg : o.system.Regular}
    {hh : o.system.Distinct} {Z : o.system.Family} (c : CanonicalData reg hh Z)
    (S₀ : o.system.PairShares) (hS : c.S = o.dropTwo law reg hh S₀) : c.TwoProtected := by
  apply twoProtected_of_pairs o law c
  intro j q _ hp x s' hpos
  have hj : o.TwoOwner j := ⟨hp, q.single⟩
  rw [hS, pairShare_two o law reg hh S₀ hj x s'] at hpos
  exact absurd hpos (lt_irrefl 0)

end Order
end Reservations.Cover.CycleTree

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I K E : Type} [Fintype I] {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

/-- **`Allocations` from canonical data and its mean bounds**: with the shares moved off the
paired children (`dropTwo`) and the doubles, the event cover and `early` hold outright. -/
theorem allocations_of_canonical_two
    (h : ∀ (reg : o.system.Regular) (hh : o.system.Distinct) (law : o.ChildLaw),
      ∃ (Z : o.system.Family) (S₀ : o.system.PairShares) (c : CanonicalData reg hh Z),
        c.S = Order.dropTwo o law reg hh S₀ ∧ MeanBounds c.plan) :
    A.Allocations o := by
  intro reg hh law _ _
  obtain ⟨Z, S₀, c, hS, m⟩ := h reg hh law
  have ce := c.cover_early (Order.twoProtected_of_dropTwo o law c S₀ hS)
  exact localAllocation_of_plan c.plan m ce.2 hh reg ce.1

end Reservations.Cover.CycleTree.Physical
