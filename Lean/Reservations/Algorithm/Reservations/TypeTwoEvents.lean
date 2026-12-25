import Reservations.CanonicalAllocation
import Reservations.DonorGraph

/-!
# Paired children have no singleton or triple event

With the child law (Lemma donor:children: when both children of an owner occur, no admitted
circuit below it contains both summands of its representation), a paired child (layout 200) has
no singleton event (`no_single_paired`: the circuit `p, v, a₀, a`) and no triple event
(`no_triple_paired`: the circuit `p, v, a₀, s₁, s₂`), exactly as in Draft 6583–6593. So its
canonical requirement is its largest pair share (`requirementS_paired`), and protection at
layout 200 reduces to its positive pair shares (`twoProtected_of_pairs`).
`circuit_of_card_le_five` certifies the small circuits.

`allocations_of_canonical_law` gives `Allocations` from canonical data, its mean bounds, and
protection where a paired child holds a positive pair share.
-/

noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

/-- In characteristic two a nonempty set of at most five nonzero vectors with zero sum is a
circuit: a zero-sum proper part would leave a zero-sum part with one or two elements. -/
theorem circuit_of_card_le_five {A : Type} [AddCommGroup A] [Module F A] {C : Finset A}
    (hne : C.Nonempty) (hs : ∑ c ∈ C, c = 0) (h0 : (0:A) ∉ C) (hc : C.card ≤ 5) :
    Circuit C := by
  refine ⟨hne, hs, ?_⟩
  intro E hE hEne hEs
  by_contra hsub
  have hW : (C \ E).Nonempty := Finset.sdiff_nonempty.mpr hsub
  have hWs : ∑ c ∈ C \ E, c = 0 := by
    have h := Finset.sum_sdiff hE (f := fun c => c)
    rw [hEs, add_zero, hs] at h
    exact h
  have hcard : (C \ E).card + E.card = C.card := Finset.card_sdiff_add_card_eq_card hE
  have small : ∀ X ⊆ C, X.Nonempty → ∑ c ∈ X, c = 0 → X.card ≤ 2 → False := by
    intro X hX hXne hXs hX2
    have hpos := Finset.card_pos.mpr hXne
    rcases (show X.card = 1 ∨ X.card = 2 by omega) with h1 | h2
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hXs
      apply h0
      rw [← hXs]
      exact hX (Finset.mem_singleton_self x)
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      rw [Finset.sum_pair hxy] at hXs
      apply hxy
      calc x = x + (y + y) := by rw [double_zero, add_zero]
        _ = (x + y) + y := by rw [add_assoc]
        _ = y := by rw [hXs, zero_add]
  by_cases h2 : E.card ≤ 2
  · exact small E hE hEne hEs h2
  · exact small (C \ E) Finset.sdiff_subset hW hWs (by omega)

namespace Order
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]

/-- A paired child branches at its true slot over the two summands of its representation. -/
theorem paired_branching (hh : o.system.Distinct) {j : Owners B s}
    (q : o.system.SinglePair j) (hp : o.system.pairedChild j) :
    o.Branching j true (o.system.value q.k q.c) (o.system.value q.i q.b) := by
  obtain ⟨i, k, b, c, lt, he, h1, h2⟩ := hp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := o.system.one_unique hh q.single lt q.earlier he
    (q.pair.trans (add_comm _ _))
  exact ⟨q.pair.trans (add_comm _ _), (o.system.child_switch j false q.pair).mp h2, h1,
    ⟨q.k, q.c, q.below, rfl⟩, ⟨q.i, q.b, q.earlier.trans q.below, rfl⟩⟩

/-- **A paired child (layout 200) has no singleton event**: with the representation it would
give a circuit `p, v, a₀, a` through both summands (Lemma donor:children). -/
theorem no_single_paired (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    {j : Owners B s} (q : o.system.SinglePair j) (hp : o.system.pairedChild j)
    {i : Owners B s} {b : Bool} {a : J → F} (ha : o.system.Ordinary a)
    (ns : ¬ o.system.slotRow a) (eq : o.system.mark j = o.system.value i b + a) : False := by
  obtain ⟨hi, hb⟩ := Reservations.Selection.System.single_event_slot reg hh q ha ns eq
  rw [hi, hb] at eq
  have hlaw := (law j true _ _ (paired_branching o hh q hp)).2
  have hpair : o.system.mark j = o.system.value q.i q.b + o.system.value q.k q.c := q.pair
  -- nonzero slots
  have nzv : ∀ (m : Owners B s) (d : Bool), o.system.value m d ≠ 0 := by
    intro m d h
    have t := (o.system.top m d).2
    rw [h, map_zero] at t
    exact zero_ne_one t
  have hpv : o.system.value q.k q.c ≠ o.system.value q.k (!q.c) := by
    intro h
    apply hh.nz q.k
    rw [← o.system.partner q.k q.c, ← h, double_zero]
  have hka : ∀ d, o.system.value q.k d ≠ o.system.value q.i q.b := by
    intro d h
    have := o.system.unique_top (o.system.top q.k d) (h ▸ o.system.top q.i q.b)
    have := q.earlier
    omega
  have hna : ∀ (m : Owners B s) (d : Bool), a ≠ o.system.value m d := fun m d h => ns ⟨m, d, h⟩
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, add_zero] at eq
    exact hh.sep j q.k (!q.c) eq
  let C : Finset (J → F) := insert (o.system.value q.k q.c) (insert (o.system.value q.k (!q.c))
    (insert (o.system.value q.i q.b) {a}))
  have m1 : o.system.value q.k q.c ∉ insert (o.system.value q.k (!q.c))
      (insert (o.system.value q.i q.b) ({a} : Finset (J → F))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpv, hka q.c, fun h => hna _ _ h.symm⟩
  have m2 : o.system.value q.k (!q.c) ∉ insert (o.system.value q.i q.b) ({a} : Finset (J → F)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hka (!q.c), fun h => hna _ _ h.symm⟩
  have m3 : o.system.value q.i q.b ∉ ({a} : Finset (J → F)) := by
    simp only [Finset.mem_singleton]
    exact fun h => hna _ _ h.symm
  have hsum : ∑ c ∈ C, c = 0 := by
    simp only [C]
    rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_singleton]
    have h : o.system.value q.k q.c + (o.system.value q.k (!q.c) + (o.system.value q.i q.b + a)) =
        (o.system.value q.i q.b + o.system.value q.k q.c) + (o.system.value q.k (!q.c) + a) := by
      abel
    rw [h, ← hpair, eq, double_zero]
  have h0 : (0 : J → F) ∉ C := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm, ha0.symm⟩
  have hc : C.card ≤ 5 := by
    have h1 := Finset.card_insert_le (o.system.value q.k q.c) (insert (o.system.value q.k (!q.c))
      (insert (o.system.value q.i q.b) ({a} : Finset (J → F))))
    have h2 := Finset.card_insert_le (o.system.value q.k (!q.c))
      (insert (o.system.value q.i q.b) ({a} : Finset (J → F)))
    have h3 := Finset.card_insert_le (o.system.value q.i q.b) ({a} : Finset (J → F))
    rw [Finset.card_singleton] at h3
    simp only [C]
    omega
  have hlow : ∀ x ∈ C, o.system.Below (o.system.ht j) x := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
    have hk := q.below
    have hi' := q.earlier
    rcases hx with rfl | rfl | rfl | rfl
    · exact Reservations.Selection.System.value_below_of_lt _ hk
    · exact Reservations.Selection.System.value_below_of_lt _ hk
    · exact Reservations.Selection.System.value_below_of_lt _ (hi'.trans hk)
    · have ha' : x = o.system.mark j + o.system.value q.k (!q.c) := by
        rw [eq, add_comm, ← add_assoc, double_zero, zero_add]
      rw [ha']
      exact Reservations.Selection.System.below_add (D := o.system) (o.system.mark_lower j)
        (Reservations.Selection.System.value_below_of_lt _ hk)
  have hadm : ∀ x ∈ C, o.Admitted (o.system.ht j) x := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ha
  exact hlaw C hlow hadm (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (circuit_of_card_le_five ⟨_, Finset.mem_insert_self _ _⟩ hsum h0 hc)

/-- The core of the triple case: a triple through the slot `v` of the upper donor and two other
slots gives, with `p, a₀`, a circuit through both summands. -/
theorem no_triple_paired_core (law : o.ChildLaw) (hh : o.system.Distinct)
    {j : Owners B s} (q : o.system.SinglePair j) (hp : o.system.pairedChild j)
    {u₁ u₂ : Owners B s} {f₁ f₂ : Bool} (h12 : u₁ ≠ u₂) (h1 : u₁ ≠ q.k) (h2 : u₂ ≠ q.k)
    (eq : o.system.mark j =
      o.system.value q.k (!q.c) + (o.system.value u₁ f₁ + o.system.value u₂ f₂)) : False := by
  have hlaw := (law j true _ _ (paired_branching o hh q hp)).2
  have hpair : o.system.mark j = o.system.value q.i q.b + o.system.value q.k q.c := q.pair
  have nzv : ∀ (m : Owners B s) (d : Bool), o.system.value m d ≠ 0 := by
    intro m d h
    have t := (o.system.top m d).2
    rw [h, map_zero] at t
    exact zero_ne_one t
  have owner : ∀ (m m' : Owners B s) (d d' : Bool),
      o.system.value m d = o.system.value m' d' → m = m' := by
    intro m m' d d' h
    exact o.system.inj (o.system.unique_top (o.system.top m d) (h ▸ o.system.top m' d'))
  have hpv : o.system.value q.k q.c ≠ o.system.value q.k (!q.c) := by
    intro h
    apply hh.nz q.k
    rw [← o.system.partner q.k q.c, ← h, double_zero]
  have hka : ∀ d, o.system.value q.k d ≠ o.system.value q.i q.b := by
    intro d h
    have := o.system.unique_top (o.system.top q.k d) (h ▸ o.system.top q.i q.b)
    have := q.earlier
    omega
  have hs : ∀ (w₁ w₂ : Owners B s) (g₁ g₂ : Bool), o.system.mark j =
      o.system.value q.k (!q.c) + (o.system.value w₁ g₁ + o.system.value w₂ g₂) →
      o.system.value w₁ g₁ ≠ o.system.value q.i q.b := by
    intro w₁ w₂ g₁ g₂ he h
    rw [h] at he
    have e := he.symm.trans hpair
    have neg : -o.system.value q.k (!q.c) = o.system.value q.k (!q.c) :=
      neg_eq_of_add_eq_zero_right (double_zero _)
    have h3 : o.system.value w₂ g₂ = o.system.mark q.k := by
      calc o.system.value w₂ g₂
          = (o.system.value q.k (!q.c) + (o.system.value q.i q.b + o.system.value w₂ g₂))
            - o.system.value q.k (!q.c) - o.system.value q.i q.b := by abel
        _ = (o.system.value q.i q.b + o.system.value q.k q.c) - o.system.value q.k (!q.c)
            - o.system.value q.i q.b := by rw [e]
        _ = o.system.value q.k q.c + -o.system.value q.k (!q.c) := by abel
        _ = o.system.mark q.k := by rw [neg, o.system.partner]
    exact hh.sep q.k w₂ g₂ h3.symm
  have hs1 := hs u₁ u₂ f₁ f₂ eq
  have hs2 := hs u₂ u₁ f₂ f₁ (by rw [eq, add_comm (o.system.value u₁ f₁)])
  have hlev := Reservations.Selection.System.triple_level (D := o.system)
    (Ne.symm h1) (Ne.symm h2) h12 eq
  let C : Finset (J → F) := insert (o.system.value q.k q.c) (insert (o.system.value q.k (!q.c))
    (insert (o.system.value q.i q.b) (insert (o.system.value u₁ f₁) {o.system.value u₂ f₂})))
  have m1 : o.system.value q.k q.c ∉ insert (o.system.value q.k (!q.c))
      (insert (o.system.value q.i q.b) (insert (o.system.value u₁ f₁)
        ({o.system.value u₂ f₂} : Finset (J → F)))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpv, hka q.c, fun h => h1 (owner _ _ _ _ h).symm, fun h => h2 (owner _ _ _ _ h).symm⟩
  have m2 : o.system.value q.k (!q.c) ∉ insert (o.system.value q.i q.b)
      (insert (o.system.value u₁ f₁) ({o.system.value u₂ f₂} : Finset (J → F))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hka (!q.c), fun h => h1 (owner _ _ _ _ h).symm, fun h => h2 (owner _ _ _ _ h).symm⟩
  have m3 : o.system.value q.i q.b ∉ insert (o.system.value u₁ f₁)
      ({o.system.value u₂ f₂} : Finset (J → F)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hs1 h.symm, fun h => hs2 h.symm⟩
  have m4 : o.system.value u₁ f₁ ∉ ({o.system.value u₂ f₂} : Finset (J → F)) := by
    simp only [Finset.mem_singleton]
    exact fun h => h12 (owner _ _ _ _ h)
  have hsum : ∑ c ∈ C, c = 0 := by
    simp only [C]
    rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_insert m4,
      Finset.sum_singleton]
    have h : o.system.value q.k q.c + (o.system.value q.k (!q.c) + (o.system.value q.i q.b +
        (o.system.value u₁ f₁ + o.system.value u₂ f₂))) =
        (o.system.value q.i q.b + o.system.value q.k q.c) +
          (o.system.value q.k (!q.c) + (o.system.value u₁ f₁ + o.system.value u₂ f₂)) := by
      abel
    rw [h, ← hpair, ← eq, double_zero]
  have h0 : (0 : J → F) ∉ C := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm, (nzv _ _).symm⟩
  have hc : C.card ≤ 5 := by
    have c1 := Finset.card_insert_le (o.system.value q.k q.c) (insert (o.system.value q.k (!q.c))
      (insert (o.system.value q.i q.b) (insert (o.system.value u₁ f₁)
        ({o.system.value u₂ f₂} : Finset (J → F)))))
    have c2 := Finset.card_insert_le (o.system.value q.k (!q.c)) (insert (o.system.value q.i q.b)
      (insert (o.system.value u₁ f₁) ({o.system.value u₂ f₂} : Finset (J → F))))
    have c3 := Finset.card_insert_le (o.system.value q.i q.b)
      (insert (o.system.value u₁ f₁) ({o.system.value u₂ f₂} : Finset (J → F)))
    have c4 := Finset.card_insert_le (o.system.value u₁ f₁)
      ({o.system.value u₂ f₂} : Finset (J → F))
    rw [Finset.card_singleton] at c4
    simp only [C]
    omega
  have hlow : ∀ x ∈ C, o.system.Below (o.system.ht j) x := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
    have hk := q.below
    have hi' := q.earlier
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Reservations.Selection.System.value_below_of_lt _ hk
    · exact Reservations.Selection.System.value_below_of_lt _ hk
    · exact Reservations.Selection.System.value_below_of_lt _ (hi'.trans hk)
    · exact Reservations.Selection.System.value_below_of_lt _ hlev.2.1
    · exact Reservations.Selection.System.value_below_of_lt _ hlev.2.2
  have hadm : ∀ x ∈ C, o.Admitted (o.system.ht j) x := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
  exact hlaw C hlow hadm (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    (circuit_of_card_le_five ⟨_, Finset.mem_insert_self _ _⟩ hsum h0 hc)

/-- **A paired child (layout 200) has no triple event.** -/
theorem no_triple_paired (law : o.ChildLaw) (hh : o.system.Distinct)
    {j : Owners B s} (q : o.system.SinglePair j) (hp : o.system.pairedChild j)
    {i k l : Owners B s} {b c e : Bool} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : k ≠ l)
    (eq : o.system.mark j = o.system.value i b + (o.system.value k c + o.system.value l e)) :
    False := by
  rcases Reservations.Selection.System.single_triple_slot hh q h1 h2 h3 eq with
    ⟨hi, hb⟩ | ⟨hk, hc⟩ | ⟨hl, he⟩
  · rw [hi, hb] at eq
    exact no_triple_paired_core o law hh q hp h3 (fun h => h1 (hi.trans h.symm))
      (fun h => h2 (hi.trans h.symm)) eq
  · rw [hk, hc] at eq
    exact no_triple_paired_core o law hh q hp h2 (fun h => h1 (h.trans hk.symm))
      (fun h => h3 (hk.trans h.symm)) (by rw [eq]; abel)
  · rw [hl, he] at eq
    exact no_triple_paired_core o law hh q hp h1 (fun h => h2 (h.trans hl.symm))
      (fun h => h3 (h.trans hl.symm)) (by rw [eq]; abel)

/-- At a paired child the requirement is its largest pair share. -/
theorem requirementS_paired (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.PairShares) {j : Owners B s} (q : o.system.SinglePair j)
    (hp : o.system.pairedChild j) (x : Reservations.Selection.Mask (J → F))
    (s' : Owners B s → Bool) :
    Reservations.Selection.System.requirementS S j x s' =
      Reservations.Selection.System.pairShare S j x s' := by
  have h1 : ¬ o.system.SingleEvent x s' j := by
    rintro ⟨-, i, b, a, ha, ns, eq, -⟩
    exact no_single_paired o law reg hh q hp ha ns eq
  have h2 : ¬ o.system.TripleEvent x s' j := by
    rintro ⟨-, i, k, l, b, c, e, h1, h2, h3, eq, -⟩
    exact no_triple_paired o law hh q hp h1 h2 h3 eq
  have hr := Reservations.Selection.System.pairShare_range S j x s'
  simp only [Reservations.Selection.System.requirementS, Reservations.Selection.ind, h1, h2,
    ↓reduceIte, zero_div]
  rw [max_eq_right (le_max_of_le_right hr.1), max_eq_right hr.1]

/-- Protection at layout 200 reduces to the pair shares of the paired children. -/
theorem twoProtected_of_pairs (law : o.ChildLaw) {reg : o.system.Regular}
    {hh : o.system.Distinct} {Z : o.system.Family}
    (c : Reservations.Selection.System.CanonicalData reg hh Z)
    (two : ∀ j (q : o.system.SinglePair j), Z j = .single q → o.system.pairedChild j → ∀ x s',
      0 < Reservations.Selection.System.pairShare (c.S.dropDouble reg hh) j x s' →
      (Z j).protectedAt x s') : c.TwoProtected := by
  intro j q hz hp x s' hpos
  rw [requirementS_paired o law reg hh _ q hp x s'] at hpos
  exact two j q hz hp x s' hpos

end Order
end Reservations.Cover.CycleTree

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I K E : Type} [Fintype I] {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

/-- **`Allocations` from canonical data with the child law**: what remains is the data, the mean
bounds, and protection where a paired child (layout 200) holds a positive pair share. -/
theorem allocations_of_canonical_law
    (h : ∀ (reg : o.system.Regular) (hh : o.system.Distinct), o.ChildLaw →
      ∃ (Z : o.system.Family) (c : CanonicalData reg hh Z), MeanBounds c.plan ∧
        ∀ j (q : o.system.SinglePair j), Z j = .single q → o.system.pairedChild j → ∀ x s',
          0 < pairShare (c.S.dropDouble reg hh) j x s' → (Z j).protectedAt x s') :
    A.Allocations o := by
  intro reg hh law _ _
  obtain ⟨Z, c, m, two⟩ := h reg hh law
  have ce := c.cover_early (Order.twoProtected_of_pairs o law c two)
  exact localAllocation_of_plan c.plan m ce.2 hh reg ce.1

end Reservations.Cover.CycleTree.Physical
