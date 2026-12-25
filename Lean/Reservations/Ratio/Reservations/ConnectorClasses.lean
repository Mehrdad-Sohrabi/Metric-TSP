import Reservations.SiteLimits

/-!
# The class argument for several connectors, in Lean form

For a family of `k` connectors, `CausalAt` asks that the parities seen at connector `i`
(without its own kept link) depend only on the choices at connectors before `i`.
`causalAt_of_product` reduces this to three local conditions when the exterior has product
form, that is when the start and the kept links of a choice vector are a common base plus
one part per connector, depending only on that connector's own choice:

* `later` — the parts of later connectors do not change the counts at earlier members.
  This is the content of the paper's class argument (Draft lines 5348–5363). It holds,
  for instance, when the parts of a later connector lie inside its own region and avoid the
  members of earlier connectors.
* `own` — a connector's own part, without its kept link, does not change the counts at its
  members. For the site connector this is `farU`, `farW` (the displaced edge misses both
  members).
* `stable` — the reserved choices of the ordinary removals have choice-independent counts at
  earlier members.

`stable` is the delicate one. `Family.K a` is defined by `Classical.choose` from
`choose_pairs` on the whole core of plan `a`, so in general nothing ties `K a` to `K b` when
the cores differ. It holds trivially when no ordinary pair link crosses a connector member
(the `ordinary` field of `SiteConnector`). Otherwise the ordinary choices have to be fixed
causally (the paper's "fixed ties"), which needs a family with `K` given as data.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Connectors.Family
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m k : ℕ}

/-- Crossings of a fixed set, as an additive map. -/
def crossingsHom (X : Finset (Fin n)) : Edges n →+ ℕ where
  toFun := crossings X
  map_zero' := by simp [crossings]
  map_add' := crossings_add X

theorem crossings_sum {ι : Type*} (X : Finset (Fin n)) (s : Finset ι) (f : ι → Edges n) :
    crossings X (∑ l ∈ s, f l) = ∑ l ∈ s, crossings X (f l) :=
  map_sum (crossingsHom X) f s

theorem crossings_single_ite (X : Finset (Fin n)) (e : Label n) :
    crossings X {e} = if e ∈ cutEdges X then 1 else 0 := by
  unfold crossings
  rw [Multiset.filter_singleton]
  split_ifs <;> simp

/-- **The class argument, reduced.** -/
theorem causalAt_of_product (F : Family n m k) (B : Edges n) (Δ : Fin k → Action → Edges n)
    (fixedOf : Fin k → Action → Label n)
    (hform : ∀ a, (F.orders a).start + copies univ (F.orders a).fixed = B + ∑ l, Δ l (a l))
    (hfix : ∀ a i, (F.orders a).fixed i = fixedOf i (a i))
    (later : ∀ i l, i < l → ∀ s s', ∀ X, (X = F.U i ∨ X = F.V i) →
      crossings X (Δ l s) = crossings X (Δ l s'))
    (own : ∀ i s s', ∀ X, (X = F.U i ∨ X = F.V i) →
      (crossings X (Δ i s) : ℤ) - (if fixedOf i s ∈ cutEdges X then 1 else 0) =
        (crossings X (Δ i s') : ℤ) - (if fixedOf i s' ∈ cutEdges X then 1 else 0))
    (stable : ∀ (a b : Fin k → Action) i, (∀ j, j < i → a j = b j) → ∀ X,
      (X = F.U i ∨ X = F.V i) → crossings X (copies univ (F.K a)) = crossings X (copies univ (F.K b))) :
    F.CausalAt := by
  apply causalAt_of_local
  intro a b i hab
  -- the counts seen at `i`, as integers
  have key : ∀ (a : Fin k → Action) X, (crossings X (F.outsideAt a i) : ℤ) =
      crossings X B + (∑ l, (crossings X (Δ l (a l)) : ℤ)) + crossings X (copies univ (F.K a)) -
        (if fixedOf i (a i) ∈ cutEdges X then 1 else 0) := by
    intro a X
    have h1 := F.outside_split a i
    have h2 : F.outside a = B + (∑ l, Δ l (a l)) + copies univ (F.K a) := by
      unfold outside exterior
      rw [hform a]
    rw [h2] at h1
    have h3 := congrArg (crossings X) h1
    simp only [crossings_add,crossings_single_ite,crossings_sum] at h3
    rw [hfix a i] at h3
    split_ifs at h3 ⊢ <;> linarith
  have comp : ∀ X, (X = F.U i ∨ X = F.V i) →
      crossings X (F.outsideAt a i) = crossings X (F.outsideAt b i) := by
    intro X hX
    have ka := key a X
    have kb := key b X
    have hK := stable a b i hab X hX
    -- split the sums at `i`
    have split : ∀ (c : Fin k → Action),
        (∑ l, (crossings X (Δ l (c l)) : ℤ)) =
          (∑ l ∈ univ.filter (· < i), (crossings X (Δ l (c l)) : ℤ)) +
          (crossings X (Δ i (c i)) : ℤ) +
          (∑ l ∈ univ.filter (i < ·), (crossings X (Δ l (c l)) : ℤ)) := by
      intro c
      have hu : (univ : Finset (Fin k)) =
          univ.filter (· < i) ∪ ({i} ∪ univ.filter (i < ·)) := by
        ext l
        simp only [mem_univ,mem_union,mem_filter,true_and,mem_singleton,true_iff]
        rcases lt_trichotomy l i with h|h|h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      have d1 : Disjoint (univ.filter (· < i)) ({i} ∪ univ.filter (i < ·)) := by
        rw [disjoint_left]
        intro l hl hl'
        have hl1 := (mem_filter.mp hl).2
        rcases mem_union.mp hl' with h|h
        · rw [mem_singleton.mp h] at hl1
          exact lt_irrefl _ hl1
        · exact lt_asymm hl1 (mem_filter.mp h).2
      have d2 : Disjoint ({i} : Finset (Fin k)) (univ.filter (i < ·)) := by
        rw [disjoint_left]
        intro l hl hl'
        rw [mem_singleton.mp hl] at hl'
        exact lt_irrefl _ (mem_filter.mp hl').2
      conv_lhs => rw [hu,sum_union d1,sum_union d2,sum_singleton]
      ring
    have before : (∑ l ∈ univ.filter (· < i), (crossings X (Δ l (a l)) : ℤ)) =
        ∑ l ∈ univ.filter (· < i), (crossings X (Δ l (b l)) : ℤ) := by
      refine sum_congr rfl fun l hl => ?_
      rw [hab l (mem_filter.mp hl).2]
    have after : (∑ l ∈ univ.filter (i < ·), (crossings X (Δ l (a l)) : ℤ)) =
        ∑ l ∈ univ.filter (i < ·), (crossings X (Δ l (b l)) : ℤ) := by
      refine sum_congr rfl fun l hl => ?_
      rw [later i l (mem_filter.mp hl).2 (a l) (b l) X hX]
    have hown := own i (a i) (b i) X hX
    rw [split a] at ka
    rw [split b] at kb
    have : (crossings X (F.outsideAt a i) : ℤ) = crossings X (F.outsideAt b i) := by
      rw [ka,kb,before,after,hK]
      linarith
    exact_mod_cast this
  exact ⟨comp _ (.inl rfl),comp _ (.inr rfl)⟩

end Reservations.Incidence.Plan.Attachments.Connectors.Family
