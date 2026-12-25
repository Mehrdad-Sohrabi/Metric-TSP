import Reservations.CloudJointTimed

/-!
# Order at a band boundary

A connector switched on is restored at the *start of its band*. An
inactive one is restored at the position of its original pair. This
keeps the lower bands intact before testing a higher active connector.
-/
noncomputable section
namespace Reservations.Incidence.Plan.SiteData
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1100000
variable {n M m k : ℕ} {P : Plan n M} (D : SiteData P m k)
    (lev : Fin M → ℕ) (a : Fin k → Action)

def firstSlot {M : ℕ} (lev : Fin M → ℕ) (i : Fin M) := lev i * (M + M) + i.val
def rowSlot {M : ℕ} (lev : Fin M → ℕ) (i : Fin M) := firstSlot lev i + M

theorem first_strict (mon : Monotone lev) : StrictMono (firstSlot lev) := by
  intro i j h
  unfold firstSlot
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (mon h.le)) h

theorem row_strict (mon : Monotone lev) : StrictMono (rowSlot lev) :=
  fun _ _ h => Nat.add_lt_add_right (first_strict lev mon h) _

theorem row_before {i j : Fin M} (h : lev i < lev j) : rowSlot lev i < firstSlot lev j := by
  have x := Nat.mul_le_mul_right (M + M) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at x
  unfold rowSlot firstSlot
  omega

theorem first_before {i j : Fin M} (h : lev i ≤ lev j) : firstSlot lev i < rowSlot lev j := by
  have x := Nat.mul_le_mul_right (M + M) h
  unfold rowSlot firstSlot
  omega

def ticket (l : Fin k) :=
  if a l = .on then firstSlot lev (D.site l) else rowSlot lev (D.site l)

def place (l : Fin k) :=
  (univ.filter fun j => rowSlot lev (D.ord j) < D.ticket lev a l).card

theorem place_iff (mon : Monotone lev) (j : Fin m) (l : Fin k) :
    j.val < D.place lev a l ↔ rowSlot lev (D.ord j) < D.ticket lev a l := by
  let S := univ.filter fun j => rowSlot lev (D.ord j) < D.ticket lev a l
  have hs := (row_strict lev mon).comp D.mono
  change j.val < S.card ↔ _
  constructor
  · intro h
    by_contra hn
    have sub : S ⊆ Iio j := by
      intro j' hj'
      refine mem_Iio.mpr ?_
      by_contra! hge
      exact hn ((hs.monotone hge).trans_lt (mem_filter.mp hj').2)
    have bound := card_le_card sub
    rw [Fin.card_Iio] at bound
    exact h.not_ge bound
  · intro h
    have sub : Iic j ⊆ S := fun j' hj' => mem_filter.mpr
      ⟨mem_univ _, (hs.monotone (mem_Iic.mp hj')).trans_lt h⟩
    have bound := card_le_card sub
    rw [Fin.card_Iic] at bound
    exact bound

theorem ticket_ne (mon : Monotone lev) (j : Fin m) (l : Fin k) :
    D.ticket lev a l ≠ rowSlot lev (D.ord j) := by
  unfold ticket
  split
  · rcases le_or_gt (lev (D.site l)) (lev (D.ord j)) with h|h
    · exact (first_before lev h).ne
    exact (row_before lev h).ne'
  · exact fun h => D.apart j l ((row_strict lev mon).injective h.symm)

theorem ranked {i l : Fin k} (h : D.ticket lev a i < D.ticket lev a l) :
    i ∈ rankedBefore (D.place lev a) (D.ticket lev a) l := by
  have le : D.place lev a i ≤ D.place lev a l := by
    refine card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact ((mem_filter.mp hj).2).trans h
  exact mem_filter.mpr ⟨mem_univ _,
    Prod.Lex.toLex_strictMono (Prod.mk_lt_mk_of_le_of_lt le h)⟩

/-- The graph when testing an ordinary pair. -/
def atRow (j : Fin m) : Edges n :=
  D.core a + copies (univ.filter fun l : Fin k => D.place lev a l ≤ j.val)
    (fun l => D.reserved l (a l)) +
    copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i))

/-- The graph when testing a connector. -/
abbrev atSite (l : Fin k) := D.timedRest (D.place lev) (D.ticket lev) a l

/-- The actual restorations present before the clock reaches b. -/
structure Entered (G : Edges n) (b : ℕ) : Prop where
  core : ∀ {f}, f ∈ D.core a → f ∈ G
  link : ∀ l, D.ticket lev a l < b → D.reserved l (a l) ∈ G
  ordinary : ∀ j, rowSlot lev (D.ord j) < b → P.a (D.ord j) ∈ G ∧ P.b (D.ord j) ∈ G

theorem entered_row (mon : Monotone lev) (j : Fin m) :
    D.Entered lev a (D.atRow lev a j) (rowSlot lev (D.ord j)) where
  core hf := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hf)))))
  link l h := by
    have p := le_of_not_gt (mt (D.place_iff lev a mon j l).mp h.not_gt)
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l, mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩))))))
  ordinary i h := by
    have lt := ((row_strict lev mon).comp D.mono).lt_iff_lt.mp h
    exact ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨i,mem_Iio.mpr lt,rfl⟩)))),
      Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_Iio.mpr lt,rfl⟩))⟩

theorem entered_site (mon : Monotone lev) (l : Fin k) :
    D.Entered lev a (D.atSite lev a l) (D.ticket lev a l) where
  core hf := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hf)))))
  link j h := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,D.ranked lev a h,rfl⟩))))))
  ordinary i h := by
    have lt := (D.place_iff lev a mon i l).mpr h
    exact ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩)))),
      Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩,rfl⟩))⟩

theorem entered_full (b : ℕ) : D.Entered lev a (D.product a) b where
  core := D.mem_product_core
  link l _ := D.reserved_mem_product a l
  ordinary j _ := ⟨D.ordinaryA_mem_product a j,D.ordinaryB_mem_product a j⟩

end Reservations.Incidence.Plan.SiteData
