import Reservations.MergeMass

/-!
# The combined exterior score of a fixed sample

All proposals are fixed by the sample. Their scores are measured in
original cost units. The right hand side is the convex combination of
the nine-position maximum and seven-position initial potential, with
the half-LP parity correction added once.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D : Finset (Shore n)} {C : Shore n → Finset (Shore n)}
    {P U : Shore n} {lam : ℝ}

structure Proposals (G : Edges n) (W : Finset (Label n)) (D : Finset (Shore n))
    (C : Shore n → Finset (Shore n)) (c x : Vec n) (hx : x ∈ subtourLP n)
    (lam : ℝ) (hl : 0 ≤ lam) where
  sites : Sites G W D C
  siblings : ∀ Q ∈ D, ∀ U ∈ C Q, ∀ V ∈ C Q, U ≠ V → Disjoint U V
  merge : Shore n → Finset (Label n)
  interval : Shore n → Finset (Label n)
  own : ∀ P ∈ D, ∀ U ∈ C P, inner P U ⊆ merge P
  entry : ∀ P ∈ D, ∀ U ∈ C P, Lottery G W P U c x
  law : ∀ P hp U hu, (entry P hp U hu).draw = alternateLaw (interval P) hx hl P U

namespace Proposals
variable {hx : x ∈ subtourLP n} {hl : 0 ≤ lam}
    (d : Proposals G W D C c x hx lam hl)

def valueA (P U : Shore n) :=
  if h : P ∈ D ∧ U ∈ C P then (d.entry P h.1 U h.2).A else 0
def valueB (P U : Shore n) :=
  if h : P ∈ D ∧ U ∈ C P then (d.entry P h.1 U h.2).B else 0
def value9 (P U : Shore n) :=
  if h : P ∈ D ∧ U ∈ C P then (d.entry P h.1 U h.2).nine else 0

def max9 (P : Shore n) :=
  (insert (0:ℝ) ((C P).image (d.value9 P))).max' (insert_nonempty _ _)

def initial := hierarchyPotential x lam d.merge C d.valueA d.valueB

def P7 := d.initial.total C D 0 / 7

def P9 := (∑ P ∈ D, d.max9 P) / 9

def score (δ : ℝ) := (1-δ)*d.P9 + δ*d.P7

theorem max9_bound (P : Shore n) (hp : P ∈ D) :
    Earnable9 G W P (C P) c x (d.max9 P) := by
  have hm : d.max9 P ∈ insert (0:ℝ) ((C P).image (d.value9 P)) := max'_mem _ _
  rcases mem_insert.mp hm with hz|hm
  · exact .inl hz.le
  obtain ⟨U,hu,he⟩ := mem_image.mp hm
  refine .inr ⟨U,hu,(d.entry P hp U hu).toBid,?_⟩
  rw [← he]
  simp [value9,hp,hu]

theorem matched : d.initial.Matches G W D C c x := by
  refine ⟨d.siblings,?_,?_,?_⟩
  · intro Q hq U hu
    apply Potential.canonical_measured
    · change 0 ≤ d.valueA Q U
      simpa [valueA,hq,hu] using (d.entry Q hq U hu).A_nonneg
    · exact mem_union.mpr (.inl (mem_image_of_mem _ hu))
  · intro Q hq U hu
    apply Potential.canonical_measured
    · change 0 ≤ d.valueB Q U
      simpa [valueB,hq,hu] using (d.entry Q hq U hu).B_nonneg
    · exact mem_union.mpr (.inr (mem_image_of_mem _ hu))
  · intro P hp U hu
    refine ⟨d.entry P hp U hu,?_,?_,?_⟩
    · change d.valueA P U ≤ _
      simp [valueA,hp,hu]
    · change d.valueB P U ≤ _
      simp [valueB,hp,hu]
    · intro Q hq _ _ Y hy
      rw [d.law]
      exact intensity_risk d.sites hx hl d.merge hp hu (d.own P hp U hu) hq hy (d.interval P)

theorem tour {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hn : 3 ≤ n) (hc : IsMetric c)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hlp : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 - d.score δ) :=
  d.initial.combined d.sites d.matched d.max9 d.max9_bound hd hd' hn hc hx hg hlp

end Proposals
end Reservations.Exterior.Exchange
