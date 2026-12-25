import Reservations.Rounded

/-!
# From the candidate list and a sampled tree to the full exterior score

Members of the input list have already passed the structural candidate
tests. The additional proposal tests are applied to the sample, including
the total crossing cutoff and the two independent root copies. Merge
ownership is defined by the smallest containing region.
-/
noncomputable section
namespace Reservations.Exterior
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1200000

namespace Exchange
variable {n : ℕ} {D : Finset (Shore n)} {P Q U : Shore n}

def mergeLabels (D : Finset (Shore n)) (P : Shore n) :=
  (internalEdges P).filter fun e => ∀ Q ∈ D, Q ⊂ P → e ∉ internalEdges Q

def intervalLabels (c : Vec n) (s ρ : ℝ) :=
  univ.filter fun e => s ≤ c e ∧ c e < (1+ρ)*s

theorem merge_owns (sides : ∀ Q ∈ D, Q ⊂ P → Q ⊆ U ∨ Disjoint Q U) :
    inner P U ⊆ mergeLabels D P := by
  intro e he
  obtain ⟨hc,hi⟩ := mem_inter.mp he
  exact mem_filter.mpr ⟨hi,fun Q hq hlt hint => side_no_cross (sides Q hq hlt) hint hc⟩

def Nested (D : Finset (Shore n)) :=
  ∀ P ∈ D, ∀ Q ∈ D, P ≠ Q → Disjoint P Q ∨ P ⊂ Q ∨ Q ⊂ P

theorem merge_disjoint (nested : Nested D) (hp : P ∈ D) (hq : Q ∈ D) (ne : P ≠ Q) :
    Disjoint (mergeLabels D P) (mergeLabels D Q) := by
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  obtain ⟨h3,h4⟩ := mem_filter.mp hf
  rcases nested P hp Q hq ne with hd|lt|lt
  · exact disjoint_left.mp (disjoint_internalEdges hd) h1 h3
  · exact h4 P hp lt h1
  · exact h2 Q hq lt h3

theorem merge_exists (top : univ ∈ D) {e : Label n} (he : ¬e.IsDiag) :
    ∃ P ∈ D, e ∈ mergeLabels D P := by
  let F := D.filter fun Q => e ∈ internalEdges Q
  have hf : F.Nonempty :=
    ⟨univ,mem_filter.mpr ⟨top,mem_internalEdges.mpr ⟨he,fun _ _ => mem_univ _⟩⟩⟩
  obtain ⟨P,hp,hm⟩ := exists_min_image F Finset.card hf
  obtain ⟨hd,hi⟩ := mem_filter.mp hp
  refine ⟨P,hd,mem_filter.mpr ⟨hi,fun Q hq lt hi => ?_⟩⟩
  exact (not_lt_of_ge (hm Q (mem_filter.mpr ⟨hq,hi⟩))) (card_lt_card lt)

end Exchange
namespace Trees
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore (n+1)} {lam : ℝ}

/-- The list is allowed to omit children, as happens after pair removal.
All stable tests on prices, component connectivity and exterior masses
are part of the existing Candidate record. -/
structure RegionList (c x : Vec (n+1)) (D : Finset (Shore (n+1))) where
  nested : Nested D
  top : univ ∈ D
  children : Shore (n+1) → Finset (Shore (n+1))
  siblings : ∀ P ∈ D, ∀ U ∈ children P, ∀ V ∈ children P, U ≠ V → Disjoint U V
  sides : ∀ P ∈ D, ∀ U ∈ children P, ∀ Q ∈ D, Q ⊂ P → Q ⊆ U ∨ Disjoint Q U
  price : Shore (n+1) → ℝ
  ρ : ℝ
  checked : ∀ P ∈ D, ∀ U ∈ children P, ∃ d : Candidate c x,
    P = d.P.image Fin.castSucc ∧ U = d.U.image Fin.castSucc ∧ price P = d.s ∧ ρ = d.ρ

namespace RegionList
variable (L : RegionList c x D) (T : Sample n) (i j : RootLabel n)

def proposals (P : Shore (n+1)) :=
  (L.children P).filter fun U =>
    InducesTreeOn P (firstAttachment T i) ∧
      Exchange.count (sampled T i j) (cutEdges P) ≤ 21 ∧
      Exchange.count (sampled T i j) (outer P U) = 1

theorem child_sub (hp : P ∈ D) (hu : U ∈ L.children P) : U ⊆ P := by
  obtain ⟨d,rfl,rfl,_,_⟩ := L.checked P hp U hu
  exact image_subset_image d.sub

theorem sites : Sites (sampled T i j) (firstAttachment T i) D (L.proposals T i j) := by
  refine ⟨fun _ hp _ hu => L.child_sub hp (mem_filter.mp hu).1,
    fun _ _ _ hu => (mem_filter.mp hu).2.1,fun _ _ _ hu => (mem_filter.mp hu).2.2.2,?_⟩
  intro P hp Q hq ne U hu V hv
  rcases L.nested P hp Q hq ne with hd | lt | lt
  · exact .inl hd
  · exact .inr (.inr ⟨lt,L.sides Q hq V (mem_filter.mp hv).1 P hp lt⟩)
  · exact .inr (.inl ⟨lt,L.sides P hp U (mem_filter.mp hu).1 Q hq lt⟩)

theorem candidate_panel (hp : P ∈ D) (hu : U ∈ L.proposals T i j P) :
    Nonempty (Panel (sampled T i j) (firstAttachment T i) P U c (L.price P) L.ρ
      (deficit (firstAttachment T i) (P \ U))) ∧
      0 ≤ L.price P ∧ 0 ≤ L.ρ ∧ 0 ≤ Panel.weight x P U := by
  obtain ⟨hm,ht,_⟩ := mem_filter.mp hu
  obtain ⟨d,rfl,rfl,hs,hr⟩ := L.checked P hp U hm
  have hi : InducesTreeOn d.P T.val := by
    rw [inducesTreeOn_iff_card (attached_tree T i),attached_count,
      card_image_of_injective _ (Fin.castSucc_injective n)] at ht
    exact (inducesTreeOn_iff_card (mem_treeFamily.mp T.property) _).mpr ht
  rw [hs,hr,← image_sdiff _ _ (Fin.castSucc_injective n),attached_deficit]
  exact ⟨d.panel_exists T i j hi,d.base,d.extra,sub_nonneg.mpr d.exterior⟩

def interval (P : Shore (n+1)) := intervalLabels c (L.price P) L.ρ

def make (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam) :
    Proposals (sampled T i j) (firstAttachment T i) D (L.proposals T i j) c x hx lam hl where
  sites := L.sites T i j
  siblings := fun P hp U hu V hv =>
    L.siblings P hp U (mem_filter.mp hu).1 V (mem_filter.mp hv).1
  merge := mergeLabels D
  interval := L.interval
  own := fun P hp U hu => merge_owns (L.sides P hp U (mem_filter.mp hu).1)
  entry := fun P hp _ hu =>
    let h := L.candidate_panel T i j hp hu
    h.1.some.toLottery hx hl (L.interval P) h.2.1 h.2.2.1 h.2.2.2
  law := by intros; rfl

def saving (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam) (δ : ℝ)
    (T : Sample n) (i j : RootLabel n) :=
  (L.make T i j hx hl).score δ

theorem sample_tour (hn : 2 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    TourAt c (sampleCost c T i j + lpCost c x / 2 - L.saving hx hl δ T i j) := by
  rw [← sampled_cost]
  exact (L.make T i j hx hl).tour hd hd' (by omega) hc
    (sampled_connected T i j) (sampled_loopless T i j)

theorem mean_tour (hn : 2 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (μ : TreeDist n (internal x)) :
    TourAt c (3/2 * lpCost c x - splitMean hx (asLaw μ) (L.saving hx hl δ)) :=
  tour_from_sample_score hx μ _ (fun T i j => L.sample_tour T i j hn hc hx hl hd hd')

end RegionList
end Trees
end Reservations.Exterior
