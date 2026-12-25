import Reservations.SpokeAdvanceEarlyMass

/-! Consolidate all the sites with a common prefix component before
charging its excess. The excess is counted only once. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

theorem one_level (hu : Band d j t) (hv : Band d k t) : j = k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · exact (hv.1.not_ge (hu.2.trans (d.monotone (by omega)))).elim
  · exact eq
  exact (hu.1.not_ge (hv.2.trans (d.monotone (by omega)))).elim

theorem rent (hT : Bands.Greedy L.priorityKey T) (w : Band d j t)
    (z : Located L j t K) :
    Grid.excess x K / 2 ≤
      (((L.reachedTree T t K).filter (fun e => c e < t)).card : ℝ) -
        ∑ e ∈ insideLow c t K, x e := by
  have hK : K ∈ L.reached T t K := by
    obtain ⟨a,ha⟩ := z.nonempty
    exact mem_image.mpr ⟨a,ha,z.span hT w ha⟩
  have eq : (L.reachedTree T t K).filter (fun e => c e < t) = L.reachedTree T t K :=
    filter_true_of_mem fun _ he => (mem_filter.mp (mem_filter.mp
      (mem_inter.mp (mem_inter.mp he).1).2).1).2
  have cnt : ((L.reachedTree T t K).card : ℝ) + 1 = K.card := by
    exact_mod_cast reached_card hT hK
  rw [eq,Grid.excess,ite_eq_right (z.proper w)]
  have le := mass_sub hx (show insideLow c t K ⊆ insideEdges K from filter_subset _ _)
  rw [sum_insideEdges_eq hx K] at le
  linarith only [le,cnt]

theorem prefix_all (hT : Bands.Greedy L.priorityKey T) (w : Band d j t)
    {A : Finset (Piece n)} (loc : ∀ K ∈ A, Located L j t K) :
    L.PrefixPieces T t A (L.reachedTree T t) := by
  have free : ∀ i ∈ L.active t, Disjoint (L.U i ∪ L.V i) (A.biUnion id) := by
    intro i hi
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨K,hK,hv⟩ := mem_biUnion.mp hb
    exact disjoint_left.mp ((loc K hK).free w hi) ha hv
  have eq : L.reached T t (A.biUnion id) = A := by
    ext K
    constructor
    · intro hK
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hK
      obtain ⟨U,hu,hv⟩ := mem_biUnion.mp ha
      rw [(loc U hu).span hT w hv]
      exact hu
    intro hK
    obtain ⟨a,ha⟩ := (loc K hK).nonempty
    exact mem_image.mpr ⟨a,mem_biUnion.mpr ⟨K,hK,ha⟩,(loc K hK).span hT w ha⟩
  have p := reached_prefix hT w.pos _ free
  rwa [eq] at p

theorem together_rent (hT : Bands.Greedy L.priorityKey T) (w : during d j t)
    (hs : ∀ i ∈ S, (L.site i).level = j ∧ Together L i) :
    ∃ B O, L.PrefixPieces T t B O ∧
      L.clearPrice t / 2 + (∑ i ∈ S, gap L i)/2 ≤ prefixRent c x t B O := by
  have choose (i : Fin L.m) : ∃ K, i ∈ S → Charged L j t i K := by
    by_cases hi : i ∈ S
    · obtain ⟨K,hk⟩ := cluster w (hs i hi).1 (hs i hi).2
      exact ⟨K,fun _ => hk⟩
    exact ⟨∅,fun h => (hi h).elim⟩
  let F (i : Fin L.m) := (choose i).choose
  have hF (i) (hi : i ∈ S) : Charged L j t i (F i) := (choose i).choose_spec hi
  have loc : ∀ K ∈ S.image F, Located L j t K := by
    intro K hK
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hK
    exact (hF i hi).1
  refine Persistence.clear_plus hT w.band.pos (prefix_all hT w.band loc) ?_ ?_
  · rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image F) (g := F)
      (fun i hi => mem_image_of_mem F hi),sum_div]
    refine sum_le_sum fun K hK => ?_
    refine le_trans (div_le_div_of_nonneg_right (gap_cut w.band (loc _ hK) ?_)
        (by norm_num)) (rent hT w.band (loc _ hK))
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨(hs i h₁).1,h₂ ▸ hF i h₁⟩
  intro C hC K hK
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hK
  exact (hF i hi).2.2 C hC

end Reservations.Assembly.Discount.Cutoff.Early
#print axioms Reservations.Assembly.Discount.Cutoff.Early.together_rent
