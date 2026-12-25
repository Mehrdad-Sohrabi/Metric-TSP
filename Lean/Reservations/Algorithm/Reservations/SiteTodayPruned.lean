import Reservations.SiteTodayBypass
/-!
# The physical plan after all direct block omissions (§11)

There is no additional connectivity hypothesis. First preserve lower
bands by least failed edge. Then run the ordinary-stage induction
inside each band, including prefixes needed by unrepresented steps.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {a : Label n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
  (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "ℨ" => slots f W

def retained := ((ℱ).edited Y).toFinset.filter (fun a => ¬assigned f W a ∧ ¬discard J A h a)

local notation "ℵ" => Finset.val (retained J A hh hc hT f Y W)
local notation "ℳ" => initial J A hh hc hT Y (ℵ)
local notation "𝒟" => template J A hh hc hT σ f (ℨ) (ℳ)

theorem retained_main (v : Valid (ℱ) Y) (ha : a ∈ (ℱ).edited Y) (off : ¬discard J A h a) :
    a ∈ (ℳ) ∨ assigned f W a := by
  by_cases la : localLow (ℱ) a
  · exact .inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inl (Multiset.mem_filter.mpr ⟨ha,la⟩)))))
  by_cases out : assigned f W a
  · exact .inr out
  have kept : a ∈ (ℵ) := mem_val.mpr (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha,out,off⟩)
  exact .inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
    (Multiset.mem_filter.mpr ⟨kept,v.loopless hT ha,la,fun h => off (skip_possible h)⟩)))))

theorem retained_full (v : Valid (ℱ) Y) (ha : a ∈ (ℱ).edited Y)
    (off : ¬discard J A h a) : a ∈ (𝒟).full := by
  rcases retained_main J A hh hc hT f Y W v ha off with core|⟨i,pair|link⟩
  · exact Multiset.mem_add.mpr (.inl core)
  · exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,pair⟩))))))
  exact Multiset.mem_add.mpr (.inr
    (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,link⟩))))

theorem retained_before (v : Valid (ℱ) Y) (strict : StrictMono f) (i : Fin m)
    (ha : a ∈ (ℱ).edited Y) (off : ¬discard J A h a) (pre : a ∈ L.pre (f i)) :
    a ∈ beforeOrd J A hh hc hT σ f (ℨ) (ℳ) i := by
  rcases retained_main J A hh hc hT f Y W v ha off with core|⟨l,pair|link⟩
  · exact Multiset.mem_add.mpr (.inl
      (Multiset.mem_filter.mpr ⟨core,d.band_lt.mpr (mem_filter.mp (L.pre_upper pre)).2⟩))
  · have lt := strict.lt_iff_lt.mp (L.index_pre pre (pair ▸ (W.mate (f l)).1))
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_Iio.mpr lt,pair⟩))))))
  have lt := strict.lt_iff_lt.mp (L.index_pre pre (link ▸ (W.second (f l)).1))
  exact Multiset.mem_add.mpr (.inr
    (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_Iio.mpr lt,link⟩))))

theorem pruned_preserves (v : Valid (ℱ) Y) : Preserved d (𝒟).full := by
  apply preserve_all hT
  · intro a mem zero
    obtain ⟨old,_⟩ := zero_untouched J A hh hc hT Y v mem zero
    apply retained_full J A hh hc hT σ f Y W v old
    rintro ⟨i,bad⟩
    exact (zero.trans_lt (d.positive _)).not_ge (d.band_eq.mp (L.stage_spec bad.1).1.1).1
  intro j l lt low u w mem band
  have Q := available_below J A hh hc hT σ f (ℨ) Y (ℵ) v lt low
  refine Q.after_omissions W (L.stage s(u,w)) ?_ u w mem band le_rfl
  intro e _ kept same _ off
  exact Multiset.mem_filter.mpr ⟨retained_full J A hh hc hT σ f Y W v kept off,
    same.trans_lt (d.strict_price lt)⟩

theorem pruned_classes (v : Valid (ℱ) Y) (strict : StrictMono f) :
    classes J A hh hc hT σ f (ℨ) Y (ℵ) := by
  intro i
  have live := pruned_preserves J A hh hc hT σ f Y W v
  have Q := available_before J A hh hc hT σ f (ℨ) Y (ℵ) v strict live i
  refine ordinary_pre J A hh hc hT σ f (ℨ) Y (ℵ) v strict live i ?_
  intro u w mem _ _ pre
  rcases (mem_filter.mp pre).2 with low|⟨same,st⟩
  · exact Q.low u w (d.band_lt.mp low)
  refine Q.after_omissions W (f i).val ?_ u w mem same st
  intro e ht kept lev st off
  exact retained_before J A hh hc hT σ f Y W v strict i kept off
    (mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree ht,.inr ⟨lev,st⟩⟩)

def directChoice : Choice L (original J A hh) :=
  ⟨slots (original J A hh) W,retained J A hh hc hT (original J A hh) Y W⟩

theorem direct_feasible (v : Valid (ℱ) Y) :
    feasible J A hh hc hT Y (directChoice J A hh hc hT Y W) := by
  let s := sequence J A hh hc hT
  let g := original J A hh
  let b := retained J A hh hc hT g Y W
  exact physical J A hh hc hT s g (slots g W) Y b.val (sorted J A hh hc hT)
    (original_strict J A hh) (original_off J A hh) v
    (pruned_preserves J A hh hc hT s g Y W v)
    (pruned_classes J A hh hc hT s g Y W v (original_strict J A hh))

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.direct_feasible
#print axioms Reservations.Assembly.Discount.Cutoff.pruned_preserves
