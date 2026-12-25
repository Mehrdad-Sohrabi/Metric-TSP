import Reservations.SiteTodayRecovery
/-!
# Existence of an ordinary completion prior to optional omissions (§11)

Keep the original principal orientations at all unrepresented sites.
Separate their two ordinary links from the fixed part, retain the
internal edits, and replace cheap contacts by the actual Kruskal forest.
The resulting multigraph is a valid completion. Its exact additional
price is recorded, without claiming the omission discount yet.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2900000
set_option maxRecDepth 10000
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {a : Label n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
  (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "ℱ" => family J A hh hc hT

def assigned (f : Fin m → Fin L.m) (W : Realized L T) (a : Label n) : Prop :=
  ∃ i, W.plan.a (f i) = a ∨ W.plan.b (f i) = a

def keepAll := (((ℱ).edited Y).toFinset.filter (fun a => ¬assigned f W a)).val
def slots (i : Fin m) := Slot.original W (f i)

local notation "ℨ" => slots f W
local notation "ℵ" => keepAll J A hh hc hT f Y W
local notation "ℳ" => initial J A hh hc hT Y (ℵ)
local notation "𝒟" => template J A hh hc hT σ f (ℨ) (ℳ)

theorem alternatives (v : Valid (ℱ) Y) (ha : a ∈ (ℱ).edited Y)
    (off : ¬potential J A h a) : a ∈ (ℳ) ∨ assigned f W a := by
  by_cases la : localLow (ℱ) a
  · exact .inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inl (Multiset.mem_filter.mpr ⟨ha,la⟩)))))
  by_cases out : assigned f W a
  · exact .inr out
  have kept : a ∈ (ℵ) := mem_val.mpr (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha,out⟩)
  exact .inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
    (Multiset.mem_filter.mpr ⟨kept,v.loopless hT ha,la,off⟩)))))

theorem kept_full (v : Valid (ℱ) Y) (ha : a ∈ (ℱ).edited Y)
    (off : ¬potential J A h a) : a ∈ (𝒟).full := by
  rcases alternatives J A hh hc hT f Y W v ha off with core|⟨i,pair|link⟩
  · exact Multiset.mem_add.mpr (.inl core)
  · exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,pair⟩))))))
  exact Multiset.mem_add.mpr (.inr
    (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,link⟩))))

theorem kept_before (v : Valid (ℱ) Y) (strict : StrictMono f) (i : Fin m)
    (ha : a ∈ (ℱ).edited Y) (off : ¬potential J A h a) (pre : a ∈ L.pre (f i)) :
    a ∈ beforeOrd J A hh hc hT σ f (ℨ) (ℳ) i := by
  rcases alternatives J A hh hc hT f Y W v ha off with core|⟨l,pair|link⟩
  · exact Multiset.mem_add.mpr (.inl
      (Multiset.mem_filter.mpr ⟨core,d.band_lt.mpr (mem_filter.mp (L.pre_upper pre)).2⟩))
  · have lt := strict.lt_iff_lt.mp (L.index_pre pre (pair ▸ (W.mate (f l)).1))
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_Iio.mpr lt,pair⟩))))))
  have lt := strict.lt_iff_lt.mp (L.index_pre pre (link ▸ (W.second (f l)).1))
  exact Multiset.mem_add.mpr (.inr
    (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_Iio.mpr lt,link⟩))))

theorem all_preserved (v : Valid (ℱ) Y) : Preserved d (𝒟).full := by
  apply preserve J A hh hc hT σ f (ℨ) Y (ℵ) v
  · intro a mem zero
    obtain ⟨old,off⟩ := zero_untouched J A hh hc hT Y v mem zero
    exact kept_full J A hh hc hT σ f Y W v old off
  intro j a b _ old off low
  exact reach_of_mem (Multiset.mem_filter.mpr
    ⟨kept_full J A hh hc hT σ f Y W v old off,d.band_lt.mpr low⟩)

theorem all_classes (v : Valid (ℱ) Y) (strict : StrictMono f) :
    classes J A hh hc hT σ f (ℨ) Y (ℵ) := by
  intro i
  exact ordinary_pre J A hh hc hT σ f (ℨ) Y (ℵ) v strict
    (all_preserved J A hh hc hT σ f Y W v) i
      (fun _ _ _ old off pre => reach_of_mem (kept_before J A hh hc hT σ f Y W
        v strict i old off pre))

theorem keep_all_built (v : Valid (ℱ) Y) (ord : IsSorted J A hh hc hT σ)
    (strict : StrictMono f) (off : ∀ i, f i ∉ used J A hh) :
    Built J A hh hc hT σ f (ℨ) (ℳ) :=
  physical J A hh hc hT σ f (ℨ) Y (ℵ) ord strict off v
    (all_preserved J A hh hc hT σ f Y W v) (all_classes J A hh hc hT σ f Y W v strict)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.keep_all_built
