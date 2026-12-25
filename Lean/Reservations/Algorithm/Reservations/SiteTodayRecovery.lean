import Reservations.SiteTodayLift
/-!
# Prefix restoration from the ordinary quotient (§11)

At a current step all stage-zero labels, current spokes and reserved
pieces are already present. This reduces the spanning requirements
to paths replacing ordinary or final labels that were deliberately
omitted at completion. Nothing is assumed about the labels deleted
by a piece edit or a spoke switch.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2700000
set_option maxRecDepth 9900
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {N : Edges n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
  (Z : ∀ i, Slot L (f i)) (Y : ℤ → Piece n → Labels n) (X : Edges n)
local notation "ℱ" => family J A hh hc hT
local notation "ℳ" => initial J A hh hc hT Y X
local notation "𝒟" => template J A hh hc hT σ f Z (ℳ)
local notation "q" => siteLevel L f
local notation "ℕ₀" => beforeOrd J A hh hc hT σ f Z (ℳ)

theorem level (v : Valid (ℱ) Y) (low : Through d j N)
    (core : ∀ a ∈ (ℳ), d.band a = d.s j → a ∈ N)
    (links : ∀ r : (ℱ).Index, r.1.val = j → repair J A hh hc hT r ∈ N) :
    Level J A hh hc hT Y j N where
  valid := v
  low := low
  internal := fun hj a ha band up stage =>
    core _ (protected_kept J A hh hc hT Y X j hj a ha band up stage) band
  repair := links
  spokes := by
    intro hj e he
    have he' := (mem_filter.mp (((A j).data hh).kruskal.sub he)).1
    exact core _ (Multiset.mem_add.mpr (.inr ((forest_member J A hh hj he').mpr he)))
      (d.band_eq.mpr ((A j).point_spec he').2.2.2)

theorem available_below (v : Valid (ℱ) Y) {l : ℤ} (lt : j < l)
    (low : Through d j (below d l (𝒟).full)) :
    Level J A hh hc hT Y j (below d l (𝒟).full) := by
  refine level J A hh hc hT Y X v low ?_ ?_
  · intro a ha band
    exact Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (.inl ha),band.trans_lt (d.strict_price lt)⟩
  intro r same
  exact Multiset.mem_filter.mpr ⟨repaired J A hh hc hT σ f Z (ℳ) r,
    (repair_band J A hh hc hT r).trans_lt (d.strict_price (same.trans_lt lt))⟩

theorem available_before (v : Valid (ℱ) Y) (strict : StrictMono f)
    (live : Preserved d (𝒟).full) (i : Fin m) :
    Level J A hh hc hT Y (q i) (ℕ₀ i) := by
  have low : Through d (q i) (ℕ₀ i) := fun u w h =>
    (live _ u w h).mono (supp_le (ordinary_below J A hh hc hT σ f Z (ℳ) strict i))
  refine level J A hh hc hT Y X v low ?_ ?_
  · intro a ha band
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr
      ⟨ha,band.trans_lt (d.strict_price (by omega))⟩))
  intro r same
  let l := (σ.symm r).rev
  have id : σ l.rev = r := by rw [show l = (σ.symm r).rev from rfl,Fin.rev_rev];simp
  have edge : (𝒟).edge l = repair J A hh hc hT r := by
    change repair J A hh hc hT (σ l.rev) = _
    rw [id]
  have pos : (𝒟).pos l ≤ i.val := by
    refine (after_clock (q) (rate_order f strict) i (pieceLevel J A hh hc hT σ l)).mpr ?_
    rw [pieceLevel,id,same]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inl (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,pos⟩,edge⟩))))))

theorem zero_untouched (v : Valid (ℱ) Y) {a : Label n} (mem : a ∈ T) (zero : c a ≤ 0) :
    a ∈ (ℱ).edited Y ∧ ¬potential J A h a := by
  have no : a ∉ (ℱ).deletedAll Y := by
    intro gone
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp gone
    obtain ⟨K,hK,he⟩ := mem_biUnion.mp h
    exact (d.band_lt.mpr (zero.trans_lt (d.positive l))).ne (v.removed_band hl hK he)
  refine ⟨Multiset.mem_add.mpr (.inl (mem_val.mpr (mem_sdiff.mpr ⟨mem,no⟩))),?_⟩
  rintro ⟨l,_,e,he,_,rfl⟩
  exact (zero.trans_lt (d.positive l)).not_ge ((A l).point_spec he).2.2.2.1

theorem preserve (v : Valid (ℱ) Y)
    (base : ∀ e ∈ T, c e ≤ 0 → e ∈ (𝒟).full)
    (paths : ∀ j (a b : Fin n), s(a,b) ∈ T → s(a,b) ∈ (ℱ).edited Y →
      ¬potential J A h s(a,b) → c s(a,b) < d.s j →
      (support (below d j (𝒟).full)).Reachable a b) :
    Preserved d (𝒟).full := by
  apply preserve_all hT base
  intro l j lt low a b he band
  exact (available_below J A hh hc hT σ f Z Y X v lt low).replace he band
    (fun hm notsp => paths j _ _ he hm notsp (d.band_lt.mp (band.trans_lt (d.strict_price lt))))

theorem ordinary_pre (v : Valid (ℱ) Y) (strict : StrictMono f) (live : Preserved d (𝒟).full)
    (i : Fin m)
    (paths : ∀ a b : Fin n, s(a,b) ∈ T → s(a,b) ∈ (ℱ).edited Y →
      ¬potential J A h s(a,b) → s(a,b) ∈ L.pre (f i) →
      (support (ℕ₀ i)).Reachable a b) : Joined (ℕ₀ i) (L.C (f i)) := by
  have Q := available_before J A hh hc hT σ f Z Y X v strict live i
  intro a ha b hb
  have r : (edgeGraph (T ∩ L.pre (f i))).Reachable a b := by
    rw [hT.prefix_reach _ (L.pre_down _)]
    exact L.pre_reach_C ha hb
  refine transport r ?_
  intro u w he
  obtain ⟨mem,pre⟩ := mem_inter.mp he
  rcases (mem_filter.mp pre).2 with low|⟨same,_⟩
  · exact Q.low u w (d.band_lt.mp low)
  exact Q.replace mem same (fun hm notsp => paths u w mem hm notsp pre)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.preserve
#print axioms Reservations.Assembly.Discount.Cutoff.ordinary_pre
