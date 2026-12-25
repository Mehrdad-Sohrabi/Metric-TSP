import Reservations.SiteTodayCore
import Reservations.SiteTodayCombine
/-!
# Lower cells and internal pieces in the physical template (§11)

The graph before restoration contains all lower labels in the frame
of each current test. At an ordinary step it can additionally use the
current spoke forest. Only the principal class can need these outside
paths. Each individual member is a lower cell.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved MultilevelSchedule
set_option maxHeartbeats 2500000
set_option maxRecDepth 9900
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
  (Z : ∀ i, Slot L (f i)) (M : Edges n)
local notation "ℱ" => family J A hh hc hT
local notation "𝒟" => template J A hh hc hT σ f Z M
local notation "q" => siteLevel L f
local notation "u" => pieceLevel J A hh hc hT σ

theorem stage_visible (a : Label n) (zero : L.stage a = 0) : showAt J A hh hc hT σ j a := by
  refine .inr (fun i ha => ?_)
  obtain ⟨e,he,rfl⟩ := Board.decode (A:=A (σ i).1) (hh:=hh) (K:=(σ i).2.val) ha
  exact ((A (σ i).1).positive (Board.among he)).ne' zero

theorem frame_below (ord : IsSorted J A hh hc hT σ) (strict : StrictMono f) (i : Fin k) :
    ∀ a ∈ below d (u i) (𝒟).full, a ∈ project ((𝒟).showPiece i) M + (𝒟).frame i := by
  intro a ha
  obtain ⟨mem,le⟩ := Multiset.mem_filter.mp ha
  rcases Multiset.mem_add.mp mem with core|fixed
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr ⟨core,.inl le⟩))
  apply Multiset.mem_add.mpr
  right
  simp only [Template.fixed,Template.frame,template,Multiset.mem_add,mem_copies,mem_univ,
    mem_Iio,true_and,Template.first,Template.second] at fixed ⊢
  rcases fixed with ((⟨l,rfl⟩|⟨v,rfl⟩)|⟨v,rfl⟩)
  · rw [repair_band,d.strict_price.lt_iff_lt] at le
    exact .inl (.inl ⟨l,lt_of_not_ge (fun h =>
      le.not_ge (increasing J A hh hc hT σ ord h)),rfl⟩)
  · rw [Slot.mate_band,d.strict_price.lt_iff_lt] at le
    exact .inl (.inr ⟨v,mem_filter.mpr ⟨mem_univ _,(before_clock (q) (rate_order f strict) _ _).mpr le⟩,rfl⟩)
  rw [Slot.link_band,d.strict_price.lt_iff_lt] at le
  exact .inr ⟨v,mem_filter.mpr ⟨mem_univ _,(before_clock (q) (rate_order f strict) _ _).mpr le⟩,rfl⟩

def beforeOrd (v : Fin m) := below d (q v + 1) M + (𝒟).ordinary v

theorem ordinary_below (strict : StrictMono f) (i : Fin m) :
    ∀ a ∈ below d (q i) (𝒟).full, a ∈ beforeOrd J A hh hc hT σ f Z M i := by
  intro a ha
  obtain ⟨mem,le⟩ := Multiset.mem_filter.mp ha
  rcases Multiset.mem_add.mp mem with core|fixed
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr
      ⟨core,le.trans_le (d.monotone (by omega))⟩))
  apply Multiset.mem_add.mpr
  right
  simp only [Template.fixed,Template.ordinary,template,Multiset.mem_add,mem_copies,mem_univ,
    mem_Iio,true_and,Template.first,Template.second] at fixed ⊢
  rcases fixed with ((⟨l,rfl⟩|⟨v,rfl⟩)|⟨v,rfl⟩)
  · rw [repair_band,d.strict_price.lt_iff_lt] at le
    exact .inl (.inl ⟨l,mem_filter.mpr ⟨mem_univ _,(after_clock (q) (rate_order f strict) _ _).mpr le.le⟩,rfl⟩)
  · rw [Slot.mate_band,d.strict_price.lt_iff_lt] at le
    exact .inl (.inr ⟨v,lt_of_not_ge (fun h => le.not_ge (rate_order f strict h)),rfl⟩)
  rw [Slot.link_band,d.strict_price.lt_iff_lt] at le
  exact .inr ⟨v,lt_of_not_ge (fun h => le.not_ge (rate_order f strict h)),rfl⟩

theorem in_ordinary (i : Fin m) {U : Piece n}
    (H : Joined (beforeOrd J A hh hc hT σ f Z M i) U) :
    Joined (project ((𝒟).showOrd i) M + (𝒟).ordinary i) U := by
  refine Template.join_mono ?_ H
  intro a ha
  rcases Multiset.mem_add.mp ha with h|h
  · have mem := Multiset.mem_filter.mp h
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr ⟨mem.1,.inl mem.2⟩))
  exact Multiset.mem_add.mpr (.inr h)

theorem repaired (r : (ℱ).Index) : repair J A hh hc hT r ∈ (𝒟).full := by
  let i := σ.symm r
  have eq : (𝒟).edge i.rev = repair J A hh hc hT r := by
    change repair J A hh hc hT (σ i.rev.rev) = _
    rw [Fin.rev_rev,show σ i = r from σ.apply_symm_apply r]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inl (mem_copies.mpr ⟨i.rev,mem_univ _,eq⟩))))))

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.frame_below
#print axioms Reservations.Assembly.Discount.Cutoff.ordinary_below
