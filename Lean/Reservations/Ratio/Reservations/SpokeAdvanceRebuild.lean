import Reservations.SpokeAdvanceWalk

/-! The actual initial graph with the retained represented and
stage-zero labels plus the new secondary attachments. The mate
and principal link are inserted by the ordinary slot operation. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
open PriorityRefund Incidence.Plan.Interleaved
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {h : ℝ} {j : ℤ} {e : Label n} {P : Fin n → Prop}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
  (hc : IsMetric c) (Y : ℤ → Piece n → Labels n) (B : Cart J A hh W)
local notation "ℱ" => family J A hh hc hT
local notation "𝕋" => removed J A hh hT W
local notation "𝕆" => others J A hh
local notation "ℛ" => retainedAt J A hh hT W
local notation "g₀" => original J A hh
local notation "σ₀" => sequence J A hh hc hT
local notation "ℨ" => (fun r => B.take (g₀ r))

def fixed := (plain (ℱ) Y \ 𝕋).filter fun e => ¬renew J A hh e

def additions := fixed J A hh hT W hc Y ∪ (𝕆).biUnion B.more

local notation "ℵ" => Finset.val (additions J A hh hT W hc Y B)
local notation "ℳ" => initial J A hh hc hT Y (ℵ)
local notation "𝒟" => template J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)
local notation "𝒩" => beforeOrd J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)

theorem discard_removed (tree : e ∈ T) (gone : discard J A h e) : e ∈ 𝕋 := by
  obtain ⟨i,bad⟩ := gone
  have live := claimed (hh:=hh) bad
  obtain ⟨j,hj,mem⟩ := mem_biUnion.mp live
  have age := (L.stage_spec bad.1).1.1.trans (congrArg d.s (used_level A hh mem))
  refine mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨tree,age,fun z => by have := bad.1; omega⟩,?_⟩⟩
  intro kept
  exact (mem_filter.mp ((complete A hh hT W (discard J A h) j).choose_spec.1 kept)).2 ⟨_,bad⟩

omit [NeZero n] in
theorem ordinary_index (hi : i ∈ 𝕆) :
    ∃ r, g₀ r = i := by
  let E := (𝕆).orderIsoOfFin rfl
  exact ⟨E.symm ⟨i,hi⟩,congrArg Subtype.val (E.apply_symm_apply ⟨i,hi⟩)⟩

theorem core_live (v : Valid (ℱ) Y) (tree : e ∈ T) (edit : e ∈ (ℱ).edited Y)
    (stay : e ∉ 𝕋) (static : ¬renew J A hh e) : e ∈ ℳ := by
  refine Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr ?_))
  by_cases localEdge : localLow (ℱ) e
  · exact .inl (Multiset.mem_filter.mpr ⟨edit,localEdge⟩)
  have base : e ∈ fixed J A hh hT W hc Y :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨plain_mem.mpr ⟨edit,localEdge⟩,stay⟩,static⟩
  exact .inr (Multiset.mem_filter.mpr ⟨mem_val.mpr (mem_union_left _ base),v.loopless hT edit,
    localEdge,fun hit => stay (discard_removed J A hh hT W tree (skip_possible hit))⟩)

theorem more_live (hi : i ∈ 𝕆) (he : e ∈ B.more i) : e ∈ ℳ := by
  have cur := (B.paid i).valid (mem_insert_of_mem (mem_insert_of_mem he))
  obtain ⟨ok,st⟩ := mem_filter.mp cur
  have no : ¬localLow (ℱ) e := by
    rintro ⟨_,_,_,_,z⟩
    omega
  have safe : ¬potential J A h e :=
    fun p => mem_compl.mp hi (discard_live J A hh st (skip_possible p))
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_filter.mpr
    ⟨mem_val.mpr (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,he⟩)),(mem_filter.mp ok).2,no,safe⟩))))

theorem full_buy (hi : i ∈ 𝕆) (he : e ∈ bought (B.take i) (B.more i)) : e ∈ (𝒟).full := by
  obtain ⟨l,rfl⟩ := ordinary_index J A hh hi
  rcases mem_insert.mp he with rfl|rest
  · exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))))))
  rcases mem_insert.mp rest with rfl|more
  · exact Multiset.mem_add.mpr (.inr
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))))
  exact Multiset.mem_add.mpr (.inl (more_live J A hh hT W hc Y B hi more))

theorem prior_buy (hi : i ∈ 𝕆) (k : Fin (𝕆).card) (lt : i < g₀ k)
    (he : e ∈ bought (B.take i) (B.more i)) : e ∈ 𝒩 k := by
  have pre : e ∈ L.pre (g₀ k) := by
    obtain ⟨ok,st⟩ := mem_filter.mp ((B.paid i).valid he)
    have age := (L.stage_spec st).1.1
    refine mem_filter.mpr ⟨ok,?_⟩
    rcases L.rank lt with less|⟨same,_⟩
    · exact .inl (age.trans_lt (d.strict_price less))
    exact .inr ⟨age.trans (congrArg d.s same),st.trans_le (Nat.succ_le_of_lt lt)⟩
  obtain ⟨l,rfl⟩ := ordinary_index J A hh hi
  have before := mem_Iio.mpr ((original_strict J A hh).lt_iff_lt.mp lt)
  rcases mem_insert.mp he with rfl|rest
  · exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,before,rfl⟩))))))
  rcases mem_insert.mp rest with rfl|more
  · exact Multiset.mem_add.mpr (.inr
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,before,rfl⟩))))
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr
    ⟨more_live J A hh hT W hc Y B hi more,d.band_lt.mpr (mem_filter.mp (L.pre_upper pre)).2⟩))

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.full_buy
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.prior_buy
