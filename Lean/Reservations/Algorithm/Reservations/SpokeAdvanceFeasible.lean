import Reservations.SpokeAdvanceRebuild

/-! The simultaneous ordinary reassignment yields a legal physical
completion. No connectivity condition remains to be supplied. -/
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
local notation "ℵ" => Finset.val (additions J A hh hT W hc Y B)
local notation "ℳ" => initial J A hh hc hT Y (ℵ)
local notation "𝒟" => template J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)
local notation "𝒩" => beforeOrd J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)

theorem preserve_cart (v : Valid (ℱ) Y) : Preserved d (𝒟).full := by
  apply preserve_all hT
  · intro e tree zero
    have no {j : ℤ} (age : d.band e = d.s j) : False :=
      (zero.trans_lt (d.positive _)).not_ge (d.band_eq.mp age).1
    refine Multiset.mem_add.mpr (.inl (core_live J A hh hT W hc Y B v tree
      (zero_untouched J A hh hc hT Y v tree zero).1 ?_ ?_))
    · intro drop
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp drop
      exact no (mem_filter.mp (mem_sdiff.mp hj).1).2.1
    rintro ⟨i,_,st⟩
    exact no (L.stage_spec st).1.1
  intro j l lt low u w tree age
  have Q := available_below J A hh hc hT (σ₀) (g₀) (ℨ) Y (ℵ) v lt low
  refine restore Q B (r:=L.stage s(u,w)) ⟨?_,?_⟩ u w tree age le_rfl
  · intro e mem edit band _ stay static
    exact Multiset.mem_filter.mpr ⟨Multiset.mem_add.mpr (.inl (core_live J A hh hT W hc Y B v mem edit stay static)),
      band.trans_lt (d.strict_price lt)⟩
  intro i hi lev _ e he
  have st := (mem_filter.mp ((B.paid i).valid he)).2
  exact Multiset.mem_filter.mpr ⟨full_buy J A hh hT W hc Y B hi he,
    (L.stage_spec st).1.1.trans_lt (d.strict_price (lev.trans_lt lt))⟩

theorem principal_cart (v : Valid (ℱ) Y) :
    Cutoff.classes J A hh hc hT (σ₀) (g₀) (ℨ) Y (ℵ) := by
  intro k
  have live := preserve_cart J A hh hT W hc Y B v
  have Q := available_before J A hh hc hT (σ₀) (g₀) (ℨ) Y (ℵ) v (original_strict J A hh) live k
  have avail : Available (𝒩 k) (L.site (g₀ k)).level (g₀ k).val hc hT Y B := by
    constructor
    · intro e tree edit age _ stay static
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_filter.mpr
        ⟨core_live J A hh hT W hc Y B v tree edit stay static,
          age.trans_lt (d.strict_price (lt_add_one _))⟩))
    intro i hi _ le e he
    exact prior_buy J A hh hT W hc Y B hi k (Nat.lt_of_succ_le le) he
  intro a ha b hb
  have pre := prior_joins Q (i:=g₀ k) rfl (restore Q B avail) a
  have mem : (B.take (g₀ k)).C ∈ parts L (g₀ k) (prior J A hh (g₀ k)) := (B.paid _).piece
  exact (pre.path (part_path mem ha hb)).mp .rfl

theorem feasible_cart (v : Valid (ℱ) Y) :
    feasible J A hh hc hT Y (ℨ, additions J A hh hT W hc Y B) := by
  exact physical J A hh hc hT (σ₀) (g₀) (ℨ) Y (ℵ) (sorted J A hh hc hT)
    (original_strict J A hh) (original_off J A hh) v
    (preserve_cart J A hh hT W hc Y B v)
    (principal_cart J A hh hT W hc Y B v)

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.feasible_cart
