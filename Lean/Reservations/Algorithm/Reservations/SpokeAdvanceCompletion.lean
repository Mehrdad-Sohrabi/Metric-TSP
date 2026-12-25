import Reservations.SpokeAdvance
import Reservations.SiteTodayResidual

/-! Complete the actual spoke forest with a subset of the original high
final edges. The same subset works before every ordinary step and after
every valid internal edit. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.FinalRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2900000
set_option maxRecDepth 9600
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {e : Label n} {N : Edges n}
  {Y : ℤ → Piece n → Labels n}
  {J : Finset ℤ} {A : ∀ j, Board L j}
  {hh : h ∈ Set.Ioc 0 0.07204} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
local notation "ℱ" => family J A hh hc hT

def high (L : d.Schedules hx) (h : ℝ) (T : Labels n) (j : ℤ) :=
  T.filter fun e => L.stage e = 0 ∧ d.band e = d.s j ∧ ceiling d j h ≤ c e

theorem high_edited (v : Valid (ℱ) Y) (he : e ∈ high L h T j) :
    e ∈ (ℱ).edited Y ∧ ¬localLow (ℱ) e := by
  obtain ⟨tree,_,band,price⟩ := mem_filter.mp he
  constructor
  · refine v.old_kept tree band fun _ _ old => ?_
    exact (price.not_gt (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_inter.mp old).1).2).1).2).elim
  rintro ⟨l,_,lev,low,_⟩
  have eq := d.strict_price.injective (band.symm.trans lev)
  subst l
  exact price.not_gt low

private def pick (U : Piece n) := if p : U.Nonempty then p.choose else 0

private theorem pick_mem {U : Piece n} (p : U.Nonempty) : pick U ∈ U := by
  rw [pick,dite_eq_left p]
  exact p.choose_spec

variable (Q : Level J A hh hc hT Y j N)
include Q

theorem below_cutoff (hj : j ∈ J) (u : Fin n) :
    (support N).Reachable u (pick (spanAt (L.lowPrefix (ceiling d j h)) u)) := by
  have w := window d j hh
  have path := spanAt_mem.mp (pick_mem (show (spanAt (L.lowPrefix (ceiling d j h)) u).Nonempty
    from ⟨u,spanAt_mem.mpr (SimpleGraph.Reachable.refl _)⟩))
  rw [← hT.prefix_reach _ (L.lowPrefix_down w.pos)] at path
  refine transport path ?_
  intro a b he
  obtain ⟨mem,live⟩ := mem_inter.mp he
  obtain ⟨low,st⟩ := mem_filter.mp live
  have cheap := (mem_filter.mp low).2
  rcases lt_or_ge (c s(a,b)) (d.s j) with lt|ge
  · exact Q.low a b lt
  have band := d.band_eq.mpr ⟨ge,cheap.trans_le w.2⟩
  have zero : L.stage s(a,b) = 0 := st.resolve_right (by rw [band,←d.succ]; exact w.2.not_gt)
  exact Q.replace mem band fun kept _ => reach_of_mem (Q.internal hj _ kept band cheap zero)

theorem lift_extra (W : Realized L T) (r : ℕ) (G : Labels n)
    (ordinary : ∀ e ∈ T, e ∈ (ℱ).edited Y → d.band e = d.s j → L.stage e ≤ r →
      ¬discard J A h e → e ∉ G → e ∈ N)
    (replace : ∀ a b, s(a,b) ∈ G → d.band s(a,b) = d.s j → L.stage s(a,b) ≤ r →
      (support N).Reachable a b) :
    ∀ u v : Fin n, s(u,v) ∈ T → d.band s(u,v) = d.s j → L.stage s(u,v) ≤ r →
      (support N).Reachable u v := by
  intro u v mem band stage
  let D := G.filter fun e => d.band e = d.s j ∧ L.stage e ≤ r
  let M' := N + D.val
  have add' : ∀ e ∈ N, e ∈ M' := fun _ he => Multiset.mem_add.mpr (.inl he)
  have R' : Level J A hh hc hT Y j M' :=
    ⟨Q.valid,fun a b p => (Q.low a b p).mono (supp_le add'),
      fun p e he lev up z => add' _ (Q.internal p e he lev up z),
      fun a p => add' _ (Q.repair a p), fun p e he => add' _ (Q.spokes p e he)⟩
  have all : (support M').Reachable u v := by
    refine R'.after_omissions W r ?_ u v mem band stage
    intro e tree edit same low off
    by_cases gone : e ∈ G
    · exact Multiset.mem_add.mpr (.inr (mem_val.mpr (mem_filter.mpr ⟨gone,same,low⟩)))
    exact add' _ (ordinary e tree edit same low off gone)
  have lift {a b} (step : (support M').Adj a b) : (support N).Reachable a b := by
    rcases Multiset.mem_add.mp step.1 with original|extra
    · exact reach_of_mem original
    have hd : s(a,b) ∈ D := mem_val.mp extra
    obtain ⟨gone,same,low⟩ := mem_filter.mp hd
    exact replace a b gone same low
  obtain ⟨walk⟩ := all
  clear mem band stage
  induction walk with
  | nil => rfl
  | cons step _ ih => exact (lift step).trans ih

end Reservations.Assembly.Discount.Cutoff.FinalRefund
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.lift_extra

namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500

namespace FinalRefund
variable {n m k : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {e : Label n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (σ : Fin k ≃ (family J A hh hc hT).Index) (f : Fin m → Fin L.m)
  (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT
local notation "δ" => Windows.clipped d
local notation "ℨ" => slots f W
local notation "ℛ" => retained J A hh hc hT f Y W

/-- Additional omissions supported by paths at every stage. -/
structure RefundPlan (D : Labels n) : Prop where
  active : ∀ e ∈ D, e ∈ T ∧ ¬discard J A h e ∧
    ∃ j, d.band e = d.s j ∧ (L.stage e = 0 → ceiling d j h ≤ c e)
  free : ∀ {l : ℕ} (g : Fin l → Fin L.m), (∀ i, g i ∉ used J A hh) →
    ∀ e ∈ D, ¬assigned g W e
  recover : ∀ {j : ℤ} {N : Edges n}, Level J A hh hc hT Y j N → ∀ r : ℕ,
    (∀ e ∈ T, e ∈ (ℱ).edited Y → d.band e = d.s j → L.stage e ≤ r →
      ¬discard J A h e → e ∉ D → e ∈ N) →
    ∀ u v : Fin n, s(u,v) ∈ T → d.band s(u,v) = d.s j → L.stage s(u,v) ≤ r →
      (support N).Reachable u v

section
variable (D : Labels n) (plan : RefundPlan J A hh hc hT Y W D)

def remaining := (ℛ) \ D

local notation "ℵ" => Finset.val (remaining J A hh hc hT f Y W D)
local notation "ℳ" => initial J A hh hc hT Y (ℵ)
local notation "𝒟" => template J A hh hc hT σ f (ℨ) (ℳ)

theorem survives (off : e ∉ D)
    (old : e ∈ initial J A hh hc hT Y (ℛ).val) : e ∈ (ℳ) := by
  simp only [initial,extra,remaining,Multiset.mem_add,Multiset.mem_filter,mem_val,mem_sdiff,
    off,not_false_eq_true,and_true] at old ⊢
  exact old

include plan

theorem preserves (v : Valid (ℱ) Y) : Preserved d (𝒟).full := by
  have retain {a} (ha : a ∈ (ℱ).edited Y) (off : ¬discard J A h a)
      (stay : a ∉ D) : a ∈ (𝒟).full := by
    have old := retained_full J A hh hc hT σ f Y W v ha off
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp old).imp_left
      (survives J A hh hc hT f Y W D stay))
  apply preserve_all hT
  · intro a mem zero
    obtain ⟨old,_⟩ := zero_untouched J A hh hc hT Y v mem zero
    refine retain old ?_ ?_
    · rintro ⟨i,bad⟩
      exact (zero.trans_lt (d.positive _)).not_ge (d.band_eq.mp (L.stage_spec bad.1).1.1).1
    intro bad
    obtain ⟨_,_,j,band,_⟩ := plan.active _ bad
    exact (zero.trans_lt (d.positive _)).not_ge (d.band_eq.mp band).1
  intro j l lt low u w mem band
  have Q := available_below J A hh hc hT σ f (ℨ) Y (ℵ) v lt low
  refine plan.recover Q (L.stage s(u,w)) ?_ u w mem band le_rfl
  exact fun _ _ kept same _ off stay => Multiset.mem_filter.mpr
    ⟨retain kept off stay,same.trans_lt (d.strict_price lt)⟩

theorem principal (v : Valid (ℱ) Y) (strict : StrictMono f) :
    classes J A hh hc hT σ f (ℨ) Y (ℵ) := by
  intro i
  have live := preserves J A hh hc hT σ f Y W D plan v
  have Q := available_before J A hh hc hT σ f (ℨ) Y (ℵ) v strict live i
  refine ordinary_pre J A hh hc hT σ f (ℨ) Y (ℵ) v strict live i ?_
  intro u w mem _ _ pre
  rcases (mem_filter.mp pre).2 with low|⟨same,st⟩
  · exact Q.low u w (d.band_lt.mp low)
  refine plan.recover Q (f i).val ?_ u w mem same st
  intro a ht kept lev st off stay
  have old := retained_before J A hh hc hT σ f Y W v strict i kept off
    (mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree ht,.inr ⟨lev,st⟩⟩)
  refine Multiset.mem_add.mpr ((Multiset.mem_add.mp old).imp_left ?_)
  intro before
  obtain ⟨mem,lower⟩ := Multiset.mem_filter.mp before
  exact Multiset.mem_filter.mpr ⟨survives J A hh hc hT f Y W D stay mem,lower⟩

theorem possible (v : Valid (ℱ) Y) :
    feasible J A hh hc hT Y
      (slots (original J A hh) W,remaining J A hh hc hT (original J A hh) Y W D) := by
  let s := sequence J A hh hc hT
  let g := original J A hh
  let b := remaining J A hh hc hT g Y W D
  exact physical J A hh hc hT s g (slots g W) Y b.val (sorted J A hh hc hT)
    (original_strict J A hh) (original_off J A hh) v
    (preserves J A hh hc hT s g Y W D plan v)
    (principal J A hh hc hT s g Y W D plan v (original_strict J A hh))

theorem rebate (v : Valid (ℱ) Y) (off : ∀ i, f i ∉ used J A hh) :
    cost (δ) (extra J A hh hc hT (ℵ)) + (∑ e ∈ D, δ e) =
      cost (δ) (extra J A hh hc hT (ℛ).val) := by
  let S := uncancelled J A hh hc hT f Y W
  have sub : D ⊆ S := by
    intro e he
    obtain ⟨tree,fixed,j,band,price⟩ := plan.active _ he
    have plain : e ∈ (ℱ).edited Y ∧ ¬localLow (ℱ) e := by
      by_cases zero : L.stage e = 0
      · exact high_edited (j:=j) v (mem_filter.mpr ⟨tree,zero,band,price zero⟩)
      exact plain_mem.mp (plain_active v tree (Nat.pos_of_ne_zero zero))
    obtain ⟨old,above⟩ := plain
    have unassigned := plan.free f off e he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Multiset.mem_toFinset.mpr old,unassigned,fixed⟩,
      v.loopless hT old,above,fun p => fixed (skip_possible p)⟩
  have eq : (remaining J A hh hc hT f Y W D).filter
      (fun a => ¬a.IsDiag ∧ ¬localLow (ℱ) a ∧ ¬potential J A h a) = S \ D := by
    ext a
    simp only [remaining,S,uncancelled,mem_filter,mem_sdiff]
    exact and_right_comm
  change (∑ a ∈ (remaining J A hh hc hT f Y W D).filter
    (fun a => ¬a.IsDiag ∧ ¬localLow (ℱ) a ∧ ¬potential J A h a), δ a) + _ = ∑ a ∈ S, δ a
  rw [eq,sum_sdiff sub]

theorem actual_of_plan (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v + (∑ e ∈ D, δ e) ≤ due J A hh hc hT W := by
  apply le_trans (add_le_add (fee_le J A hh hc hT Y W v (possible J A hh hc hT Y W D plan v)) le_rfl)
  let g := original J A hh
  let M := (remaining J A hh hc hT g Y W D).val
  have charge := omission_bound J A hh hc hT g Y W v (original_strict J A hh) (original_off J A hh)
  rw [←rebate J A hh hc hT g Y W D plan v (original_off J A hh)] at charge
  rw [←balance J A hh hc hT W]
  change cost (δ) (protectedLabels (ℱ) Y + extra J A hh hc hT M + forestEdges J A hh) +
    (∑ i, (δ (W.plan.a (g i)) + δ (W.plan.b (g i)) - forfeited W (g i))) +
      (ℬ).reductions - (netPrice d W.plan ((ℱ).edited Y) + (ℬ).forestPrice) + _ ≤ _
  rw [cost_add,cost_add,exact_spokes J A hh hc hT,sum_sub_distrib,netPrice,
    savings_total J A hh W]
  dsimp only [M,g]
  linarith only [charge]

end

end FinalRefund
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.actual_of_plan
