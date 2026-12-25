import Reservations.SpokeAdvanceClassCount

/-! Reachability after replacing all ordinary stages simultaneously.
At a represented stage we also recover bypassed edges through their
mate. At an ordinary stage the new purchases reconnect the entire
old stage as soon as the earlier prefix has been reached. -/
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
  {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T} {W : Realized L T}
  {Y : ℤ → Piece n → Labels n} {N : Edges n} {a b : Fin n}
  (Q : Level J A hh hc hT Y j N) (B : Cart J A hh W)
local notation "ℱ" => family J A hh hc hT
local notation "𝕋" => removed J A hh hT W
local notation "𝕆" => others J A hh
local notation "𝓕" => prior J A hh
local notation "ℛ" => retainedAt J A hh hT W

def renew (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (e : Label n) := ∃ i ∈ others J A hh, L.stage e = i.val + 1

omit [NeZero n] in
theorem reach_change (u : Fin n) (p : (support N).Reachable a b) :
    (support N).Reachable u a ↔ (support N).Reachable u b :=
  ⟨fun r => r.trans p,fun r => r.trans p.symm⟩

def Available (N : Edges n) (j : ℤ) (r : ℕ) (hc : IsMetric c)
    (hT : Bands.Greedy L.priorityKey T) (Y : ℤ → Piece n → Labels n)
    (B : Cart J A hh W) : Prop :=
  (∀ e ∈ T, e ∈ (family J A hh hc hT).edited Y → d.band e = d.s j → L.stage e ≤ r →
    e ∉ removed J A hh hT W → ¬renew J A hh e → e ∈ N) ∧
  (∀ i ∈ 𝕆, (L.site i).level = j → i.val + 1 ≤ r →
    ∀ e ∈ bought (B.take i) (B.more i), e ∈ N)

include Q

theorem prior_joins (lev : (L.site i).level = j)
    (earlier : ∀ u v, s(u,v) ∈ T → d.band s(u,v) = d.s j →
      L.stage s(u,v) ≤ i.val → (support N).Reachable u v)
    (u : Fin n) : Stable ((support N).Reachable u) (𝓕 i) := by
  have pre : Stable ((support N).Reachable u) (L.pre i) := by
    apply Stable.initial hT (L.pre_down i)
    intro a b ed
    obtain ⟨tree,he⟩ := mem_inter.mp ed
    have time := (mem_filter.mp he).2
    rw [lev] at time
    apply reach_change
    rcases time with low|⟨same,st⟩
    · exact Q.low a b (d.band_lt.mp low)
    exact earlier a b tree same st
  intro a b he
  rcases mem_union.mp he with he|he
  · exact pre a b he
  rw [lev] at he
  by_cases live : j ∈ J
  · rw [ite_eq_left live] at he
    obtain ⟨z,hz,eq⟩ := mem_image.mp he
    exact reach_change u (reach_of_mem (eq ▸ Q.spokes live z hz))
  rw [ite_eq_right live] at he
  exact (notMem_empty _ he).elim

theorem restore_zero {r : ℕ} (D : Available N j r hc hT Y B)
    (tree : s(a,b) ∈ T) (age : d.band s(a,b) = d.s j) (zero : L.stage s(a,b) = 0) :
    (support N).Reachable a b := by
  apply Q.replace tree age
  intro edit _
  have fixed {e} (z : L.stage e = 0) : ¬renew J A hh e := by
    rintro ⟨_,_,st⟩
    omega
  by_cases gone : s(a,b) ∈ 𝕋
  swap
  · exact reach_of_mem (D.1 _ tree edit age (zero.le.trans (Nat.zero_le _)) gone (fixed zero))
  obtain ⟨l,hl,mem⟩ := mem_biUnion.mp gone
  have eq := d.strict_price.injective
    ((mem_filter.mp (mem_sdiff.mp mem).1).2.1.symm.trans age)
  subst l
  have ok : ¬discard J A h s(a,b) := by
    rintro ⟨_,bad⟩
    have := bad.1
    omega
  have avail : s(a,b) ∈ available L h T (discard J A h) j :=
    mem_filter.mpr ⟨(mem_sdiff.mp mem).1,ok⟩
  refine ((complete A hh hT W (discard J A h) j).choose_spec.2.2.2 _ _ avail
    ((support N).Reachable a) ?_ ?_ ?_).mp .rfl
  · intro u v e
    by_cases same : u = v
    · rw [same]
    have eq : spanAt (L.lowPrefix (ceiling d j h)) u = spanAt (L.lowPrefix (ceiling d j h)) v :=
      congrArg compVerts (SimpleGraph.ConnectedComponent.sound (edgeGraph_adj.mpr ⟨e,same⟩).reachable)
    have left := FinalRefund.below_cutoff Q hl u
    rw [eq] at left
    exact reach_change a (left.trans (FinalRefund.below_cutoff Q hl v).symm)
  · exact fun z hz => reach_change a (reach_of_mem (Q.spokes hl z hz))
  intro u v hk index
  have allowed := (complete A hh hT W (discard J A h) j).choose_spec.1 hk
  obtain ⟨tree,band,up⟩ := mem_filter.mp (mem_filter.mp allowed).1
  have z := Nat.eq_zero_of_le_zero ((PriorityRefund.earlier W index).trans_eq zero)
  have edit := (FinalRefund.high_edited (j:=j) Q.valid
    (mem_filter.mpr ⟨tree,z,band,up z⟩)).1
  exact reach_change a (reach_of_mem (D.1 _ tree edit band (z.le.trans (Nat.zero_le _))
    (keep_off J A hh hT W hk) (fixed z)))

theorem restore {r : ℕ} (D : Available N j r hc hT Y B) :
    ∀ a b, s(a,b) ∈ T → d.band s(a,b) = d.s j → L.stage s(a,b) ≤ r →
      (support N).Reachable a b := by
  induction r with
  | zero =>
    intro a b tree age le
    exact restore_zero Q B D tree age (Nat.eq_zero_of_le_zero le)
  | succ r ih =>
    intro a b tree age le
    rcases L.stage_cases s(a,b) with zero|⟨i,st⟩
    · exact restore_zero Q B D tree age zero
    have lev := d.strict_price.injective ((L.stage_spec st).1.1.symm.trans age)
    have early : ∀ u v, s(u,v) ∈ T → d.band s(u,v) = d.s j →
        L.stage s(u,v) ≤ i.val → (support N).Reachable u v := by
      intro u v p q z
      exact ih ⟨fun _ t e l le => D.1 _ t e l (Nat.le_succ_of_le le),
        fun k ok l le => D.2 k ok l (Nat.le_succ_of_le le)⟩ u v p q (by omega)
    have prev := prior_joins Q lev early a
    have mem : s(a,b) ∈ L.allBills i :=
      mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree tree,st⟩
    by_cases usedNow : i ∈ used J A hh
    swap
    · have off : i ∈ 𝕆 := mem_compl.mpr usedNow
      refine (purchase_covers (B.paid i) prev ?_ a b mem).mp .rfl
      exact fun u v e => reach_change a (reach_of_mem (D.2 i off lev (by omega) _ e))
    have saved : ∀ e ∈ ℛ i, e ∈ N := by
      intro e he
      obtain ⟨orig,stay⟩ := mem_sdiff.mp he
      obtain ⟨tree,old⟩ := mem_inter.mp orig
      have eq := (mem_filter.mp old).2
      refine D.1 e tree (retained_active Q.valid tree (by omega))
        ((L.stage_spec eq).1.1.trans (congrArg d.s lev)) (by omega) stay ?_
      rintro ⟨k,hk,h⟩
      have same := Fin.ext (Nat.succ.inj (h.symm.trans eq))
      subst k
      exact mem_compl.mp hk usedNow
    by_cases gone : discard J A h s(a,b)
    · obtain ⟨k,bad⟩ := gone
      have same := Fin.ext (Nat.succ.inj (bad.1.symm.trans st))
      subst k
      exact Q.bypass_reached W bad age (saved _ (mate_in J A hh hT W i)) early
    exact (kept_stable J A hh hT W prev
      (fun u v e => reach_change a (reach_of_mem (saved _ e)))
      (mem_inter.mpr ⟨tree,mem⟩) gone).mp .rfl

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.restore
