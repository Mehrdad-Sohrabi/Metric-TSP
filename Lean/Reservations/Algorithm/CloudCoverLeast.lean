import CloudCoverBasicLabels
import CloudKeepMinimum
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Recover a cheapest ID from its two printed sides. Paid links use
the first minimizing pair in the global pair order, and free links
have only one ordered pair in that list. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Classical TSPGap Laminar RecursiveTSP Purchase Bands Grid Cover Twins
open SmallCut Flex MetricTSP Paths.Graphic
set_option maxHeartbeats 1800000
set_option maxRecDepth 8100
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
    {cs : List ℚ} {A : Adjacency d} {U V : Cell}

local notation "cart" => ((n,cs),U,V)

theorem paid_minimum (hc : edgeVec n cs = c) (tie : FirstMinimum d)
    (h : ∀ u v : Fin n, acrossRow (0,U,V) (u.val,v.val) = true ↔ s(u,v) ∈ A.labels) :
    Cable.tie (Flex.minimum cart) = Scan.number A.least := by
  have cost (u v : Fin n) : (edgeEntry n cs u.val v.val:ℝ) = c s(u,v) := by rw [←hc];rfl
  have hit (e : Ordered) (he : e ∈ edgePairs n) : ∃ u v : Fin n, e = (u.val,v.val) := by
    obtain ⟨lt,lt'⟩ := mem_edgePairs_prod.mp he
    exact ⟨⟨_,lt.trans lt'⟩,⟨_,lt'⟩,rfl⟩
  have eq : (contactList cart).filter (bottom cart) = orderedMinima A := by
    rw [contactList,List.filter_filter,orderedMinima]
    apply List.filter_congr
    intro e he
    obtain ⟨u,v,rfl⟩ := hit e he
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,h,bottom,List.isEmpty_iff,List.filter_eq_nil_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨none,hu⟩
      obtain ⟨a,b,hb,eq⟩ := ordered_exists A
      refine ⟨u,v,rfl,hu,le_antisymm ?_ (A.cheapest.2 _ hu)⟩
      have hl := none (a.val,b.val) (List.mem_filter.mpr
        ⟨hb,(h a b).mpr (eq ▸ A.cheapest.1)⟩)
      rw [beats,decide_eq_true_eq,not_lt,← Rat.cast_le (K:=ℝ),cost,cost] at hl
      exact eq.symm ▸ hl
    rintro ⟨u',v',eq,hu,price⟩
    obtain rfl := Fin.ext (congrArg Prod.fst eq)
    obtain rfl := Fin.ext (congrArg Prod.snd eq)
    refine ⟨?_,hu⟩
    intro t ht
    obtain ⟨ht',hh⟩ := List.mem_filter.mp ht
    obtain ⟨a,b,rfl⟩ := hit t ht'
    rw [beats,decide_eq_true_eq,not_lt,← Rat.cast_le (K:=ℝ),cost,cost,price]
    exact A.cheapest.2 _ ((h _ _).mp hh)
  obtain ⟨u,v,ev,_,_⟩ := ordered_min_exists A
  rw [Flex.minimum,eq,ev,Cable.tie_eq,tie A u v ev]

theorem lone_minimum {u v : Fin n} (lt : u < v)
    (h : ∀ a b : Fin n, acrossRow (0,U,V) (a.val,b.val) = true ↔ s(a,b) = s(u,v)) :
    Cable.tie (Flex.minimum cart) = Scan.number s(u,v) := by
  have only (p : Ordered) (hp : p ∈ contactList cart) : p = (u.val,v.val) := by
    obtain ⟨he,hit⟩ := List.mem_filter.mp hp
    obtain ⟨l,k⟩ := mem_edgePairs_prod.mp he
    let a : Fin n := ⟨p.1,l.trans k⟩
    let b : Fin n := ⟨p.2,k⟩
    rcases Sym2.eq_iff.mp ((h a b).mp hit) with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
    · have ab : a < b := l
      exact False.elim (lt.asymm (ha ▸ hb ▸ ab))
  have mem : (u.val,v.val) ∈ contactList cart := List.mem_filter.mpr
    ⟨mem_edgePairs_prod.mpr ⟨lt,v.isLt⟩,(h _ _).mpr rfl⟩
  have good : bottom cart (u.val,v.val) = true := by
    rw [bottom,List.isEmpty_iff,List.filter_eq_nil_iff]
    intro p hp
    simp [beats,only p hp]
  have marked := List.mem_filter.mpr ⟨mem,good⟩
  have first : Flex.minimum cart ∈ contactList cart := by
    unfold Flex.minimum
    cases e : (contactList cart).filter (bottom cart) with
    | nil => simp [e] at marked
    | cons v t =>
      exact (List.mem_filter.mp (show v ∈ (contactList cart).filter (bottom cart) from
        by rw [e];simp)).1
  rw [only _ first,Cable.tie_eq]

theorem free_minimum {e : Label n} (hne : ¬e.IsDiag)
    (h : ∀ a b : Fin n, acrossRow (0,U,V) (a.val,b.val) = true ↔ s(a,b) = e) :
    Cable.tie (Flex.minimum cart) = Scan.number e := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases lt_or_gt_of_ne (mt Sym2.mk_isDiag_iff.mpr hne) with lt|lt
    · exact lone_minimum lt h
    rw [Sym2.eq_swap] at h ⊢
    exact lone_minimum lt h

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.paid_minimum
#print axioms Reservations.Paper.DirectedLP.free_minimum
