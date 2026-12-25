import Reservations.SpokeAdvanceStable
import Reservations.SpokeAdvanceBlocks

/-! At step i the prefix consists of the original lower edges and
earlier stages together with the current contact forest. Ordinary
members are separate from every component of this prefix that
meets the remainder. -/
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

def prior (i : Fin L.m) : Labels n :=
  let j := (L.site i).level
  L.pre i ∪ (if j ∈ J then ((A j).data hh).forest.image (A j).label else ∅)

def removed := J.biUnion (total J A hh hT W)

def retainedAt (i : Fin L.m) := old L T i \ removed J A hh hT W

def classes (i : Fin L.m) := groups L i (prior J A hh i) subset_union_left

theorem keep_off (hk : e ∈ keep J A hh hT W j) : e ∉ removed J A hh hT W := by
  intro bad
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp bad
  have age := (mem_filter.mp (mem_filter.mp
    ((complete A hh hT W (discard J A h) j).choose_spec.1 hk)).1).2.1
  have eq := d.strict_price.injective (age.symm.trans (mem_filter.mp (mem_sdiff.mp hl).1).2.1)
  subst l
  exact (mem_sdiff.mp hl).2 hk

omit [NeZero n] in
theorem discard_live (st : L.stage e = i.val + 1) (bad : discard J A h e) :
    i ∈ used J A hh := by
  obtain ⟨k,hk⟩ := bad
  have eq := Fin.ext (Nat.succ.inj (hk.1.symm.trans st))
  subst k
  exact claimed hk

omit [NeZero n] in
include hh in
theorem cutoff_pre (lev : (L.site i).level = j) :
    L.lowPrefix (ceiling d j h) ⊆ L.pre i := by
  intro e he
  obtain ⟨ed,kind⟩ := mem_filter.mp he
  obtain ⟨valid,cheap⟩ := mem_filter.mp ed
  refine mem_filter.mpr ⟨valid,?_⟩
  rw [lev]
  rcases lt_or_ge (c e) (d.s j) with early|late
  · exact .inl (d.band_lt.mpr early)
  have age := d.band_eq.mpr ⟨late,cheap.trans_le (window d j hh).2⟩
  have zero := kind.resolve_right (by rw [age,←d.succ]; exact not_lt.mpr (window d j hh).2)
  exact .inr ⟨age,zero.le.trans (Nat.zero_le _)⟩

theorem prior_stable (off : i ∉ used J A hh) :
    Stable (fun u => u ∈ L.U i ∪ L.V i) (prior J A hh i) := by
  intro a b mem
  rcases mem_union.mp mem with he|he
  · have aux {K : Piece n} (no : s(a,b) ∉ cutEdges K) : a ∈ K ↔ b ∈ K :=
      ⟨fun x => Classical.byContradiction fun y => no (mem_cutEdges_pair.mpr (.inl ⟨x,y⟩)),
       fun y => Classical.byContradiction fun x => no (mem_cutEdges_pair.mpr (.inr ⟨y,x⟩))⟩
    have no := L.pre_avoids he le_rfl rfl
    have left := aux (K:=L.U i) fun hit => no (mem_union_left _ hit)
    have right := aux (K:=L.V i) fun hit => no (mem_union_right _ hit)
    simp only [mem_union,left,right]
  by_cases live : (L.site i).level ∈ J
  · rw [ite_eq_left live] at he
    obtain ⟨z,hz,eq⟩ := mem_image.mp he
    have avoid := contact_far J A hh live rfl off hz
    unfold Board.label at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iff_of_false avoid.1 avoid.2
    exact iff_of_false avoid.2 avoid.1
  rw [ite_eq_right live] at he
  exact (notMem_empty _ he).elim

theorem mate_in (i : Fin L.m) : W.plan.a i ∈ retainedAt J A hh hT W i := by
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(W.in_tree i).1,mem_filter.mpr
    ⟨subset_edgeFinset_of_isSpanningTree hT.tree (W.in_tree i).1,(W.mate i).1⟩⟩,?_⟩
  intro bad
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp bad
  exact mate_retained J A hh hT W i j hj

theorem kept_stable (prev : Stable P (prior J A hh i))
    (now : Stable P (retainedAt J A hh hT W i))
    {u v : Fin n} (he : s(u,v) ∈ old L T i) (ok : ¬discard J A h s(u,v)) : P u ↔ P v := by
  by_cases gone : s(u,v) ∈ removed J A hh hT W
  swap
  · exact now u v (mem_sdiff.mpr ⟨he,gone⟩)
  obtain ⟨j,live,hj⟩ := mem_biUnion.mp gone
  have st := (mem_filter.mp (mem_inter.mp he).2).2
  have band := (mem_sdiff.mp hj).1
  have lev := d.strict_price.injective ((L.stage_spec st).1.1.symm.trans (mem_filter.mp band).2.1)
  have ready : s(u,v) ∈ available L h T (discard J A h) j := mem_filter.mpr ⟨band,ok⟩
  refine (complete A hh hT W (discard J A h) j).choose_spec.2.2.2 _ _ ready P
    (fun a b mem => prev a b (mem_union_left _ (cutoff_pre hh lev mem))) ?_ ?_
  · intro z hz
    apply prev
    apply mem_union_right
    rw [lev,ite_eq_left live]
    exact mem_image_of_mem (A j).label hz
  intro a b hk early
  have allowed := (complete A hh hT W (discard J A h) j).choose_spec.1 hk
  obtain ⟨tree,age,_⟩ := mem_filter.mp (mem_filter.mp allowed).1
  have valid := subset_edgeFinset_of_isSpanningTree hT.tree tree
  rcases ((PriorityRefund.earlier W early).trans_eq st).eq_or_lt with same|less
  · exact now a b (mem_sdiff.mpr ⟨mem_inter.mpr ⟨tree,mem_filter.mpr ⟨valid,same⟩⟩,
      keep_off J A hh hT W hk⟩)
  exact prev a b (mem_union_left _ (mem_filter.mpr ⟨valid,.inr ⟨age.trans (congrArg d.s lev.symm),
    Nat.le_of_lt_succ less⟩⟩))

theorem retained_covers (off : i ∉ used J A hh)
    (prev : Stable P (prior J A hh i)) (now : Stable P (retainedAt J A hh hT W i)) :
    Stable P (L.allBills i) := by
  have combined : Stable P (L.pre i ∪ L.allBills i) := by
    apply Stable.initial hT (stage_down L i)
    intro u v mem
    obtain ⟨tree,live⟩ := mem_inter.mp mem
    rcases mem_union.mp live with pre|cur
    · exact prev u v (mem_union_left _ pre)
    exact kept_stable J A hh hT W prev now (mem_inter.mpr ⟨tree,cur⟩)
      (fun bad => off (discard_live J A hh (mem_filter.mp cur).2 bad))
  exact fun a b he => combined a b (mem_union_right _ he)

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.prior_stable
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.retained_covers
