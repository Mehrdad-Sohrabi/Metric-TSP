import Reservations.SiteTodayBelow
/-!
# Exactly the low internal labels needed at each level (§11)

Every label newly deleted in an internal edit is in the band of that
edit. Thus a retained same-level label inside a contacted piece remains
available in the edited multiset. This works for nested pieces too.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2100000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {j : ℤ} {h : ℝ}
  {K V : Piece n} {e : Label n} {F : ContactFamily L T} {Y : ℤ → Piece n → Labels n}

def Valid (F : ContactFamily L T) (Y : ℤ → Piece n → Labels n) : Prop :=
  ∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)

theorem Valid.removed_band (v : Valid F Y) (hj : j ∈ F.levels) (hK : K ∈ F.pieces j)
    (gone : e ∈ F.deleted Y j K) : d.band e = d.s j := by
  obtain ⟨old,no⟩ := mem_sdiff.mp gone
  have up := (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_inter.mp old).1).2).1).2
  exact d.band_eq.mpr ⟨le_of_not_gt (fun le => no ((v j hj K hK).2.2.2 e old le)),
    up.trans (Windows.inside_band d j (F.widths j hj).2)⟩

theorem Valid.old_kept (v : Valid F Y) (old : e ∈ T) (band : d.band e = d.s j)
    (remains : ∀ K ∈ F.pieces j, e ∈ F.old j K → e ∈ F.newLabels Y j K) :
    e ∈ F.edited Y := by
  refine Multiset.mem_add.mpr (.inl (mem_val.mpr (mem_sdiff.mpr ⟨old,?_⟩)))
  intro h
  obtain ⟨k,hk,h⟩ := mem_biUnion.mp h
  obtain ⟨K,hK,he⟩ := mem_biUnion.mp h
  have eq := d.strict_price.injective ((v.removed_band hk hK he).symm.trans band)
  subst k
  exact (mem_sdiff.mp he).2 (remains _ hK (mem_sdiff.mp he).1)

theorem Valid.inserted (v : Valid F Y) (hT : Bands.Greedy L.priorityKey T)
    (hj : j ∈ F.levels) (hK : K ∈ F.pieces j) (new : e ∈ Y j K)
    (band : d.band e = d.s j) : e ∈ F.edited Y := by
  have mem : e ∈ F.newLabels Y j K := mem_union_right _ new
  by_cases was : e ∈ F.old j K
  · apply v.old_kept (mem_inter.mp (mem_inter.mp was).1).1 band
    intro V hV he
    have pref := reached_prefix hT
      ((Windows.floor_pos d j).trans_le (floor_ceiling d j (F.widths j hj).1.le))
      (F.contacts j) (F.free j hj)
    obtain ⟨a,ha⟩ : ∃ a, a ∈ e := by
      induction e using Sym2.ind with
      | h a b => exact ⟨a,Sym2.mem_mk_left _ _⟩
    have same : K = V := by
      by_contra ne
      exact disjoint_left.mp (pref.disj K hK V hV ne)
        ((mem_insideEdges.mp (mem_inter.mp was).2).2 a ha)
        ((mem_insideEdges.mp (mem_inter.mp he).2).2 a ha)
    rwa [←same]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr
    ⟨j,hj,Multiset.mem_sum.mpr ⟨K,hK,mem_val.mpr (mem_sdiff.mpr ⟨mem,was⟩)⟩⟩))

variable [NeZero n] {J : Finset ℤ} {A : ∀ j, Board L j}
  {hh : h ∈ Set.Ioc 0 0.07204} {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
local notation "ℱ" => family J A hh hc hT

theorem untouched_piece (v : Valid (ℱ) Y) (z : Located L j (ceiling d j h) K)
    (notDue : K ∉ (A j).due hh) (old : e ∈ (ℱ).old j K) (band : d.band e = d.s j) :
    e ∈ (ℱ).edited Y := by
  apply v.old_kept (mem_inter.mp (mem_inter.mp old).1).1 band
  intro V hV he
  have selected : V ∈ (A j).due hh := (selects J A hh hc hT j) ▸ hV
  have sep := z.apart (Board.at_location selected) (fun eq => notDue (eq.symm ▸ selected))
  obtain ⟨a,ha⟩ : ∃ a, a ∈ e := by
    induction e using Sym2.ind with
    | h a b => exact ⟨a,Sym2.mem_mk_left _ _⟩
  exact (disjoint_left.mp sep ((mem_insideEdges.mp (mem_inter.mp old).2).2 a ha)
    ((mem_insideEdges.mp (mem_inter.mp he).2).2 a ha)).elim

def Keep (F : ContactFamily L T) (Y : ℤ → Piece n → Labels n) (M : Edges n) : Prop :=
  ∀ j ∈ F.levels, ∀ e ∈ F.edited Y, d.band e = d.s j → c e < ceiling d j (F.h j) →
    L.stage e = 0 → e ∈ M

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.untouched_piece
#print axioms Reservations.Assembly.Discount.Cutoff.Valid.inserted
