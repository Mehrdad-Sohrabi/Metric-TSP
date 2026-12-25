import Reservations.SoftTodayPort

/-!
# Terminal mass and exact charge for shared ordinary vertices

The equality case of the rank bound forces all usable links at marks to
have an ordinary neighbor. A sole interior serving both marks is charged
only once, using its two-neighbor cut identity.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T F : Labels q.final.card}
  {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T} {p r u : Piece n}

theorem high_rank_exact (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J))
    (hm : (q.largeEnds J).card ≤ (q.marked J).card)
    (tight : 2*q.cycles J = (q.marked J).card + 2)
    (hp : p ∈ q.marked J) (hu : u ∈ usable R.graph J p) : u ∈ q.ordinary := by
  have eq := eq_of_subset_of_card_le (q.mark_large J) hm
  have sub (v) : J.filter ((q.indexed (q.heavyPool J)).Adj v) ⊆ usable R.graph J v :=
    fun _ hi => q.indexed_pool_core hj.1 (mem_filter.mp hi).2
  have cap (v) (hv : v ∈ J) :
      q.valence (q.heavyPool J) v ≤ 2 + if v ∈ q.marked J then 1 else 0 := by
    rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)]
    refine le_trans (card_le_card (sub v)) ?_
    split
    next h => rw [(mem_filter.mp h).2.2.2.1]
    next h => rw [largeEnd_degree hj.1 hv (by rwa [← eq])]
  have hv : (usable R.graph J p).card ≤ q.valence (q.heavyPool J) p := by
    by_contra! h
    have hn : q.valence (q.heavyPool J) p < 2 + if p ∈ q.marked J then 1 else 0 := by
      rwa [ite_eq_left hp,show 2+1=(3:ℕ) from rfl,← (mem_filter.mp hp).2.2.2.1]
    have hd := sum_lt_sum cap ⟨p,(mem_filter.mp hp).1,hn⟩
    rw [q.valence_sum (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right),
      sum_add_distrib,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (show q.marked J ⊆ J from filter_subset _ _)] at hd
    have h₁ := q.basis_card (mem_filter.mp hj.1).1 ht
    have h₂ := q.cycles_eq hj hh
    omega
  rw [q.neighbor_valence (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)] at hv
  have he := (mem_filter.mp ((eq_of_subset_of_card_le (sub p) hv).ge hu)).2
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  obtain ⟨_,a,b,g,ho,_⟩ := mem_filter.mp (mem_inter.mp (edgeGraph_adj.mp h).1).1
  rcases Sym2.eq_iff.mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ((mem_sdiff.mp (q.mark_terminal_base J hp)).2 ho).elim
  exact ho

namespace HeavyDirections.Shift
variable (s : D.Shift E)
include s

theorem joint_fee (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (eq : T = H)
    (three : 3 ≤ (q.terminals J).card)
    (K : q.PortPair J p) (L : q.PortPair J r) (ne : p ≠ r) (hu : u ∈ J ∩ q.ordinary) :
    K.fee u + L.fee u ≤ q.loss u - E.spent u := by
  by_cases hp : u ∈ K.sites
  · have free := s.shielded_free hx hj h t eq three hu (K.protect _ hp)
    by_cases hr : u ∈ L.sites
    · have both : usable R.graph J u = {p,r} := by
        symm
        refine eq_of_subset_of_card_le (insert_subset (K.towards hp)
          (singleton_subset_iff.mpr (L.towards hr))) ?_
        rw [q.ordinary_degree (mem_filter.mp hj.1).1 (mem_inter.mp hu).1
          (mem_inter.mp hu).2,card_pair ne]
      have all := (K.protect _ hp).sole three (q.mark_terminal_base _ K.mark)
        (q.mark_terminal_base _ L.mark) both
      have heq : q.loss u = cutSum x u - ∑ z ∈ q.neighbors u, pairSum x u z := rfl
      rw [all,sum_pair ne] at heq
      rw [PortPair.fee,PortPair.fee,ite_eq_left hp,ite_eq_left hr]
      linarith only [heq,free,show 0 ≤ (Column.f:ℝ) from Incidence.paperPolicy.nonneg,
        R.child_excess hx (q.final_sub (q.ordinary_final (mem_inter.mp hu).2))]
    rw [show L.fee u = 0 from ite_eq_right hr,add_zero]
    linarith only [free,K.deficit hx hq hj.1 hp]
  rw [show K.fee u = 0 from ite_eq_right hp,zero_add]
  by_cases hr : u ∈ L.sites
  · linarith only [s.shielded_free hx hj h t eq three hu (L.protect _ hr),L.deficit hx hq hj.1 hr]
  rw [show L.fee u = 0 from ite_eq_right hr]
  exact sub_nonneg.mpr (E.spent_le_loss hx hj.1 hu)

theorem free_incidence (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (eq : T = H)
    (three : (q.terminals J).card = 3) (two : (q.marked J).card = 2)
    {w : ℝ} (hw : ∀ p ∈ q.marked J, ∀ y ∈ usable R.graph J p, surcharge x y ≤ w) :
    2*(1 - 3*(Column.f:ℝ) - Column.y - w) ≤ q.hardLoss J - E.used := by
  obtain ⟨p,r,ne,marks⟩ := card_eq_two.mp two
  have hp : p ∈ q.marked J := by rw [marks];simp
  have hr : r ∈ q.marked J := by rw [marks];simp
  obtain ⟨K⟩ := PortPair.exists_at hj three hp
  obtain ⟨L⟩ := PortPair.exists_at hj three hr
  have hd := sum_le_sum (s:=J ∩ q.ordinary) fun _ hu =>
    s.joint_fee hx hq hj h t eq three.ge K L ne hu
  rw [sum_add_distrib,sum_sub_distrib,← used] at hd
  rw [q.hard_eq hj,blockLosses]
  linarith only [hd,K.fee_sum hx hq hj.1 (hw p hp),L.fee_sum hx hq hj.1 (hw r hr)]

end HeavyDirections.Shift
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.free_incidence
