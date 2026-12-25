import Reservations.PathCarrierTrace

/-!
# Claim (path:token), paying outside the carriers

Every blocked witness off the carriers draws one descendant charge.
Summing in the other order recovers the tracking fees of the actual
retained labels, omitting reserved successors.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 3100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

def payment := ∑ S, cost (L.pairFee S) (t.tracked S)

def outsideTotal := ∑ R, R.price*((a.blocked R \ t.carriers R).card:ℝ)

def stamp (S R : d.Region) (U : Piece n) (e : Label n) :=
  if R.level < S.level ∧ ∃ u ∈ e, u ∈ U then R.price else 0

def paidAt (S R : d.Region) (U : Piece n) := cost (stamp S R U) (t.tracked S)

theorem stamp_nn (S R : d.Region) (U) (e) : 0 ≤ stamp S R U e :=
  ite_nonneg (d.positive R.level).le le_rfl

theorem stamp_total (S : d.Region) (E : Edges n) :
    cost (L.pairFee S) E =
      (Column.B:ℝ)*∑ R, ∑ U ∈ (L.localPlan R).ordinary, cost (stamp S R U) E := by
  induction E using Multiset.induction_on with
  | empty => simp [cost]
  | @cons e E ih =>
    have he : L.pairFee S e =
        (Column.B:ℝ)*∑ R, ∑ U ∈ (L.localPlan R).ordinary, stamp S R U e := by
      rw [Schedules.pairFee,Schedules.belowCharge,mul_left_comm,
        mul_div_cancel₀ _ (show 0 < S.price from d.positive S.level).ne']
      rfl
    change cost (L.pairFee S) ({e}+E) = _
    simp only [cost,Multiset.map_add,Multiset.map_cons,Multiset.map_singleton,Multiset.sum_add,
      Multiset.sum_cons,Multiset.sum_singleton,sum_add_distrib,mul_add] at ih ⊢
    rw [he,ih]

theorem paidAt_nn (S R : d.Region) (U : Piece n) : 0 ≤ t.paidAt S R U := by
  refine Multiset.sum_nonneg ?_
  intro y hy
  obtain ⟨e,_,rfl⟩ := Multiset.mem_map.mp hy
  exact stamp_nn _ _ _ _

theorem witness_paid {U} (hu : U ∈ a.blocked R \ t.carriers R) :
    R.price ≤ ∑ S, t.paidAt S R U := by
  obtain ⟨S,hs,e,he,hc⟩ := t.outside hu
  refine le_trans ?_ (single_le_sum (s := univ) (f := fun S => t.paidAt S R U)
    (fun _ _ => t.paidAt_nn _ _ _) (mem_univ S))
  have hi : ∃ v ∈ e, v ∈ U := by
    obtain ⟨v,hv,w,_,rfl⟩ := mem_cutEdges_iff''.mp hc
    exact ⟨v,Sym2.mem_mk_left _ _,hv⟩
  obtain ⟨E,hE⟩ := Multiset.exists_cons_of_mem he
  rw [paidAt,hE,cost,Multiset.map_cons,Multiset.sum_cons]
  rw [show stamp S R U e = R.price from ite_eq_left ⟨hs,hi⟩]
  refine le_add_of_nonneg_right (Multiset.sum_nonneg ?_)
  intro y hy
  obtain ⟨e,_,rfl⟩ := Multiset.mem_map.mp hy
  exact stamp_nn _ _ _ _

theorem outside_paid : (Column.B:ℝ)*t.outsideTotal ≤ t.payment := by
  rw [payment,outsideTotal]
  simp_rw [stamp_total]
  rw [← mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) b_pos.le
  intro R _
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  have hs : a.blocked R \ t.carriers R ⊆ (L.localPlan R).ordinary :=
    fun _ hu => ((a.dirs R).blocked_info _ (mem_sdiff.mp hu).1).1
  exact (sum_le_sum fun _ h => t.witness_paid h).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg fun _ _ => t.paidAt_nn _ _ _))

end Reservations.Grid.PriceFamily.Played.Tracking
