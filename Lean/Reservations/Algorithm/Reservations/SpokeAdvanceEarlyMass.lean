import Reservations.SpokeAdvanceEarly

/-! Cheap positive final contacts in a cluster can be charged to the
outside of that cluster. Distinct active pairs have disjoint members. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 185000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

theorem link_le (hi : U ∈ (L.site i).children) (hv : V ∈ (L.site i).children) :
    (L.site i).link U V ≤ pairSum x U V := by
  have h := (L.site i).link_le hx hi hv
  rw [Bands.Region.mass] at h
  split at h
  · exact h.trans (pairSum_nonneg hx.1 _ _)
  exact h

theorem right_sub (hx : x ∈ subtourLP n) (h : V ⊆ K) : pairSum x U V ≤ pairSum x U K :=
  sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg h fun _ _ _ => hx.1 _

theorem cluster_mass (h : Charged L j t i K) :
    mass L i ≤ pairSum x (Both L i) K := by
  let R := L.site i
  let s := L.step i
  let Q := L.localPlan R
  let F := (neighbors L i).filter fun V => 0 < R.load s V
  have sub : F ⊆ R.children := (filter_subset _ _).trans ((filter_subset _ _).trans Q.final_sub)
  have eq : (∑ V ∈ F, R.load s V) = mass L i := by
    refine sum_subset (filter_subset _ _) fun V hv nh => ?_
    exact le_antisymm (not_lt.mp (fun hp => nh (mem_filter.mpr ⟨hv,hp⟩)))
      (add_nonneg (R.link_nn hx _ _) (R.link_nn hx _ _))
  have inside : F.biUnion id ⊆ K := by
    intro z hz
    obtain ⟨V,hv,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hf,hp⟩ := mem_filter.mp hv
    exact h.2.1 V hf hp hz
  change mass L i ≤ _
  rw [← eq,Both,pairSum_union_left x _ (show Disjoint (L.U i) (L.V i) from Bands.Region.Step.disjoint_uv (L.avail i))]
  refine le_trans ?_ (add_le_add (right_sub (U:=L.U i) hx inside)
    (right_sub (U:=L.V i) hx inside))
  rw [← R.union_mass _ sub,← R.union_mass _ sub,← sum_add_distrib]
  exact sum_le_sum fun _ hv => add_le_add
    (link_le (i:=i) ((L.avail i).sub (L.avail i).left) (sub hv))
    (link_le (i:=i) ((L.avail i).sub (L.avail i).right) (sub hv))

theorem cluster_cut (w : Band d j t)
    (hs : ∀ i ∈ S, (L.site i).level = j ∧ Charged L j t i K) :
    (∑ i ∈ S, mass L i) ≤ cutSum x K := by
  have dis : (S : Set (Fin L.m)).PairwiseDisjoint (Both L) :=
    fun _ hi _ hr h => Early.pairwise (hs _ hi).1 (hs _ hr).1 h
  have sub : S.biUnion (Both L) ⊆ Kᶜ := by
    intro a ha
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
    exact mem_compl.mpr (disjoint_left.mp
      ((hs _ hi).2.1.free w (w.active (hs _ hi).1)) ha)
  rw [cutSum_eq_pairSum,pairSum_comm]
  have hle : pairSum x (S.biUnion (Both L)) K ≤ pairSum x Kᶜ K :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sum_nonneg fun _ _ => hx.1 _
  refine le_trans ?_ hle
  rw [pairSum,sum_biUnion dis]
  exact sum_le_sum fun i hi => cluster_mass (hs i hi).2

def gap (L : d.Schedules hx) (i : Fin L.m) :=
  max 0 (mass L i - 2)

theorem gap_le (L : d.Schedules hx) (i : Fin L.m) :
    2 * (Column.f:ℝ) - (L.localPlan (L.site i)).deficit (L.step i) ≤
      (L.localPlan (L.site i)).finalMass (L.step i) - 2 := by
  have h := L.avail i
  have hu : 0 ≤ (L.trial i).left := (L.site i).child_excess hx (h.sub h.left)
  have hv : 0 ≤ (L.trial i).right := (L.site i).child_excess hx (h.sub h.right)
  have hn : 0 ≤ if (L.step i).increase (L.site i) = 0 then 0 else (L.trial i).b :=
    ite_nonneg le_rfl (L.valid i).2.1
  have ht : (L.step i).trial x = L.trial i := rfl
  rw [Bands.Region.Schedule.deficit,ht,Incidence.Trial.H]
  linarith only [hu,hv,hn,(L.valid i).2.2.2]

theorem gap_cut (w : Band d j t) (z : Located L j t K)
    (hs : ∀ i ∈ S, (L.site i).level = j ∧ Charged L j t i K) :
    (∑ i ∈ S, gap L i) ≤ Grid.excess x K := by
  let F := S.filter fun i => 0 < gap L i
  have sub : F ⊆ S := filter_subset _ _
  have eq : (∑ i ∈ F, gap L i) = ∑ i ∈ S, gap L i := by
    refine sum_subset sub fun i hi nh => ?_
    exact le_antisymm (not_lt.mp fun hp => nh (mem_filter.mpr ⟨hi,hp⟩)) (le_max_left ..)
  rw [← eq]
  rcases F.eq_empty_or_nonempty with he|hn
  · rw [he,sum_empty,Grid.excess,ite_eq_right (z.proper w)]
    exact sub_nonneg.mpr (hx.2.2 _ z.nonempty (z.proper w))
  have hg : (∑ i ∈ F, gap L i) ≤ ∑ i ∈ F, (mass L i - 2) := by
    refine sum_le_sum fun i hi => ?_
    have hp := (mem_filter.mp hi).2
    rw [gap] at hp ⊢
    rw [max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl 0)).le]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hg
  have cnt : (1:ℝ) ≤ F.card := by exact_mod_cast (show 1 ≤ F.card from card_pos.mpr hn)
  rw [Grid.excess,ite_eq_right (z.proper w)]
  linarith only [hg,cnt,cluster_cut (S:=F) w (fun i hi => hs _ (sub hi))]

end Reservations.Assembly.Discount.Cutoff.Early
