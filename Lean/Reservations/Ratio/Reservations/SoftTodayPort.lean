import Reservations.SoftTodayShield
import Reservations.PathEndMass

/-!
# A pair of parallel incidences at one mark

At a marked terminal deduct the mass towards the third neighbor from
the total incident mass. The resulting lower bound on the two ordinary
losses holds for any such pair, also if the third neighbor is terminal.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)}
  {p r u v y z : Piece n}

structure PortPair (q : Schedule R R.children) (J : Finset (Piece n)) (p : Piece n) where
  sites : Finset (Piece n)
  count : sites.card = 2
  mark : p ∈ q.marked J
  sub : sites ⊆ usable R.graph J p
  protect : ∀ i ∈ sites, q.shielded J i

namespace PortPair
theorem exists_at (hj : q.relevant J) (ht : (q.terminals J).card = 3) (hp : p ∈ q.marked J) :
    Nonempty (q.PortPair J p) := by
  obtain ⟨u,hu,v,hv,ne,a,b⟩ := two_shielded hj ht hp
  refine ⟨⟨{u,v},card_pair ne,hp,insert_subset hu (singleton_subset_iff.mpr hv),?_⟩⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|he
  · exact a
  exact (mem_singleton.mp he).symm ▸ b

variable (K : q.PortPair J p)

def fee (i : Piece n) := if i ∈ K.sites then 1-(Column.f:ℝ)-pairSum x i p else 0

theorem site_sub : K.sites ⊆ J ∩ q.ordinary := fun _ hi =>
  mem_inter.mpr ⟨(mem_usable.mp (K.sub hi)).1,(K.protect _ hi).ordinary⟩

theorem towards (hi : u ∈ K.sites) : p ∈ usable R.graph J u :=
  usable_symm (mem_filter.mp K.mark).1 (K.sub hi)

theorem deficit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hi : u ∈ K.sites) : K.fee u ≤ q.loss u := by
  have he := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp K.mark).2.1).1).2.2.2.2.1
  have h := q.raw_deficit hx hq hj (K.site_sub hi) (K.towards hi)
  rw [surcharge_small he,face] at h
  rw [fee,ite_eq_left hi]
  linarith only [h,min_le_right (1:ℝ) (pairSum x u p)]

theorem fee_sum (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    {s : ℝ} (hs : ∀ y ∈ usable R.graph J p, surcharge x y ≤ s) :
    1 - 3*(Column.f:ℝ) - Column.y - s ≤ ∑ i ∈ J ∩ q.ordinary, K.fee i := by
  let L := usable R.graph J p
  obtain ⟨pj,po,pl,h3,_⟩ := mem_filter.mp K.mark
  have h₀ := q.blocks.sub _ (mem_filter.mp hj).1
  have ex := (mem_filter.mp (mem_sdiff.mp po).1).2.2.2.2.1
  have mass : ∑ y ∈ L, pairSum x p y ≤ cutSum x p - q.loss p := by
    unfold loss
    rw [sub_sub_cancel]
    exact sum_le_sum_of_subset_of_nonneg (q.usable_neighbors h₀ p) (fun _ _ _ =>
      pairSum_nonneg hx.1 _ _)
  have cnt : (L \ K.sites).card = 1 := by
    rw [card_sdiff_of_subset K.sub,K.count]
    exact congrArg (· - 2) h3
  obtain ⟨w,hw⟩ := card_eq_one.mp cnt
  have wm : w ∈ L := (mem_sdiff.mp (show w ∈ L \ K.sites by rw [hw];simp)).1
  have h₁ := (q.heavy hx hq h₀ (mem_filter.mp hj).2 pj (q.only_neighbors hj pj po) ex pl wm).1
  change 1-(Column.f:ℝ)-q.loss p-surcharge x w < pairSum x p w at h₁
  change cutSum x p - 2 ≤ (Column.y:ℝ) at ex
  rw [← sum_sdiff K.sub,hw,sum_singleton] at mass
  unfold fee
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr K.site_sub,
    sum_sub_distrib,sum_const,K.count,nsmul_eq_mul,Nat.cast_ofNat]
  have rev : (∑ i ∈ K.sites, pairSum x i p) = ∑ i ∈ K.sites, pairSum x p i :=
    sum_congr rfl fun _ _ => pairSum_comm _ _ _
  rw [rev]
  linarith only [mass,h₁,hs _ wm,ex]

end PortPair
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PortPair.fee_sum
