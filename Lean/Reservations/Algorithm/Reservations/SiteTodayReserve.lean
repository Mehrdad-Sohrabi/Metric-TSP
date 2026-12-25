import Reservations.CloudWallKeys
import Reservations.SiteTodayNetwork
/-!
# A low reservation at a good physical contact (§11, S3)

A good contact is an entire band cell. The selected low label, not
a representative city edge, is charged in the clipped metric.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget
set_option maxHeartbeats 2900000
set_option maxRecDepth 6900
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {K U V : Piece n} {t h : ℝ}

theorem rest_eq (cl : PrefixClosed (d.F j) K) (hv : V ∈ shores d j K) :
    cities ((shores d j K).erase V) = K \ V := by
  ext a
  rw [mem_sdiff,mem_cities]
  constructor
  · rintro ⟨W,hw,ha⟩
    obtain ⟨ne,hw⟩ := mem_erase.mp hw
    exact ⟨shore_sub cl hw ha,disjoint_left.mp (shore_disjoint d j K W hw V hv ne) ha⟩
  rintro ⟨ha,hn⟩
  have hm : a ∈ cities (shores d j K) := by rwa [unite cl]
  obtain ⟨W,hw,ha⟩ := mem_cities.mp hm
  exact ⟨W,mem_erase.mpr ⟨fun e => hn (e ▸ ha),hw⟩,ha⟩

structure Reserve (d : Bands c x) (j : ℤ) (h : ℝ) (K V : Piece n) : Prop where
  cell : d.Cell j V
  subset : V ⊆ K
  remains : (K \ V).Nonempty
  joins : ∀ a ∈ K \ V, ∀ b ∈ K \ V,
    (edgeGraph (insideLow c (ceiling d j h) (K \ V))).Reachable a b
  misses : (∑ e ∈ cutEdges V \ betweenEdges V (K \ V), x e) ≤ 0.790
  small : cutSum x V ≤ 2.283
  repair : ∃ e ∈ betweenEdges V (K \ V),
    c e < ceiling d j h ∧ Windows.clipped d e ∈
      Set.Icc (Windows.floorPrice d j) (Windows.floorPrice d j * (1+h))

namespace Reserve
variable {K V : Piece n} {j : ℤ} {h : ℝ}

def repairs (d : Bands c x) (j : ℤ) (h : ℝ) (K V : Piece n) :=
  (betweenEdges V (K \ V)).filter fun e => c e < ceiling d j h ∧
    Windows.clipped d e ∈ Set.Icc (Windows.floorPrice d j) (Windows.floorPrice d j * (1+h))

theorem room (s : Reserve d j h K V) : (repairs d j h K V).Nonempty := by
  obtain ⟨e,he,r⟩ := s.repair
  exact ⟨e,mem_filter.mpr ⟨he,r⟩⟩

def ordered (s : Reserve d j h K V) :=
  (exists_min_image _ Incidence.edgeCode s.room).choose

theorem ordered_spec (s : Reserve d j h K V) :
    s.ordered ∈ betweenEdges V (K \ V) ∧ c s.ordered < ceiling d j h ∧
      Windows.clipped d s.ordered ∈ Set.Icc (Windows.floorPrice d j) (Windows.floorPrice d j * (1+h)) :=
  mem_filter.mp (exists_min_image _ Incidence.edgeCode s.room).choose_spec.1

theorem ordered_eq (s : Reserve d j h K V) {e : Label n}
    (he : e ∈ repairs d j h K V)
    (best : ∀ f ∈ repairs d j h K V, Incidence.edgeCode e ≤ Incidence.edgeCode f) :
    s.ordered = e := by
  have p := (exists_min_image _ Incidence.edgeCode s.room).choose_spec
  exact Incidence.edgeCode_inj (le_antisymm (p.2 _ he) (best _ p.1))
end Reserve

theorem Located.reserve (z : Located L j (ceiling d j h) K)
    (hc : IsMetric c) (hh : h ∈ Set.Ioc 0 0.07204) (hv : V ∈ shores d j K)
    (hg : (z.chart (window d j hh)).Good V) (small : cutSum x V - 2 < 0.283) :
    Reserve d j h K V := by
  let w := window d j hh
  let S := z.chart w
  have rem : cities (S.K.erase V) = K \ V := rest_eq (z.below w) hv
  have ha : S.Good V := hg
  obtain ⟨⟨W,hw,_,e,he⟩,joins⟩ := S.good_reserve z.connected hv ha
  have sub : W ⊆ K \ V := by
    rw [← rem]
    exact subset_biUnion_of_mem id hw
  have hcell := shore_cell hv
  refine ⟨hcell,shore_sub (z.below w) hv,?_,?_,?_,by linarith only [small],?_⟩
  · exact (shore_cell (d:=d) (j:=j) (K:=K) (mem_erase.mp hw).2).nonempty.mono sub
  · rw [←rem]
    exact lift_reach w.1 _ (fun _ ha => shore_cell (mem_erase.mp ha).2) joins
  · rw [← rem,S.forbidden_eq_out hv]
    exact ha.1
  · have memb : e ∈ betweenEdges V (K \ V) := by
      obtain ⟨m,p,hp,q,hq,rfl⟩ := mem_filter.mp (mem_inter.mp he).1
      exact mem_filter.mpr ⟨m,p,hp,q,sub hq,rfl⟩
    have lb := hcell.price (show Disjoint V (K \ V) from
      disjoint_left.mpr fun _ hv hk => (mem_sdiff.mp hk).2 hv) memb
    have ub := (mem_filter.mp (mem_inter.mp he).2).2
    refine ⟨e,memb,ub,?_,?_⟩
    · rw [Windows.clipped,d.adjusted_edge lb (ub.trans_le w.2)]
      exact le_mul_of_one_le_right (Windows.floor_pos d j).le
        (le_add_of_nonneg_right (surcharge_nn _ _))
    · have hs : Windows.floorPrice d j < ceiling d j h :=
        lt_mul_of_one_lt_right (Windows.floor_pos d j) (by linarith only [hh.1])
      have hlow := mt ((Windows.threshold_clipped d
        (i:=j) (a:=ceiling d j h) hc hs w.2 e).mp) (not_le.mpr ub)
      exact (lt_of_not_ge hlow).le

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Located.reserve

#print axioms Reservations.Assembly.Discount.Cutoff.Reserve.ordered_eq
