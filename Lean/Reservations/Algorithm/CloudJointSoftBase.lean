import Reservations.PathSoftOffer
import Reservations.PathSoftScore

/-! # A hard-independent score pays for every graph-independent packing

For graph-independent selections there are no forbidden chords. The
backup label costs at most the successor label, so its actual saving
covers the surviving prize at the band price. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J F : Finset (Piece n)} {U V W p t : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  {b : q.HardChoice (q.portion P.tree J) J}

theorem independent_score (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (r : b.Release) (free : Sparse R.graph b.selected)
    (safe : ∀ V ∈ b.selected, b.after V ∉ F)
    (pos : ∀ V ∈ b.selected, 0 ≤ P.survivor (J:=J) F V) :
    R.price * (∑ V ∈ b.selected, P.survivor (J:=J) F V) ≤ P.softScore r F := by
  let tree := P.atTree (mem_filter.mp hj).1
  rw [softScore,HardChoice.Release.score,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun V hv => ?_
  have empty : b.forbidden V = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun U hu => ?_
    obtain ⟨mem,own⟩ := mem_filter.mp hu
    exact free V hv U own.1 (q.neighbors_mem mem).2
  have link := r.link V hv
  have low := tree.valid link.1
  have hi : P.survivor (J:=J) F V ≤ 1 := by
    rw [survivor,b.exactCredit _ hv,testCredit]
    have nn : 0 ≤ ∑ X ∈ F, q.bond q.F V X := sum_nonneg fun _ _ => q.bond_nn hx ..
    linarith only [nn,q.loss_nn hx (q.ordinary_final (b.ordinary _ hv)),pairSum_nonneg hx.1 V (b.before V)]
  have cost : c (r.repair F P.labels V) ≤ c (P.labels (r.take V)) :=
    (r.backup F tree hv (safe V hv)).2 _
      (mem_offers.mpr ⟨_,b.admits_next tree hv (safe V hv),tree.label_pair link.1 link.2⟩)
  have le := mul_le_mul_of_nonneg_right low (pos _ hv)
  have discount := mul_le_mul_of_nonneg_right cost (sub_nonneg.mpr hi)
  rw [empty,sum_empty,add_zero]
  have eq : 1-q.prize (q.portion P.tree J) J V + (∑ X ∈ F, q.bond q.F V X) =
      1-P.survivor (J:=J) F V := by rw [survivor]; ring
  rw [eq]
  linarith only [le,discount,P.surchargeAt_nn (r.take V)]

theorem sparse_score (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (w : Piece n → ℝ) {cap : ℝ} (pos : ∀ V ∈ J, 0 < w V → 0 < q.prize (q.portion P.tree J) J V)
    (value : ∀ V ∈ J, 0 < w V → w V = P.survivor (J:=J) F V)
    (safe : ∀ (b : q.HardChoice (q.portion P.tree J) J) (r : b.Release),
      (∀ V ∈ b.selected, 0 < w V) → ∀ V ∈ b.selected, b.after V ∉ F)
    (cap_ge : ∀ (b : q.HardChoice (q.portion P.tree J) J) (r : b.Release),
      (∀ V ∈ b.selected, 0 < w V) → P.softScore r F ≤ cap) :
    R.price * Packing.best R J w ≤ cap ∧ R.price * ((∑ V ∈ J, w V)/3) ≤ cap := by
  let tree := P.atTree (mem_filter.mp hj).1
  obtain ⟨_,a,hp,third,eq⟩ := Packing.realize hx hj tree w pos
  have sub := a.system.sub
  have sp : Sparse (q.indexed (q.portion P.tree J)) a.selected :=
    fun _ hm _ hn adj => a.free _ hm _ hn (q.indexed_le tree.sub adj)
  obtain ⟨b,hb⟩ := hard_choice hx hj tree sub (fun _ h => pos _ (sub h) (hp _ h)) sp
  obtain ⟨r⟩ := b.release tree
  have pos' (V) (h : V ∈ b.selected) : 0 < w V := hp V (hb ▸ h)
  have precise (V) (h : V ∈ b.selected) := value V (b.member h) (pos' V h)
  have bound := P.independent_score hx hj r (hb.symm ▸ a.free) (safe b r pos')
    (fun V h => (precise V h) ▸ (pos' V h).le)
  have cost : R.price * (∑ V ∈ a.selected, w V) ≤ cap := by
    rw [← hb,sum_congr rfl precise]
    exact bound.trans (cap_ge b r pos')
  refine ⟨eq ▸ cost,le_trans (mul_le_mul_of_nonneg_left ?_ (d.positive _).le) cost⟩
  linarith only [third]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.sparse_score
