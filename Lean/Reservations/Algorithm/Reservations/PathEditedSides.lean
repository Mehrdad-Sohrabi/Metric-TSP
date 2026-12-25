import Reservations.PathEditedNeighbors

/-! # Section 6.3, the two omitted-neighbor inequalities

Pay bypass endpoints separately, so the amounts under discussion here
are zero there. The orientation of the predecessor excludes one case.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

namespace OrientedBlock
variable {T : Labels q.final.card} (b : q.OrientedBlock J T H) (G : Edges n)

def afterDplus (V : Piece n) := if V ∈ J ∩ q.ordinary then
  b.dirs.weight G V - b.dirs.bypassShare G b.bypass V else 0

def away (z : q.EditJump H J U) (V : Piece n) :=
  if V = z.route.a ∨ V = z.route.b then 0 else b.afterDplus G V

theorem afterDplus_total (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    (b.bill G).unblocked - (b.bill G).dPlus = ∑ V ∈ J, b.afterDplus G V := by
  rw [b.weight_total G hx hj]
  change (∑ V ∈ J ∩ q.ordinary, b.dirs.weight G V) -
    (∑ V ∈ J ∩ q.ordinary, b.dirs.bypassShare G b.bypass V) = _
  rw [← sum_sub_distrib]
  calc
    _ = ∑ V ∈ J.filter (fun v => v ∈ J ∩ q.ordinary),
        (b.dirs.weight G V - b.dirs.bypassShare G b.bypass V) := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr inter_subset_left]
    _ = _ := by rw [sum_filter]; rfl

theorem afterDplus_eligible (V) : b.afterDplus G V ≤ q.eligibleAt H J G V := by
  rw [afterDplus]
  split
  · exact le_trans (sub_le_self _ (b.dirs.bypass_nn G b.bypass V)) (b.weight_eligible G V)
  exact q.eligibleAt_nn ..

theorem afterDplus_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : b.bypass = J) (V) : b.afterDplus G V ≤ (Column.f:ℝ) := by
  rw [afterDplus]
  split
  next hm =>
    refine le_trans (b.positive_cap G hx hq hj ha hm) ?_
    split
    · exact le_rfl
    exact Incidence.paperPolicy.nonneg
  exact Incidence.paperPolicy.nonneg

theorem to_edit (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (h : 0 < b.away G z p) (hn : U ∉ b.dirs.tests p) :
    b.away G z p ≤ pairSum x U p - 1 := by
  rw [away] at h ⊢
  split at h
  · exact (lt_irrefl _ h).elim
  next hne =>
    rw [ite_eq_right hne,afterDplus]
    rw [afterDplus] at h
    split at h
    next hm =>
      rw [ite_eq_left hm]
      have hp : 0 < b.dirs.weight G p := by linarith only [h,b.dirs.bypass_nn G b.bypass p]
      rw [HeavyDirections.weight] at hp ⊢
      split at hp
      next he =>
        rw [ite_eq_left he]
        obtain ⟨V,hv,hv'⟩ : ∃ V ∈ b.dirs.tests p, 0 < q.testCredit p V := by
          by_contra! hm'
          exact hp.not_ge (sum_nonpos fun V hv => max_le le_rfl (hm' V hv))
        obtain ⟨_,ho,W,d,test⟩ := q.options_mem.mp (b.dirs.tests_sub p hv)
        have eq := (d.limited _ a.inside (a.flip.matched tree.connect).symm).resolve_left
          (fun hh => hn (hh.symm ▸ hv))
        subst W
        rw [q.selected_positive hx hj (b.dirs.tests_sub p) hv hv']
        exact le_trans (sub_le_self _ (b.dirs.bypass_nn G b.bypass p))
          (z.toward hx hj tree a ho d test (not_or.mp hne).1 (not_or.mp hne).2)
      exact (lt_irrefl _ hp).elim
    exact (lt_irrefl _ h).elim

theorem pre_loss (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (hn : U ∉ b.dirs.tests p) (z : q.EditJump H J U) :
    b.away G z p ≤ pairSum x U p + ((Column.fH:ℝ) + q.loss U - 1) := by
  have hl := q.loss_nn hx (q.ordinary_final ho)
  by_cases hp : 0 < b.away G z p
  · have hh := b.to_edit G hx hj tree a hp hn
    have hn' : (0:ℝ) ≤ Column.fH := by norm_num [Column.fH]
    linarith only [hh,hl,hn']
  have hh := q.raw_deficit hx hq hj (mem_inter.mpr ⟨a.inside,ho⟩)
    (show p ∈ usable R.graph J U by rw [a.full]; simp)
  rw [face] at hh
  have h : surcharge x p ≤ (Column.fH:ℝ)-Column.f := surcharge_le p
  linarith only [hh,h,not_lt.mp hp,min_le_right (1:ℝ) (pairSum x U p)]

theorem next_loss (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (ha : b.bypass = J) (z : q.EditJump H J U) :
    b.away G z t ≤ pairSum x U t + (2*(Column.f:ℝ) + q.loss U - 1) := by
  by_cases hn : U ∈ b.dirs.tests t
  · obtain ⟨_,ht,_⟩ := q.options_mem.mp (b.dirs.tests_sub t hn)
    have hz : surcharge x t = 0 := surcharge_small (mem_filter.mp (mem_filter.mp ht).1).2.2.2.2.1
    have hh := q.raw_deficit hx hq hj (mem_inter.mpr ⟨a.inside,ho⟩)
      (show t ∈ usable R.graph J U by rw [a.full]; simp)
    rw [face,hz] at hh
    have hcap : b.away G z t ≤ (Column.f:ℝ) := by
      rw [away]
      split
      · exact Incidence.paperPolicy.nonneg
      exact b.afterDplus_cap G hx hq hj ha t
    linarith only [hcap,hh,min_le_right (1:ℝ) (pairSum x U t)]
  have hb : (Column.fH:ℝ) ≤ 2*Column.f := by norm_num [Column.fH,Column.f]
  linarith only [hb,b.pre_loss G hx hq hj tree a.flip ho hn z]

end OrientedBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.pre_loss
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.next_loss
