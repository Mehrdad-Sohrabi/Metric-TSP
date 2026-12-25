import Reservations.SitePaper

/-!
# Final neighbours of a primary site with small residual cost (§12)

An uncovered site can afford only a small deficit. Its best outgoing
contact must likewise be light. Combining the two restrictions shows
that both members have at least 29 distinct positive final contacts.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U : Piece n}

def activeFinal (U : Piece n) := q.final.filter fun V => 0 < R.link U V

theorem primary_final_cap (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hp : s.increase R = 0) (hu : U ∈ s.ends) :
    (∑ V ∈ q.final, R.link U V) ≤ 1+(s.trial x).z+(cutSum x U-2) := by
  have ha := (q.selected s hs).toAvailable
  have eq : (∑ V ∈ q.final ∩ s.C, R.link U V) = ∑ V ∈ q.final, R.link U V := by
    refine sum_subset inter_subset_left fun V hv hn => R.link_zero fun h => ?_
    exact hn (mem_inter.mpr ⟨hv,ha.single hp (q.after _ hs hv) hu h.symm⟩)
  have hb : (∑ V ∈ q.final ∩ s.C, R.link U V) ≤ ∑ V ∈ s.C, R.link U V :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => R.link_nn hx _ _)
  have hz : (s.trial x).z = 1 - pairSum x s.U s.V - (s.trial x).b := rfl
  linarith only [eq,hb,q.principal_links hx hs hu,(q.selected s hs).dual hu,hz]

theorem final_card_mass (hx : x ∈ subtourLP n)
    {a : ℝ} (h : ∀ V ∈ q.final, R.link U V < a) :
    (∑ V ∈ q.final, R.link U V) ≤ ((q.activeFinal U).card:ℝ) * a := by
  have eq : (∑ V ∈ q.activeFinal U, R.link U V) = ∑ V ∈ q.final, R.link U V := by
    refine sum_subset (filter_subset _ _) fun V hv nh =>
      le_antisymm (not_lt.mp fun hp => nh (mem_filter.mpr ⟨hv,hp⟩)) (R.link_nn hx _ _)
  rw [← eq]
  exact (sum_le_sum (s := q.activeFinal U)
    (fun V hv => (h V (mem_filter.mp hv).1).le)).trans_eq (by simp)

theorem diffuse_contacts (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hp : s.increase R = 0) (hz : (Column.f:ℝ) ≤ (s.trial x).z)
    (hδ : q.deficit s ≤ 0.039)
    (h : ∀ U ∈ s.ends, ∀ V ∈ q.final, R.link U V < 0.041 - q.deficit s) :
    29 ≤ (q.activeFinal s.U).card ∧ 29 ≤ (q.activeFinal s.V).card ∧
    29 ≤ q.final.card := by
  have hU : s.U ∈ s.ends := mem_insert_self ..
  have hV : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have mU := q.final_card_mass hx (h _ hU)
  have mV := q.final_card_mass hx (h _ hV)
  have hl := q.primary_final_cap hx hs hp hU
  have hr := q.primary_final_cap hx hs hp hV
  have ha := q.selected s hs
  have hu : 0 ≤ (s.trial x).left := R.child_excess hx (ha.sub ha.left)
  have hv : 0 ≤ (s.trial x).right := R.child_excess hx (ha.sub ha.right)
  change _ ≤ 1 + _ + (s.trial x).left at hl
  change _ ≤ 1 + _ + (s.trial x).right at hr
  have hf := (show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]).trans hz
  have hM : q.deficit s = 2*(1+(s.trial x).z)+(s.trial x).left+(s.trial x).right -
      ((∑ V ∈ q.final, R.link s.U V) + ∑ V ∈ q.final, R.link s.V V) := by
    rw [deficit,ite_eq_left hp,finalMass,Trial.H,mul_zero,add_zero]
    unfold load
    rw [sum_add_distrib]
  have hn : 0 ≤ q.deficit s := (q.bounded hx hs).1.trans (q.bounded hx hs).2
  have h0 : 0 ≤ 0.041 - q.deficit s := by linarith only [hδ]
  have h₁ : 29 ≤ (q.activeFinal s.U).card := by
    by_contra! hlt
    have m : ((q.activeFinal s.U).card:ℝ) ≤ 28 := by
      exact_mod_cast (show (q.activeFinal s.U).card ≤ 28 by omega)
    linarith only [hM,hr,mU,hf,hu,hn,mul_le_mul_of_nonneg_right m h0]
  have h₂ : 29 ≤ (q.activeFinal s.V).card := by
    by_contra! hlt
    have m : ((q.activeFinal s.V).card:ℝ) ≤ 28 := by
      exact_mod_cast (show (q.activeFinal s.V).card ≤ 28 by omega)
    linarith only [hM,hl,mV,hf,hv,hn,mul_le_mul_of_nonneg_right m h0]
  have h₃ : (q.activeFinal s.U).card ≤ q.final.card := card_le_card (filter_subset _ _)
  exact ⟨h₁,h₂,h₁.trans h₃⟩

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.diffuse_contacts

