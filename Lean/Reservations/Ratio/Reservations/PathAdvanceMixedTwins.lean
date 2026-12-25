import Reservations.PathAdvanceMixedMarks
import Reservations.PathHeightFee

/-!
# Two direct ranks for mixed charges

Apply the integer bounds R1 before relaxing the coefficients. For
one heavy component with exactly one spare terminal the first and
second ranks cannot both take their fractional extremal values.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}
variable {S : Labels q.final.card}

theorem mixed_rank_arith (m j a k u v : ℤ)
    (hm : 0 ≤ m) (hj : 0 ≤ j) (hk : 1 ≤ k)
    (first : 0 ≤ u+v-2*(m+k)+j)
    (second : 2*(m+k)-a-j ≤ 3*v+2*(u+v-2*(m+k)+j)) :
    125*(m+a+2*k-j) ≤ 75*u+123*v+(if k ≤ a then 201*a+27*k-37 else 141*a+68*k) := by
  have loose : 125*(m+a+2*k-j) ≤
      75*u+123*v+(141*a+68*k-57*m-34*j) := by omega
  by_cases ha : k ≤ a
  case neg => rw [ite_eq_right ha]; omega
  rw [ite_eq_left ha]
  by_cases enough : 141*a+68*k-57*m-34*j ≤ 201*a+27*k-37
  · omega
  have one : k = 1 ∧ a = 1 ∧ m = 0 ∧ j = 0 := by omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := one
  by_cases small : v ≤ 0 <;> omega

def mixedFee (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n)) :=
  if ((q.heavyClasses H J).card:ℤ) ≤ q.spare H J then
    2.01*(q.spare H J:ℝ) + 0.27*((q.heavyClasses H J).card:ℝ) - 0.37
  else 1.41*(q.spare H J:ℝ) + 0.68*((q.heavyClasses H J).card:ℝ)

theorem Orientation.mixed_layer (o : q.Orientation H J) (demand : q.Assignments J S)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (t : ℝ) :
    1.25*count (q.marked J) (q.height J) t ≤
      0.75*rank H (o.edges t) + 1.23*rank (H ∪ S) (o.edges t) +
        q.mixedFee H J := by
  have hu : 2 ≤ (q.uncounted J t).card := by
    have eq : (q.uncounted J t).card = (q.terminals J).card - (q.counted J t).card :=
      card_sdiff_of_subset (q.counted_sub J t)
    have sub := card_le_card (show q.counted J t ⊆ q.marked J from filter_subset _ _)
    omega
  have r := o.R1 demand hj.1 hh hu (o.imageOK hj.1 hh demand t)
  dsimp only [surplus] at r
  have key := mixed_rank_arith ((q.countedIsolates J t).card:ℤ)
    ((q.uncountedHeavy J t).card:ℤ) _ _ (o.rB t) (o.rS S t)
    (by positivity) (by positivity) (by exact_mod_cast q.classes_positive hj.2.1 H) r.1 r.2
  have val := (Int.cast_le (R:=ℝ)).mpr key
  rw [o.rB_eq hj.1 hh t,o.rS_eq demand hj.1 hh t,q.counted_total hj.1 hh t]
  unfold mixedFee
  split_ifs at val ⊢ <;> push_cast at val ⊢ <;> linarith only [val]

theorem Orientation.mixed_two_edge (o : q.Orientation H J)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) :
    Paths.Graphic.charge 0.75 1.23 0.333 (o.price e) ≤ q.cap e + o.bonus e := by
  have first := o.mixed_edge hx hq hj he
  have old := o.paid hx hq hj he
  rw [Paths.Graphic.charge_eq] at first old ⊢
  have rate := mul_le_mul_of_nonneg_right turnMark_limits.2.2.2.2
    (show 0 ≤ o.price e from (q.height_range hx hq hj (o.fromMark e)).1)
  unfold Schedule.cap at first ⊢
  apply max_le _ ((le_max_right _ _).trans first)
  have nn : 0 ≤ o.price e := (q.height_range hx hq hj (o.fromMark e)).1
  linarith only [nn,rate,(le_max_left _ _).trans old]

def mixedMargin (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n)) :=
  if ((q.heavyClasses H J).card:ℤ) ≤ q.spare H J then
    0.598*(q.spare H J:ℝ) + 0.080*(((q.heavyClasses H J).card:ℝ)-1) - 0.0192
  else 0.412*(q.spare H J:ℝ) + 0.199*((q.heavyClasses H J).card:ℝ)

theorem two_rank_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J))
    (ht : Covers T (q.blockEdges J) H q.cap)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J)) (demand : q.Assignments J S) :
    1.25*(∑ U ∈ q.marked J, q.height J U) +
      (∑ e ∈ S, mixedDebt (Incidence.mass x q.U e)) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J + q.mixedMargin H J := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  have ht' := ht.direct (α:=0.75) (β:=1.23) (k:=1.25)
    (d:=fun e => mixedDebt (Incidence.mass x q.U e)) (C:=0.333)
    (fee:=q.mixedFee H J)
    g o.price (q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj.1 i)
    (fun e _ => q.height_range hx hq hj.1 (o.fromMark e))
    (by norm_num) (fun e _ => q.cap_nn hx e)
    (fun _ he => o.bonus_nn hx hq hj.1 he)
    (fun _ _ => min_le_right _ _) (fun _ _ => min_le_left _ _)
    (fun _ he => o.mixed_two_edge hx hq hj.1 he)
    (fun t _ _ => o.mixed_layer demand hj hh hm t)
  refine ht'.trans (add_le_add (add_le_add le_rfl (o.total hx hq hj.1)) ?_)
  have k : (1:ℝ) ≤ ((q.heavyClasses H J).card:ℝ) :=
    by exact_mod_cast q.classes_positive hj.2.1 H
  have a : 0 ≤ (q.spare H J:ℝ) :=
    by exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
  have fee : 0 ≤ q.mixedFee H J := by
    unfold mixedFee
    split
    next enough =>
      have more : ((q.heavyClasses H J).card:ℝ) ≤ (q.spare H J:ℝ) := by exact_mod_cast enough
      linarith only [more,k]
    linarith only [a,k]
  have bound := mul_le_mul_of_nonneg_right (show (Column.ell:ℝ) ≤ 0.292 by
    norm_num [Column.ell]) fee
  unfold mixedMargin
  unfold mixedFee at bound ⊢
  split_ifs at bound ⊢ <;> linarith only [bound,a,k]

theorem two_rank_stars (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (p : Piece n → Piece n) (hp : ∀ V, p V ∈ J ∩ q.ordinary)
    (hi : I ⊆ q.isolates J \ q.marked J)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J))
    (shape : ∀ U V, (q.indexed S).Adj U V →
      U ∈ q.isolates J \ q.marked J ∧ p U = V ∨ V ∈ q.isolates J \ q.marked J ∧ p V = U)
    (free : ∀ V ∈ I, ∀ Z, ¬(q.indexed (H ∪ S)).Adj V Z) :
    1.25*(∑ U ∈ q.marked J, q.height J U) +
      (∑ e ∈ S, mixedDebt (Incidence.mass x q.U e)) +
      (∑ V ∈ I, mixedDebt (q.bond q.F (p V) V)) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J + q.mixedMargin H J := by
  have hb := (mem_filter.mp hj.1).1
  induction I using Finset.induction_on generalizing S with
  | empty =>
    rw [sum_empty,add_zero]
    refine two_rank_integral hx hq hj hh ht hm g
      ⟨q.isolates J \ q.marked J,p,subset_union_right.trans g.both,?_,?_,?_,?_,shape⟩
    · exact fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
    · exact fun _ h => (mem_sdiff.mp h).2
    · exact fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2
    exact fun W _ => (mem_inter.mp (hp W)).2
  | @insert V I vn ih =>
    have vi := mem_insert_self V I
    have rem := subset_insert V I
    obtain ⟨uj,uo⟩ := mem_inter.mp (hp V)
    have ne (W) (hw : W ∈ I) : W ≠ p V := fun eq =>
      (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp (hi (rem hw))).1).1).2 (eq.symm ▸ uo)
    have ready (W) (hw : W ∈ I) := free W (rem hw)
    rw [sum_insert vn,bond]
    split
    next edge =>
      have hv := (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp (hi vi)).1).1).1
      have uv := q.strand_at (q.blocks.sub _ hb uj) (q.blocks.sub _ hb hv)
      obtain ⟨miss,sub',acyc⟩ := add_fresh_end hb g.both g.stars uj hv
        (q.indexed_le Subset.rfl edge) (.inr (free V vi))
      have newH : H ∪ insert (q.strand (p V) V) S = insert (q.strand (p V) V) (H ∪ S) := by
        ext e
        simp only [mem_union,mem_insert]
        tauto
      have gg : Setting (q.blockEdges J) H (insert (q.strand (p V) V) S) (q.directEdges H J) := by
        refine ⟨g.graph,?_,?_,?_,?_⟩
        · rw [newH]
          exact union_subset (insert_subset sub' g.both) g.direct
        · refine disjoint_left.mpr fun e he he' => ?_
          rcases mem_insert.mp he' with rfl|h
          · exact miss (mem_union_left _ he)
          exact disjoint_left.mp g.distinct he h
        · rw [newH]
          refine disjoint_left.mpr fun e he he' => ?_
          rcases mem_insert.mp he with rfl|h
          · obtain ⟨_,_,U,hu,W,_,no,eq⟩ := mem_filter.mp he'
            rcases Sym2.eq_iff.mp (uv.symm.trans eq) with h|h
            · exact (mem_sdiff.mp (q.mark_terminal_base J hu)).2 (h.1 ▸ uo)
            exact no (h.1 ▸ uo)
          exact disjoint_left.mp g.separate h he'
        rwa [newH]
      have side : ∀ U Y, (q.indexed (insert (q.strand (p V) V) S)).Adj U Y →
          U ∈ q.isolates J \ q.marked J ∧ p U = Y ∨ Y ∈ q.isolates J \ q.marked J ∧ p Y = U := by
        rintro U Y ⟨i,j,rfl,rfl,adj⟩
        rcases mem_insert.mp (edgeGraph_adj.mp adj).1 with eq|old
        · have mapped := congrArg (Sym2.map q.U) eq
          rw [uv,Sym2.map_mk] at mapped
          rcases Sym2.eq_iff.mp mapped with left|right
          · rw [left.1,left.2]
            exact .inr ⟨hi vi,rfl⟩
          rw [right.1,right.2]
          exact .inl ⟨hi vi,rfl⟩
        exact shape _ _ (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨old,adj.ne⟩))
      have ext := ih (rem.trans hi) gg side (by
        rw [newH]
        exact fun W hw => fresh_after_insert hb uj hv (ready W hw) (ne W hw)
          (fun eq => vn (eq ▸ hw)))
      rw [sum_insert (show q.strand (p V) V ∉ S from fun h => miss (mem_union_right _ h)),
        q.oriented_mass uv] at ext
      linarith only [ext]
    rw [show mixedDebt 0 = 0 by norm_num [mixedDebt],zero_add]
    exact ih (rem.trans hi) g shape ready

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.two_rank_stars
