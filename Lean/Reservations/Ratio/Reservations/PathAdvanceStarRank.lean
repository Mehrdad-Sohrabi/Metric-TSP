import Reservations.PathAdvanceExtraPrice

/-!
# Equal coefficients for direct and contracted ranks

A star debt capped by .209 permits an equal split of the rank
coefficient. The first two-exit inequality alone then controls
the sum of ranks, with the same rebate at every marked isolate.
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

def starBill (z : ℝ) := min 0.209 (min 1 z)

theorem Orientation.equal_edge (o : q.Orientation H J)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) :
    Paths.Graphic.charge 0.993 0.993 0.209 (o.price e) ≤ q.cap e + o.bonus e := by
  refine le_trans ?_ (o.paid hx hq hj he)
  rw [Paths.Graphic.charge_eq,Paths.Graphic.charge_eq]
  have h : 0 ≤ o.price e ∧ o.price e ≤ (Column.ell:ℝ) :=
    q.height_range hx hq hj (o.fromMark e)
  apply max_le_max
  · linarith only [mul_le_mul_of_nonneg_right turnMark_limits.2.2.2.2 h.1]
  linarith only [h.2,turnMark_limits.2.2.2.1,
    show (Column.ell:ℝ) ≤ 0.292 by norm_num [Column.ell]]

theorem Orientation.equal_layer (o : q.Orientation H J) (demand : q.Assignments J S)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hm : 2 ≤ (q.isolates J \ q.marked J).card) (w : ℝ) :
    1.212*count (q.marked J) (q.height J) w ≤ 0.993*rank H (o.edges w) +
      0.993*rank (H ∪ S) (o.edges w) +
      (1.212*(q.spare H J:ℝ) + 0.438*((q.heavyClasses H J).card:ℝ)) +
      (-0.774)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have hu : 2 ≤ (q.uncounted J w).card := by
    refine hm.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have lower := o.surplus_nn demand hj.1 hh hu
  unfold surplus at lower
  have iso : count (q.isolates J ∩ q.marked J) (q.height J) w =
      ((q.countedIsolates J w).card:ℝ) := by
    have eq : ((q.isolates J ∩ q.marked J).filter fun W => w ≤ q.height J W) =
        q.countedIsolates J w := by
      ext W
      simp only [mem_filter,mem_inter,countedIsolates,counted,and_assoc]
    rw [Paths.Graphic.count,eq]
  have bound := (Int.cast_le (R:=ℝ)).mpr lower
  rw [o.rB_eq hj.1 hh w,o.rS_eq demand hj.1 hh w,iso,q.counted_total hj.1 hh w]
  push_cast at bound ⊢
  linarith only [bound,Nat.cast_nonneg (α:=ℝ) (q.uncountedHeavy J w).card]

theorem equal_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (hm : 2 ≤ (q.isolates J \ q.marked J).card)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J)) (demand : q.Assignments J S) :
    1.212*q.endHeight J + 1.986*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) +
      (∑ e ∈ S, starBill (Incidence.mass x q.U e)) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      0.354*(q.spare H J:ℝ) + 0.128*((q.heavyClasses H J).card:ℝ) := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  have hi := ht.direct_ends (α:=0.993) (β:=0.993) (k:=1.212) (C:=0.209)
    (ω:= -0.774) (d:=fun e => starBill (Incidence.mass x q.U e))
    (fee:=1.212*(q.spare H J:ℝ) + 0.438*((q.heavyClasses H J).card:ℝ))
    g o.price (q.marked J) (q.height J)
    (q.isolates J ∩ q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj.1 i) (fun i _ => q.height_range hx hq hj.1 i)
    (fun e _ => q.height_range hx hq hj.1 (o.fromMark e))
    (by norm_num) (fun e _ => q.cap_nn hx e) (fun e he => o.bonus_nn hx hq hj.1 he)
    (fun _ _ => min_le_right _ _) (fun _ _ => min_le_left _ _)
    (fun e he => o.equal_edge hx hq hj.1 he) (fun w _ _ => o.equal_layer demand hj hh hm w)
  rw [← sum_inter_add_sum_sdiff (q.marked J) (q.isolates J),inter_comm] at hi
  have a : 0 ≤ (q.spare H J:ℝ) := by exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
  have cost := mul_le_mul_of_nonneg_right (show (Column.ell:ℝ) ≤ 0.292 by norm_num [Column.ell])
    (show 0 ≤ 1.212*(q.spare H J:ℝ) + 0.438*((q.heavyClasses H J).card:ℝ) by positivity)
  unfold endHeight
  linarith only [cost,hi,o.total hx hq hj.1,a,Nat.cast_nonneg (α:=ℝ) (q.heavyClasses H J).card]

theorem equal_stars (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (hm : 2 ≤ (q.isolates J \ q.marked J).card)
    (p : Piece n → Piece n) (hp : ∀ V, p V ∈ J ∩ q.ordinary)
    (hi : I ⊆ q.isolates J \ q.marked J)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J))
    (shape : ∀ U V, (q.indexed S).Adj U V →
      U ∈ q.isolates J \ q.marked J ∧ p U = V ∨ V ∈ q.isolates J \ q.marked J ∧ p V = U)
    (free : ∀ V ∈ I, ∀ Z, ¬(q.indexed (H ∪ S)).Adj V Z) :
    1.212*q.endHeight J + 1.986*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) +
      (∑ e ∈ S, starBill (Incidence.mass x q.U e)) +
      (∑ V ∈ I, starBill (q.bond q.F (p V) V)) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J + 0.354*(q.spare H J:ℝ) +
      0.128*((q.heavyClasses H J).card:ℝ) := by
  have hb := (mem_filter.mp hj.1).1
  induction I using Finset.induction_on generalizing S with
  | empty =>
    rw [sum_empty,add_zero]
    refine equal_integral hx hq hj hh ht hm g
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
    rw [show starBill 0 = 0 by norm_num [starBill],zero_add]
    exact ih (rem.trans hi) g shape ready

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.equal_stars
