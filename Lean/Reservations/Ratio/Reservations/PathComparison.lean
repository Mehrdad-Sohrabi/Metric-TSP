import Reservations.PathJoint

/-!
# Path and pair witnesses in a common parity correction
The original full graph need only be connected. Path tests resolve their
own reserved links in every closed cut. The enhanced pair tests then
close theirs in reverse deletion order.
-/
noncomputable section
namespace Reservations.Paths
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1450000

variable {n m : ℕ} {ι : Type} {G : Edges n} {c x : Vec n}

theorem joint_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (P : Incidence.Plan n m) (K R : Fin m → Label n) (hs : P.swapped K R)
    (S : Strings ι (G + copies univ K)) (U : S.Unblocked)
    (hbase : P.G = G + copies S.chosen S.reserved)
    (ho : ∀ i, Odd (crossings (P.U i) (G + copies univ K))) :
    TourAt c (cost c P.full + lpCost c x/2 -
      ((∑ i ∈ S.chosen, S.saving c x i) + ∑ i, Pair.credit P R c x i)) := by
  let D := S.chosen.disjSum (univ : Finset (Fin m))
  let saved := Sum.elim S.reserved R
  let rep := Sum.elim (S.repair c) (Pair.repair P R c)
  let shore := Sum.elim S.witness P.U
  let allow := Sum.elim S.allowed (Pair.allowed P R)
  let F := G + copies univ K
  have hF : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    rcases Multiset.mem_add.mp he with h|h
    · apply P.loopless
      rw [hbase]
      exact Multiset.mem_add.mpr (.inl h)
    obtain ⟨i,_,rfl⟩ := mem_copies.mp h
    exact P.no_loop i ((hs i).elim (fun h => .inl h.1) (fun h => .inr (.inl h.1)))
  have hr : ∀ i ∈ D, ¬ (rep i).IsDiag := by
    rintro (i|i) hi
    · have hi' := inl_mem_disjSum.mp hi
      exact S.allowed_loopless hi' (S.repair_mem c hi')
    · change ¬ (Pair.repair P R c i).IsDiag
      unfold Pair.repair
      split
      · exact P.no_loop i ((hs i).elim (fun h => .inr (.inl h.2)) (fun h => .inl h.2))
      · exact P.no_loop i (.inr (.inr rfl))
  have odd : ∀ i ∈ D, Odd (crossings (shore i) F) := by
    rintro (i|i) hi
    · exact U.odd (inl_mem_disjSum.mp hi)
    · exact ho i
  have restore (J : Labels n) :
      (support (F + J.val + copies (missed D allow J) rep)).Connected := by
    refine connected_of_closed P.connected fun A h => ?_
    obtain ⟨h,hM⟩ := closed_add.mp h
    obtain ⟨hF',hJ⟩ := closed_add.mp h
    have hMiss := closed_copies.mp hM
    have hSG := S.closed_restore c hF' hJ (by
      intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      exact hMiss (.inl i) (mem_filter.mpr ⟨inl_mem_disjSum.mpr hi,hd⟩))
    obtain ⟨hG,hK⟩ := closed_add.mp hF'
    have hP : Closed A P.G := hbase.symm ▸ closed_add.mpr ⟨hG,hSG⟩
    have hR := Pair.close_pairs P R c hs hP hK hJ (by
      intro i hi
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      exact hMiss (.inr i) (mem_filter.mpr ⟨inr_mem_disjSum.mpr hi,hd⟩))
    rw [add_assoc,← copies_swap _ _ _ _ hs]
    exact closed_add.mpr ⟨hP,closed_add.mpr ⟨hK,hR⟩⟩
  have ht := reservation hn hc hx F D saved rep shore allow (fun i => c (rep i))
    hF hr (fun _ _ => le_rfl) odd (fun J _ _ => restore J)
  have hprice : cost c (F + copies D saved) = cost c P.full := by
    unfold F Incidence.Plan.full D
    rw [hbase,add_assoc (G + copies S.chosen S.reserved),← copies_swap _ _ _ _ hs]
    simp only [cost_add,cost_copies,sum_disjSum,saved,Sum.elim_inl,Sum.elim_inr]
    ring
  have he :
      (∑ i ∈ D, (c (saved i) - c (rep i) * ∑ e ∈ cutEdges (shore i) \ allow i, x e)) =
      (∑ i ∈ S.chosen, S.saving c x i) + ∑ i, Pair.credit P R c x i := by
    rw [show D = S.chosen.disjSum univ from rfl,sum_disjSum]
    apply congrArg₂ (· + ·)
    · rfl
    · refine sum_congr rfl fun i _ => ?_
      simp only [saved,rep,shore,allow,Sum.elim_inr,Pair.repair_cost,Pair.mass,Pair.credit]
  rw [hprice,he] at ht
  exact ht

/-- A path family may be identified after the pair parity decisions are
fixed. Only the decomposition of the base graph and unblocked tests
are needed for the conditional joint comparison. -/
theorem parity_first (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (P : Incidence.Plan n m) (G : Edges n) :
    ∃ K R, P.swapped K R ∧
      ∀ S : Strings ι (G + copies univ K), S.Unblocked →
        P.G = G + copies S.chosen S.reserved →
        TourAt c (cost c P.full + lpCost c x/2 -
          ((∑ i ∈ S.chosen, S.saving c x i) + ∑ i, Pair.credit P R c x i)) := by
  obtain ⟨K,R,hs,ho⟩ := choose_pairs G P.a P.b P.U P.across P.away P.earlier univ
  have h : P.swapped K R := fun i => hs i (mem_univ _)
  exact ⟨K,R,h,fun S U he => joint_tour hn hc hx P K R h S U he (fun i => ho i (mem_univ _))⟩

end Reservations.Paths
