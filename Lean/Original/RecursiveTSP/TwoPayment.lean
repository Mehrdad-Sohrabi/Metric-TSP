import RecursiveTSP.BlockTypes
import TSPGap.MatchingSetup

/-!
# The exceptional two-terminal blocks

A terminal in an exceptional block has two ordinary usable neighbors.
The block therefore consumes at least 1.6 of that terminal's cut mass.
The cut of the union pays for each proper block after capping the two
terminal payments. We count each ordinary vertex once, and charge at
most twice the excess at each terminal.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) {U A B : Shore n} {J K : Finset (Shore n)}

theorem joint_cut (hj : J ⊆ q.survive) :
    cutSum x (J.biUnion id) =
      ∑ U ∈ J, (cutSum x U - ∑ V ∈ J.erase U, pairSum x U V) := by
  have hsep : (J : Set (Shore n)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => R.children_disjoint
      (q.survive_sub (hj ha)) (q.survive_sub (hj hb)) hne
  rw [cutSum_biUnion_eq x J hsep,sum_sub_distrib]; rfl

theorem internal_loss (hx : x ∈ subtourLP n) (hn : q.neighbors U ⊆ J) :
    cutSum x U - (∑ V ∈ J.erase U, pairSum x U V) ≤ q.loss U := by
  apply sub_le_sub_left
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun V _ _ => pairSum_nonneg hx.1 _ _)
  intro V hv
  exact mem_erase.mpr ⟨(q.neighbors_mem hv).2.ne.symm,hn hv⟩

theorem two_payment (hx : x ∈ subtourLP n)
    (hA : A ∈ J) (hB : B ∈ J) (hne : A ≠ B) (hj : J ⊆ q.survive)
    (hn : ∀ U ∈ (J.erase A).erase B, q.neighbors U ⊆ J)
    (ha : 1.6 ≤ ∑ U ∈ J.erase A, pairSum x A U)
    (hb : 1.6 ≤ ∑ U ∈ J.erase B, pairSum x B U)
    (hp : J.biUnion id ≠ univ) :
    1 ≤ min 1 (cutSum x A - 2) + min 1 (cutSum x B - 2) +
      ∑ U ∈ (J.erase A).erase B, q.loss U := by
  have hA' := q.survive_sub (hj hA)
  obtain ⟨a,ha'⟩ := (R.mem_children.mp hA').1.nonempty
  have h := hx.2.2 _ ⟨a,mem_biUnion.mpr ⟨A,hA,ha'⟩⟩ hp
  have hb' : B ∈ J.erase A := mem_erase.mpr ⟨hne.symm,hB⟩
  rw [q.joint_cut hj,← add_sum_erase _ _ hA,← add_sum_erase _ (fun U => cutSum x U - ∑ V ∈ J.erase U, pairSum x U V) hb'] at h
  have h₁ := sum_le_sum (fun U hu => q.internal_loss hx (hn U hu))
  have h₂ : 0 ≤ ∑ U ∈ (J.erase A).erase B, q.loss U :=
    sum_nonneg fun _ hu => q.loss_nn hx (hj (mem_of_mem_erase (mem_of_mem_erase hu)))
  have h₃ := R.child_excess hx hA'
  have h₄ := R.child_excess hx (q.survive_sub (hj hB))
  simp only [min_def]
  split_ifs <;> linarith

variable (D : Decomposition R.graph q.survive)

def shorts := D.blocks.filter q.short

theorem short_terminal (hx : x ∈ subtourLP n) (hJ : J ∈ q.shorts D)
    (hU : U ∈ J \ q.ordinary) : 1.6 ≤ ∑ V ∈ J.erase U, pairSum x U V := by
  obtain ⟨hj,hs,-,hmiss⟩ := mem_filter.mp hJ
  have hc : Biconnected R.graph J :=
    (D.cases _ hj).resolve_left fun h => by have := h.1; omega
  have hu := (mem_sdiff.mp hU).1
  have hsub : usable R.graph J U ⊆ J.erase U :=
    fun _ hv => mem_erase.mpr ⟨(mem_usable.mp hv).2.1.ne.symm,(mem_usable.mp hv).1⟩
  have hz (V) (hv : V ∈ usable R.graph J U) : 0.8 ≤ pairSum x U V := by
    have hvJ := (mem_usable.mp hv).1
    have ho : V ∈ q.ordinary := by_contra fun h =>
      hmiss _ hU _ (mem_sdiff.mpr ⟨hvJ,h⟩) hv
    obtain ⟨_,he,hl⟩ := q.ordinary_data ho
    rw [pairSum_comm]
    exact (q.ordinary_estimate hx (D.sub _ hj) hc hvJ (q.ordinary_neighbors D hj hvJ ho)
      he hl (usable_symm hu hv)).2.le
  refine le_trans ?_ ((sum_le_sum hz).trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun V _ _ => pairSum_nonneg hx.1 U V)))
  rw [sum_const,nsmul_eq_mul]
  have hh : (2:ℝ) ≤ (usable R.graph J U).card := by exact_mod_cast hc.two hu
  linarith only [hh]

theorem short_pay (hx : x ∈ subtourLP n) (hJ : J ∈ q.shorts D) :
    1 ≤ (∑ U ∈ J \ q.ordinary, min 1 (cutSum x U - 2)) +
      (∑ U ∈ J ∩ q.ordinary, q.loss U) + (if J.biUnion id = univ then (1:ℝ) else 0) := by
  obtain ⟨hj,hs,ht,-⟩ := mem_filter.mp hJ
  have hsub := D.sub _ hj
  split
  · have h₁ : 0 ≤ ∑ U ∈ J \ q.ordinary, min 1 (cutSum x U - 2) :=
      sum_nonneg fun _ hu => le_min zero_le_one
        (R.child_excess hx (q.survive_sub (hsub (mem_sdiff.mp hu).1)))
    have h₂ : 0 ≤ ∑ U ∈ J ∩ q.ordinary, q.loss U :=
      sum_nonneg fun _ hu => q.loss_nn hx (hsub (mem_inter.mp hu).1)
    linarith only [h₁,h₂]
  rename_i hp
  obtain ⟨A,B,hne,he⟩ := card_eq_two.mp ht
  have ha : A ∈ J \ q.ordinary := he.symm ▸ mem_insert_self _ _
  have hb : B ∈ J \ q.ordinary := by rw [he]; simp
  have hh : J ∩ q.ordinary = (J.erase A).erase B := by
    ext U
    have h : U ∈ J \ q.ordinary ↔ U ∈ ({A,B} : Finset _) := by rw [he]
    simp only [mem_inter,mem_erase,mem_sdiff,mem_insert,mem_singleton] at h ⊢
    tauto
  rw [he,sum_pair hne,hh,add_zero]
  refine q.two_payment hx (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hne hsub ?_
    (q.short_terminal D hx hJ ha) (q.short_terminal D hx hJ hb) hp
  intro U hu
  rw [← hh] at hu
  exact q.ordinary_neighbors D hj (mem_inter.mp hu).1 (mem_inter.mp hu).2

def terminalBlocks (U : Shore n) := (q.shorts D).filter fun J => U ∈ J \ q.ordinary

theorem sum_to_others (hx : x ∈ subtourLP n) (hu : U ∈ q.survive)
    (hj : J ⊆ q.survive) (hn : U ∉ J) :
    (∑ V ∈ J, pairSum x U V) ≤ cutSum x U := by
  have hsep : (J : Set (Shore n)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => R.children_disjoint
      (q.survive_sub (hj ha)) (q.survive_sub (hj hb)) hne
  have hsub : J.biUnion id ⊆ Uᶜ := by
    intro v hv
    obtain ⟨V,hV,hv⟩ := mem_biUnion.mp hv
    exact mem_compl.mpr fun h => disjoint_left.mp
      (R.children_disjoint (q.survive_sub hu) (q.survive_sub (hj hV))
        (fun he => hn (he.symm ▸ hV))) h hv
  rw [cutSum_eq_pairSum]
  refine le_trans ?_ (Geometry.mass_mono hx (Subset.refl U) hsub)
  rw [pairSum_comm x U (J.biUnion id), pairSum_biUnion_left x J U hsep]
  exact le_of_eq (sum_congr rfl fun V _ => pairSum_comm x U V)

theorem terminal_mass (hx : x ∈ subtourLP n) (hu : U ∈ q.survive) :
    1.6 * (q.terminalBlocks D U).card ≤ cutSum x U := by
  have hmem {J} (hJ : J ∈ q.terminalBlocks D U) : J ∈ D.blocks ∧ U ∈ J :=
    ⟨(mem_filter.mp (mem_filter.mp hJ).1).1,(mem_sdiff.mp (mem_filter.mp hJ).2).1⟩
  have hsep : (q.terminalBlocks D U : Set (Finset (Shore n))).PairwiseDisjoint
      (fun J => J.erase U) := by
    intro J hj K hk hne
    obtain ⟨hj,huj⟩ := hmem hj
    obtain ⟨hk,huk⟩ := hmem hk
    refine disjoint_left.mpr ?_
    intro V hV hV'
    exact (mem_erase.mp hV).1 (card_le_one.mp (D.meet J hj K hk hne) V
      (mem_inter.mpr ⟨mem_of_mem_erase hV,mem_of_mem_erase hV'⟩) U
      (mem_inter.mpr ⟨huj,huk⟩))
  let S := (q.terminalBlocks D U).biUnion (fun J => J.erase U)
  have hs : S ⊆ q.survive := by
    intro V hv
    obtain ⟨J,hj,hv⟩ := mem_biUnion.mp hv
    exact D.sub J (hmem hj).1 (mem_of_mem_erase hv)
  have hn : U ∉ S := by
    intro h
    obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    exact (mem_erase.mp h).1 rfl
  refine le_trans ?_ (q.sum_to_others hx hu hs hn)
  unfold S
  rw [sum_biUnion hsep,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun J hj => q.short_terminal D hx (mem_filter.mp hj).1 (mem_filter.mp hj).2

theorem terminal_sum (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.shorts D, ∑ U ∈ J \ q.ordinary, min 1 (cutSum x U - 2)) ≤
      2 * (q.E₀ + q.E₁) := by
  have h (J) (hj : J ∈ q.shorts D) :
      (∑ U ∈ J \ q.ordinary, min 1 (cutSum x U - 2)) =
        ∑ U ∈ q.survive, if U ∈ J \ q.ordinary then min 1 (cutSum x U - 2) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show J \ q.ordinary ⊆ q.survive from sdiff_subset.trans (D.sub _ (mem_filter.mp hj).1))]
  rw [sum_congr rfl h,sum_comm,q.E_eq,mul_sum]
  refine sum_le_sum fun U hu => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine terminal_bound (R.child_excess hx (q.survive_sub hu)) ?_
  rw [show 2 + (cutSum x U - 2) = cutSum x U by ring]
  exact q.terminal_mass D hx hu

theorem ordinary_sum (hx : x ∈ subtourLP n) :
    (∑ J ∈ q.shorts D, ∑ U ∈ J ∩ q.ordinary, q.loss U) ≤ q.QO q.Y := by
  have hsep : (q.shorts D : Set (Finset (Shore n))).PairwiseDisjoint
      (fun J => J ∩ q.ordinary) := by
    intro J hj K hk hn
    refine disjoint_left.mpr fun U hu hu' => hn (q.ordinary_unique D
      (mem_filter.mp hj).1 (mem_filter.mp hk).1 (mem_inter.mp hu).1
      (mem_inter.mp hu').1 (mem_inter.mp hu).2)
  have hs : (q.shorts D).biUnion (fun J => J ∩ q.ordinary) ⊆ q.ordinary := by
    intro U hu
    obtain ⟨J,_,hu⟩ := mem_biUnion.mp hu
    exact (mem_inter.mp hu).2
  rw [← sum_biUnion hsep]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ hu _ =>
    q.loss_nn hx (q.unexposed_safe (q.ordinary_data hu).1).1)).trans_eq ?_
  exact sum_congr rfl fun _ hu => (min_eq_left (q.ordinary_data hu).2.2).symm

theorem full_sum (r : Fin n) :
    (∑ J ∈ q.shorts D, if J.biUnion id = univ then (1:ℝ) else 0) ≤ R.rootFlag r := by
  let S := (q.shorts D).filter fun J => J.biUnion id = univ
  have full {J} (hj : J ∈ S) : J = q.survive ∧ r ∈ R.P := by
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    have hs := D.sub _ (mem_filter.mp hj).1
    have hh (v : Fin n) : ∃ V ∈ J, v ∈ V := mem_biUnion.mp (show v ∈ J.biUnion id by rw [h]; simp)
    obtain ⟨U,hu,hr⟩ := hh r
    refine ⟨Subset.antisymm hs ?_,(R.mem_children.mp (q.survive_sub (hs hu))).2 hr⟩
    intro V hv
    obtain ⟨v,hv'⟩ := (R.mem_children.mp (q.survive_sub hv)).1.nonempty
    obtain ⟨W,hw,hw'⟩ := hh v
    have he : V = W := by_contra fun hn =>
      disjoint_left.mp (R.children_disjoint (q.survive_sub hv) (q.survive_sub (hs hw)) hn) hv' hw'
    exact he.symm ▸ hw
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change (S.card : ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with he | ⟨J,hj⟩
  · rw [he,card_empty,Nat.cast_zero,rootFlag]
    split <;> norm_num
  rw [rootFlag,ite_eq_left (full hj).2]
  have h : S.card ≤ 1 := card_le_one.mpr
    (fun _ hK _ hL => (full hK).1.trans (full hL).1.symm)
  exact_mod_cast h

theorem two_terminals (hx : x ∈ subtourLP n) (r : Fin n) :
    (q.h D : ℝ) ≤ q.QO q.Y + 2*(q.E₀ + q.E₁) + R.rootFlag r := by
  have h := sum_le_sum fun J hj => q.short_pay D hx (J := J) hj
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at h
  change ((q.shorts D).card : ℝ) ≤ _
  linarith only [h,q.terminal_sum D hx,q.ordinary_sum D hx,q.full_sum D r]

end RecursiveTSP.Price.Grid.Region.Schedule
