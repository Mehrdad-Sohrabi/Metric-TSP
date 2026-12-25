import Reservations.SingleExit

/-!
# A local exterior edit with a separate price certificate

The multiset L contains exactly the sampled interior crossings of the
selected child. The multiset A consists of the two repair forests. Their
spanning certificate uses only retained edges within this region, so it
survives simultaneous edits of disjoint regions.
-/
noncomputable section
namespace Reservations.Exterior.Trees.Candidate
open TSPGap Finset Exchange RecursiveTSP.Pricing
variable {n : ℕ} {c x : Vec (n+1)} (d : Candidate c x)

private theorem restrict_spanning {m : ℕ} (P : Shore m) (F A : Edges m) (e : Label m)
    (h : Spans (F + A + {e}) P) :
    Spans (F.filter (fun f => f ∈ internalEdges P) + A + {e}) P := by
  intro u hu v hv
  apply (h u hu v hv).mono
  intro a b hab
  have hi : s(a,b) ∈ internalEdges P := hab.1.2
  have hm : s(a,b) ∈ F + A + {e} := hab.1.1
  refine ⟨⟨?_,hi⟩,hab.ne⟩
  change s(a,b) ∈ F.filter (fun f => f ∈ internalEdges P) + A + {e}
  simp only [Multiset.mem_add, Multiset.mem_filter, hi, and_true] at hm ⊢
  exact hm

/-- The local reconnection and its price do not require an exit parity test. -/
theorem local_edit_core (T : Sample n) (i j : RootLabel n)
    (ht : InducesTreeOn d.P T.val) :
    let P := d.P.image Fin.castSucc
    let U := d.U.image Fin.castSucc
    ∃ (L A : Edges (n+1)) (e : Label (n+1)),
      L ≤ sampled T i j ∧
      (∀ f ∈ L, f ∈ inner P U) ∧
      (∀ f ∈ sampled T i j - L, f ∉ inner P U) ∧
      (∀ f ∈ A, f ∈ internalEdges P ∧ f ∉ inner P U) ∧
      e ∈ inner P U ∧
      Spans (((sampled T i j - L).filter (fun f => f ∈ internalEdges P)) + A + {e}) P ∧
      cost c (A+{e}) + d.reduction T ≤ cost c L + c e * (1-d.b) := by
  let P := d.P.image Fin.castSucc
  let U := d.U.image Fin.castSucc
  let W := firstAttachment T i
  have hW : InducesTreeOn P W := attached_induces T i d.P ht
  have hsubset : U ⊆ P := image_subset_image d.sub
  have hdiff : P \ U = (d.P \ d.U).image Fin.castSucc :=
    (image_sdiff d.P d.U (Fin.castSucc_injective n)).symm
  have hleft : U.Nonempty := d.left.image Fin.castSucc
  have hright : (P \ U).Nonempty := hdiff.symm ▸ (d.right.image Fin.castSucc)
  have hhigh : Available c ((1+d.ρ)*d.s) (P \ U) := by rw [hdiff]; exact d.high
  let L := inner P U ∩ W
  let K := W \ L
  have hsplit : K.val + L.val = W.val := by
    have hs : K.disjUnion L (show Disjoint K L from disjoint_sdiff_self_left) = W := by
      rw [disjUnion_eq_union]
      exact sdiff_union_of_subset inter_subset_right
    exact congrArg Finset.val hs
  have hall : sampled T i j = K.val + {j.val} + L.val := by
    rw [← attached_eq, add_right_comm K.val, hsplit]
  have hremain : sampled T i j - L.val = K.val + {j.val} := by
    rw [hall, add_tsub_cancel_right]
  obtain ⟨A,ha,hca,hra⟩ := complete_side hW.1 U hleft d.s d.low
  obtain ⟨B,hb,hcb,hrb⟩ := complete_side hW.1 (P \ U) hright _ hhigh
  have hcount : L.card = deficit W U + deficit W (P \ U) + 1 :=
    crossing_count hW hsubset hleft hright
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < L.card by omega)
  have hei := (mem_inter.mp he).1
  refine ⟨L.val,A.val+B.val,e,?_,?_,?_,?_,hei,?_,?_⟩
  · rw [hall]
    exact le_add_self
  · exact fun f hf => (mem_inter.mp (mem_val.mp hf)).1
  · rw [hremain]
    intro f hf hi
    rcases Multiset.mem_add.mp hf with hk | hj
    · obtain ⟨hw,hnot⟩ := mem_sdiff.mp (mem_val.mp hk)
      exact hnot (mem_inter.mpr ⟨hi,hw⟩)
    · obtain rfl := Multiset.mem_singleton.mp hj
      exact root_outside d.P j (mem_inter.mp hi).2
  · intro f hf
    rcases Multiset.mem_add.mp hf with h | h
    · have hin := (mem_filter.mp (ha (mem_val.mp h))).1
      exact ⟨internalEdges_mono hsubset hin,
        fun h' => side_no_cross (.inl Subset.rfl) hin (mem_inter.mp h').1⟩
    · have hin := (mem_filter.mp (hb (mem_val.mp h))).1
      exact ⟨internalEdges_mono sdiff_subset hin,
        fun h' => side_no_cross (.inr disjoint_sdiff_self_left) hin (mem_inter.mp h').1⟩
  · apply restrict_spanning
    rw [hremain]
    let G := K.val + {j.val} + (A.val + B.val) + {e}
    have keep (f) (hf : f ∈ W) (hn : f ∉ inner P U) : f ∈ G := by
      have hk : f ∈ K := mem_sdiff.mpr ⟨hf,fun hl => hn (mem_inter.mp hl).1⟩
      simp [G,hk]
    have sa : Spans G U := by
      refine retained_side _ hsubset (.inl Subset.rfl) ha hra keep ?_
      intro f hf; simp [G,hf]
    have sb : Spans G (P \ U) := by
      refine retained_side _ sdiff_subset (.inr disjoint_sdiff_self_left) hb hrb keep ?_
      intro f hf; simp [G,hf]
    exact join_sides hsubset hei (by simp) sa sb
  · have hcostL : c e + ((deficit W U : ℝ) + deficit W (P \ U)) * d.s ≤ cost c L.val := by
      have hcard : (L.erase e).card = deficit W U + deficit W (P \ U) := by
        have := card_erase_add_one he
        omega
      have hsum : ∑ _ ∈ L.erase e, d.s ≤ ∑ f ∈ L.erase e, c f :=
        sum_le_sum fun f hf => d.floor _ (mem_inter.mp (mem_of_mem_erase hf)).1
      rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_add] at hsum
      rw [cost, ← sum_eq_multiset_sum, ← add_sum_erase _ _ he]
      exact add_le_add_right hsum _
    have hcostA := (repair_cost ha).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hca) d.base)
    have hs : 0 ≤ (1+d.ρ)*d.s := mul_nonneg (add_nonneg zero_le_one d.extra) d.base
    have hcostB := (repair_cost hb).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcb) hs)
    have hdef : deficit W (P \ U) = deficit T.val (d.P \ d.U) := by
      rw [hdiff]
      exact attached_deficit T i _
    have hgain : d.s * (1 - d.b) ≤ c e * (1 - d.b) :=
      mul_le_mul_of_nonneg_right (d.floor _ hei) (sub_nonneg.mpr d.exterior)
    rw [cost_add, cost_add, show cost c {e} = c e by simp [cost], reduction, ← hdef]
    linarith only [hcostA,hcostB,hcostL,hgain]

set_option linter.unusedVariables false in
/-- Specialization to the hypotheses at a single-exit proposal. The metric
and singleton assumptions are used only after the local edits are combined. -/
theorem local_edit (hc : IsMetric c) (T : Sample n) (i j : RootLabel n)
    (ht : InducesTreeOn d.P T.val) (hsole : d.exits T i j = 1) :
    let P := d.P.image Fin.castSucc
    let U := d.U.image Fin.castSucc
    ∃ (L A : Edges (n+1)) (e : Label (n+1)),
      L ≤ sampled T i j ∧
      (∀ f ∈ L, f ∈ inner P U) ∧
      (∀ f ∈ sampled T i j - L, f ∉ inner P U) ∧
      (∀ f ∈ A, f ∈ internalEdges P ∧ f ∉ inner P U) ∧
      e ∈ inner P U ∧
      Spans (((sampled T i j - L).filter (fun f => f ∈ internalEdges P)) + A + {e}) P ∧
      cost c (A+{e}) + d.reduction T ≤ cost c L + c e * (1-d.b) :=
  d.local_edit_core T i j ht

end Reservations.Exterior.Trees.Candidate
end
