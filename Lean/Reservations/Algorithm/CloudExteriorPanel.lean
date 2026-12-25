import CloudExteriorRepair
import CloudExteriorNumbers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A panel with a concrete removal list and a concrete replacement
list. The panel is chosen before any of the seven positions. -/
namespace Reservations.Exterior.Code
open Finset TSPGap RecursiveTSP.Pricing Trees Exchange Paper.Flex Paper.Cable Paper.SmallCut
open MetricTSP (edgePairs edgeVec)
set_option maxHeartbeats 1250000
set_option maxRecDepth 7700
variable {n : ℕ} {c x : Vec (n+1)}

theorem Ordered.append {m : ℕ} {G H : Edges m} {X Y : List Pair}
    (left : Ordered G X) (right : Ordered H Y) : Ordered (G + H) (X ++ Y) := by
  obtain ⟨u,rfl,rfl⟩ := left
  obtain ⟨v,rfl,rfl⟩ := right
  exact ⟨u ++ v,rfl,List.map_append⟩

theorem Ordered.filter {m : ℕ} {G : Edges m} {X : List Pair} {F : Finset (Label m)}
    {test : Pair → Bool} (data : Ordered G X) (h : Renders test F) :
    Ordered (G.filter (· ∈ F)) (X.filter test) := by
  obtain ⟨u,rfl,rfl⟩ := data
  rw [List.filter_map]
  refine ⟨_,?_,rfl⟩
  have eq : test ∘ code = fun e => decide (e ∈ F) := by
    funext e
    exact Bool.eq_iff_iff.mpr (by rw [Function.comp_apply,h e,decide_eq_true_eq])
  rw [eq]
  rfl

def repairs (n : ℕ) (cs : List ℚ) (R Q : Cell) (s r : ℚ) (book : List Pair) :=
  sideRepair n cs Q s book ++ sideRepair n cs (rest R Q) ((1+r)*s) book

variable {cs : List ℚ} {R Q : Cell} {s r : ℚ} {book : List Pair}
  {T : Sample n} {i j : RootLabel n}

theorem panel_spec (d : Candidate c x)
    (data : Ordered (sampled T i j) book) (costs : edgeVec (n+1) cs = c)
    (hp : members (n+1) R = d.P.image Fin.castSucc)
    (hu : members (n+1) Q = d.U.image Fin.castSucc)
    (hs : (s:ℝ) = d.s) (hr : (r:ℝ) = d.ρ)
    (ht : InducesTreeOn d.P T.val) :
    ∃ t : Panel (sampled T i j) (firstAttachment T i)
      (d.P.image Fin.castSucc) (d.U.image Fin.castSucc) c d.s d.ρ
      (deficit T.val (d.P \ d.U)),
      Ordered t.L.val (book.filter (inward R Q)) ∧ Ordered t.A (repairs n cs R Q s r book) := by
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
  have hbq : members (n+1) (rest R Q) = (d.P \ d.U).image Fin.castSucc := by
    rw [rest_eq,hp,hu]
    exact hdiff
  obtain ⟨A,aid,ha,hca,hga,hra⟩ := side_spec (s:=s) data costs hu hleft (hs.symm ▸ d.low)
  obtain ⟨B,bid,hb,hcb,hgb,hrb⟩ := side_spec (s:=(1+r)*s) data costs hbq (d.right.image _)
    (by rw [Rat.cast_mul,Rat.cast_add,Rat.cast_one,hs,hr]; exact d.high)
  rw [hs] at ha
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_one,hs,hr,←hdiff] at hb
  rw [←hdiff] at hcb hgb hrb
  change A.card ≤ deficit W U at hca
  change B.card ≤ deficit W (P \ U) at hcb
  have removed : Ordered L.val (book.filter (inward R Q)) := by
    have h := data.filter (inward_renders (n+1) R Q)
    rw [hp,hu,←attached_eq,Multiset.filter_add] at h
    have off : j.val ∉ inner P U := fun hm => root_outside d.P j (mem_inter.mp hm).2
    rw [Multiset.filter_singleton,ite_eq_right off,show (∅ : Edges (n+1)) = 0 from rfl,add_zero] at h
    have eq : L = W.filter (· ∈ inner P U) := by
      ext e
      simp only [L,mem_filter,mem_inter,and_comm]
    rw [eq]
    exact h
  have hcount : L.card = deficit W U + deficit W (P \ U) + 1 :=
    crossing_count hW hsubset hleft hright
  have hdef : deficit W (P \ U) = deficit T.val (d.P \ d.U) := by
    rw [hdiff]
    exact attached_deficit T i _
  refine ⟨⟨L,A.val+B.val,sampled_spans T i j d.P ht,?_,?_,?_,?_,?_,?_,card_pos.mp (by omega),?_,?_,?_⟩,removed,aid.append bid⟩
  · rw [hall]
    exact le_add_self
  · exact fun f hf => (mem_inter.mp hf).1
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
  · intro Q hq hside ht' f hf hi
    rcases hside with hleft|hright
    · rcases Multiset.mem_add.mp hf with h|h
      · exact hga Q hleft ht' f (mem_val.mp h) hi
      · exact disjoint_left.mp (disjoint_internalEdges disjoint_sdiff_self_right)
          (internalEdges_mono hleft hi) (mem_filter.mp (hb (mem_val.mp h))).1
    · have hsub : Q ⊆ P \ U := fun a ha =>
        mem_sdiff.mpr ⟨hq ha,fun hu => disjoint_left.mp hright ha hu⟩
      rcases Multiset.mem_add.mp hf with h|h
      · exact disjoint_left.mp (disjoint_internalEdges disjoint_sdiff_self_right)
          (mem_filter.mp (ha (mem_val.mp h))).1 (internalEdges_mono hsub hi)
      · exact hgb Q hsub ht' f (mem_val.mp h) hi
  · intro e hei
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
  · have hcostA := (repair_cost ha).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hca) d.base)
    have hs : 0 ≤ (1+d.ρ)*d.s := mul_nonneg (add_nonneg zero_le_one d.extra) d.base
    have hcostB := (repair_cost hb).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcb) hs)
    rw [cost_add,hcount,← hdef]
    push_cast
    linarith only [hcostA,hcostB]
  · intro h
    have heA : A = ∅ := card_eq_zero.mp (by omega)
    have heB : B = ∅ := card_eq_zero.mp (by omega)
    exact ⟨by simp [heA,heB],by omega⟩
  · exact fun f hf => d.floor f (mem_inter.mp hf).1

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.panel_spec
