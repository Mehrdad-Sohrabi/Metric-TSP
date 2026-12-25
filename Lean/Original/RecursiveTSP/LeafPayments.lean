import RecursiveTSP.BlockTypes
import RecursiveTSP.BlockCounts

/-! The cut inequalities on a leaf block with and without its articulation. -/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) (D : Decomposition R.graph q.survive)
  {U V : Shore n} {J K : Finset (Shore n)}

def chunk (J : Finset (Shore n)) := (D.single J).biUnion id

def lost (J : Finset (Shore n)) := ∑ U ∈ D.single J, q.loss U

private theorem child_disjoint {L : Finset (Shore n)} (hl : L ⊆ q.survive) :
    (L : Set (Shore n)).PairwiseDisjoint id :=
  fun _ ha _ hb hne => R.children_disjoint (q.survive_sub (hl ha)) (q.survive_sub (hl hb)) hne

private theorem outside_chunk (hJ : J ∈ D.blocks) (hU : U ∈ q.survive) (hu : U ∉ D.single J) :
    Disjoint U (q.chunk D J) := by
  refine disjoint_left.mpr ?_
  intro w hw hw'
  obtain ⟨W,hm,hw'⟩ := mem_biUnion.mp hw'
  exact disjoint_left.mp (R.children_disjoint (q.survive_sub hU)
    (q.survive_sub (D.single_sub hJ hm)) (fun h => hu (h.symm ▸ hm))) hw hw'

private theorem shared_not_single (hs : U ∈ D.shared J) : U ∉ D.single J :=
  fun h => (mem_filter.mp h).2.not_ge (mem_filter.mp hs).2

theorem chunk_disjoint :
    (D.blocks : Set (Finset (Shore n))).PairwiseDisjoint (q.chunk D) := by
  intro J hJ K hK hne
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨U,hu,hv⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (q.outside_chunk D hK (D.single_sub hJ hu)
    (disjoint_left.mp (D.single_disjoint hJ hK hne) hu)) hv hv'

private theorem chunk_nonempty (hJ : J ∈ D.blocks) (h : D.shared J = {U}) :
    (q.chunk D J).Nonempty := by
  have hn : (D.single J).Nonempty := by
    by_contra hh
    have hs := D.vertex_split J
    rw [not_nonempty_iff_eq_empty.mp hh,h,empty_union] at hs
    have he := D.at_least_two hJ
    rw [hs,card_singleton] at he
    omega
  obtain ⟨V,hV⟩ := hn
  obtain ⟨v,hv⟩ := (R.mem_children.mp (q.survive_sub (D.single_sub hJ hV))).1.nonempty
  exact ⟨v,mem_biUnion.mpr ⟨V,hV,hv⟩⟩

private theorem chunk_proper (hJ : J ∈ D.blocks) (h : D.shared J = {U}) :
    q.chunk D J ∪ U ≠ univ := by
  have hs : U ∈ D.shared J := h.symm ▸ mem_singleton_self _
  obtain ⟨hu,hdeg⟩ := mem_filter.mp hs
  have hsome : ∃ K ∈ D.blocks, U ∈ K ∧ K ≠ J := by
    by_contra! hn
    have hh : D.degree U ≤ 1 := card_le_one.mpr fun K hK L hL =>
      (hn K (mem_filter.mp hK).1 (mem_filter.mp hK).2).trans
        (hn L (mem_filter.mp hL).1 (mem_filter.mp hL).2).symm
    omega
  obtain ⟨K,hK,hv,hne⟩ := hsome
  have hsome' : ∃ W ∈ K, W ∉ J := by
    by_contra! hn
    have hh := D.meet K hK J hJ hne
    rw [inter_eq_left.mpr (show K ⊆ J from fun w hw => hn w hw)] at hh
    have := D.at_least_two hK
    omega
  obtain ⟨W,hW,hn⟩ := hsome'
  have hw := D.sub K hK hW
  have hd := q.outside_chunk D hJ hw (fun hs => hn (mem_filter.mp hs).1)
  have hd' := R.children_disjoint (q.survive_sub hw) (q.survive_sub (D.sub J hJ hu))
    (fun he => hn (he.symm ▸ hu))
  obtain ⟨w,hw⟩ := (R.mem_children.mp (q.survive_sub hw)).1.nonempty
  intro he
  exact disjoint_left.mp (disjoint_union_right.mpr ⟨hd,hd'⟩) hw (he.symm ▸ mem_univ _)

private theorem chunk_lower (hx : x ∈ subtourLP n) (hJ : J ∈ D.blocks)
    (h : D.shared J = {U}) :
    pairSum x (q.chunk D J) (q.chunk D J ∪ U)ᶜ ≤ q.lost D J := by
  let X := q.chunk D J ∪ U
  have hsub {W : Shore n} (hw : W ∈ J) : W ⊆ X := by
    rw [D.vertex_split J,h,mem_union,mem_singleton] at hw
    rcases hw with hs | rfl
    · exact fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨W,hs,h⟩)
    · exact subset_union_right
  have he : pairSum x (q.chunk D J) Xᶜ = ∑ W ∈ D.single J, pairSum x W Xᶜ := by
    unfold pairSum chunk
    exact sum_biUnion (q.child_disjoint (D.single_sub hJ))
  change pairSum x (q.chunk D J) Xᶜ ≤ _
  rw [he]
  refine sum_le_sum ?_
  intro W hw
  have hd : Disjoint W Xᶜ := disjoint_left.mpr fun _ hm hc =>
    mem_compl.mp hc (hsub (mem_filter.mp hw).1 hm)
  rw [q.loss_eq (q.survive_sub (D.single_sub hJ hw)),← sum_betweenEdges x hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hx.1 e)
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  refine mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr (.inl ⟨ha,fun h => disjoint_left.mp hd h hb⟩),?_⟩
  intro hx
  rcases mem_betweenEdges_pair.mp hx with ⟨-,hb'⟩ | ⟨hb',-⟩
  · obtain ⟨Z,hz,hb'⟩ := mem_biUnion.mp hb'
    obtain ⟨hz,hlink⟩ := q.neighbors_mem hz
    exact mem_compl.mp hb (hsub (D.single_neighbor hJ hw hz hlink) hb')
  · exact disjoint_left.mp hd hb' hb

private theorem split_cut (hd : Disjoint U V) :
    cutSum x U = pairSum x U V + pairSum x U (U ∪ V)ᶜ := by
  have he : Uᶜ = V ∪ (U ∪ V)ᶜ := by
    ext z
    have h : z ∈ U → z ∈ V → False := fun a b => disjoint_left.mp hd a b
    simp only [mem_compl,mem_union]
    tauto
  have hd' : Disjoint V (U ∪ V)ᶜ := disjoint_left.mpr fun z hz h =>
    (mem_compl.mp h) (mem_union_right _ hz)
  rw [cutSum_eq_pairSum,he,pairSum_union_right x U hd']

theorem leaf_cuts (hx : x ∈ subtourLP n) (hJ : J ∈ D.blocks)
    (h : D.shared J = {U}) :
    2 - pairSum x (q.chunk D J) U ≤ q.lost D J ∧
    pairSum x (q.chunk D J) U - (cutSum x U - 2) ≤ q.lost D J := by
  have hs : U ∈ D.shared J := h.symm ▸ mem_singleton_self _
  have hd := (q.outside_chunk D hJ (D.shared_sub hJ hs) (q.shared_not_single D hs)).symm
  have hn := q.chunk_nonempty D hJ h
  have hp := q.chunk_proper D hJ h
  have h₁ := hx.2.2 _ hn (fun he => hp (by simp [he]))
  have h₂ := hx.2.2 _ (hn.mono subset_union_left) hp
  have h₃ := q.chunk_lower D hx hJ h
  have h₄ := split_cut (x := x) hd
  have h₅ := cutSum_add_cutSum_of_disjoint x hd
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅]

def underfunded (J : Finset (Shore n)) := q.lost D J < 0.8

def leafGap (J : Finset (Shore n)) :=
  if (D.shared J).card = 1 ∧ q.underfunded D J then 0.8 - q.lost D J else 0

def leaves (U : Shore n) :=
  D.blocks.filter fun J => D.shared J = {U} ∧ q.underfunded D J

def excessCharge (x : Sym2 (Fin n) → ℝ) (U : Shore n) := if cutSum x U - 2 ≤ 0.2 then 0 else cutSum x U - 2


theorem excess_charge_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.survive) :
    0 ≤ excessCharge x U := by
  unfold excessCharge
  split
  · exact le_rfl
  · exact R.child_excess hx (q.survive_sub hu)

theorem charge_total : (∑ U ∈ q.survive, excessCharge x U) = q.E₁ := by
  simp only [excessCharge,E₁,sum_filter,ite_not]

theorem leaf_gap_nn (J : Finset (Shore n)) : 0 ≤ q.leafGap D J := by
  unfold leafGap
  split
  · next h => exact sub_nonneg.mpr h.2.le
  · exact le_rfl

theorem leaves_bound (hx : x ∈ subtourLP n) (hu : U ∈ q.survive) :
    (∑ J ∈ q.leaves D U, (0.8 - q.lost D J)) ≤ excessCharge x U := by
  let F := q.leaves D U
  have hs : F ⊆ D.blocks := filter_subset _ _
  have hmem {J} (hJ : J ∈ F) : D.shared J = {U} := (mem_filter.mp hJ).2.1
  rcases F.eq_empty_or_nonempty with he | hn
  · rw [show q.leaves D U = ∅ from he,sum_empty]
    exact q.excess_charge_nn hx hu
  have hsub : F.biUnion (q.chunk D) ⊆ Uᶜ := by
    intro v hv
    obtain ⟨J,hJ,hv⟩ := mem_biUnion.mp hv
    have h : U ∈ D.shared J := by rw [hmem hJ]; exact mem_singleton_self _
    exact mem_compl.mpr fun hw => disjoint_left.mp
      (q.outside_chunk D (hs hJ) hu (q.shared_not_single D h)) hw hv
  have hq : (∑ J ∈ F, pairSum x (q.chunk D J) U) ≤ cutSum x U := by
    have hp : (F : Set (Finset (Shore n))).PairwiseDisjoint (q.chunk D) :=
      fun _ hJ _ hK hne => q.chunk_disjoint D (hs hJ) (hs hK) hne
    rw [cutSum_eq_pairSum,pairSum_comm]
    unfold pairSum
    rw [← sum_biUnion hp]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sum_nonneg fun _ _ => hx.1 _)
  have h₁ := sum_le_sum (s := F) (fun J hJ => (q.leaf_cuts D hx (hs hJ) (hmem hJ)).1)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm] at h₁
  have hj : (F.card : ℝ) = 1 ∨ 2 ≤ (F.card : ℝ) := by
    have hh := card_pos.mpr hn
    exact_mod_cast (show F.card = 1 ∨ 2 ≤ F.card by omega)
  have h₂ : (F.card : ℝ) = 1 →
      (∑ J ∈ F, pairSum x (q.chunk D J) U) - (cutSum x U - 2) ≤ ∑ J ∈ F, q.lost D J := by
    intro he
    obtain ⟨J,hJ⟩ := card_eq_one.mp (show F.card = 1 by exact_mod_cast he)
    have hm : J ∈ F := hJ.symm ▸ mem_singleton_self _
    rw [hJ,sum_singleton,sum_singleton]
    exact (q.leaf_cuts D hx (hs hm) (hmem hm)).2
  have h := leaf_payment hj h₁ (show (∑ J ∈ F, pairSum x (q.chunk D J) U) ≤
    2 + (cutSum x U - 2) by linarith only [hq]) h₂
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
  unfold excessCharge
  exact sub_le_iff_le_add'.mpr h

theorem leaf_gap_total (hx : x ∈ subtourLP n) :
    (∑ J ∈ D.blocks, q.leafGap D J) ≤ q.E₁ := by
  have h (J : Finset (Shore n)) (hJ : J ∈ D.blocks) :
      q.leafGap D J = ∑ U ∈ q.survive,
        if D.shared J = {U} ∧ q.underfunded D J then 0.8 - q.lost D J else 0 := by
    unfold leafGap
    split
    · next ht =>
      obtain ⟨U,hU⟩ := card_eq_one.mp ht.1
      have hu : U ∈ q.survive := D.shared_sub hJ (hU.symm ▸ mem_singleton_self _)
      rw [sum_eq_single_of_mem U hu]
      · rw [ite_eq_left ⟨hU,ht.2⟩]
      · intro V _ hne
        exact ite_eq_right fun h => hne (singleton_injective (h.1.symm.trans hU))
    · next ht =>
      symm
      exact sum_eq_zero fun U _ => ite_eq_right fun h => ht ⟨card_eq_one.mpr ⟨U,h.1⟩,h.2⟩
  rw [sum_congr rfl h,sum_comm,← q.charge_total]
  exact sum_le_sum fun U hu => by rw [← sum_filter]; exact q.leaves_bound D hx hu

end RecursiveTSP.Price.Grid.Region.Schedule
