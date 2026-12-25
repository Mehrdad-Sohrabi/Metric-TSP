import Reservations.PathBlocks

/-!
# Incidences of cut vertices in a terminal decomposition

A cut vertex belongs to at least two blocks. Each cut with at least
three neighbors either belongs to three blocks, or occurs in a block
of size at least three. Count these separately, keeping the singleton
components in the rank identity.
-/

noncomputable section
namespace Reservations.Bands.Residual.Decomposition
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1800000
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A J S F : Finset V}
  (D : Decomposition G A) {u v : V}

def rows (u : V) := D.blocks.filter fun J => u ∈ J
def naked := A.filter fun u => (D.rows u).card = 0
def wide := D.blocks.biUnion fun J => if 3 ≤ J.card then J else ∅

theorem rows_sum : (∑ u ∈ A, (D.rows u).card) = ∑ J ∈ D.blocks, J.card := by
  have he (u) : (D.rows u).card = ∑ J ∈ D.blocks, if u ∈ J then (1:ℕ) else 0 := by
    rw [← sum_filter,rows,sum_const,smul_eq_mul,mul_one]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun J hj => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (D.sub _ hj),sum_const,smul_eq_mul,mul_one]

theorem rows_cut (hu : u ∈ A) (h : ∃ P ∈ A, G.Adj u P ∧
    ∃ L ∈ A, G.Adj u L ∧ ¬ (remaining G (A.erase u)).Reachable P L) :
    2 ≤ (D.rows u).card := by
  obtain ⟨P,hp,up,L,hl,ul,sep⟩ := h
  obtain ⟨B,hb,ub,pb⟩ := D.cover u hu P hp up
  obtain ⟨C,hc,uc,lc⟩ := D.cover u hu L hl ul
  by_contra! hn
  have eq := card_le_one.mp (show (D.rows u).card ≤ 1 by omega) _
    (mem_filter.mpr ⟨hb,ub⟩) _ (mem_filter.mpr ⟨hc,uc⟩)
  subst C
  apply sep
  have pb' : P ∈ B.erase u := mem_erase.mpr ⟨up.ne.symm,pb⟩
  have lb' : L ∈ B.erase u := mem_erase.mpr ⟨ul.ne.symm,lc⟩
  rcases D.cases B hb with h|h
  · have hcard := card_erase_add_one ub
    have hsize := h.1
    have eq := card_le_one.mp (show (B.erase u).card ≤ 1 by omega) _ pb' _ lb'
    subst L
    exact SimpleGraph.Reachable.refl _
  exact (h.erase u ub _ pb' _ lb').mono (remaining_mono _ (erase_subset_erase _ (D.sub B hb)))

theorem naked_single (hu : u ∈ D.naked) (hv : v ∈ cluster G A u) : v = u := by
  obtain ⟨ha,hz⟩ := mem_filter.mp hu
  obtain ⟨va,r⟩ := mem_cluster.mp hv
  by_contra ne
  obtain ⟨W,hw,uw,_⟩ := neighbor_of_reachable G A (mem_erase.mpr ⟨ne,va⟩) r.symm
  obtain ⟨B,hb,ub,_⟩ := D.cover u ha W (mem_erase.mp hw).2 uw
  have h : 0 < (D.rows u).card := card_pos.mpr ⟨B,mem_filter.mpr ⟨hb,ub⟩⟩
  omega

theorem naked_limit (hu : u ∈ A) (hr : 2 ≤ (D.rows u).card) :
    D.naked.card + 1 ≤ (clusters G A).card := by
  have hn : u ∉ D.naked := fun h => (show (D.rows u).card ≠ 0 by omega) (mem_filter.mp h).2
  have sub : insert u D.naked ⊆ A := insert_subset hu (filter_subset _ _)
  rw [← card_insert_of_notMem hn]
  refine card_le_card_of_injOn (cluster G A) (fun _ h => mem_image_of_mem _ (sub h)) ?_
  intro s hs t ht eq
  rcases mem_insert.mp hs with rfl|h
  · rcases mem_insert.mp ht with rfl|h
    · rfl
    exact D.naked_single h (eq ▸ cluster_self G (sub hs))
  exact (D.naked_single h (eq.symm ▸ cluster_self G (sub ht))).symm

theorem rows_high (hu : u ∈ A) (hh : 3 ≤ (A.filter (G.Adj u)).card) (no : u ∉ D.wide) :
    3 ≤ (D.rows u).card := by
  have row (v) (hv : v ∈ A.filter (G.Adj u)) :
      ∃ B ∈ D.rows u, B.erase u = {v} := by
    obtain ⟨va,uv⟩ := mem_filter.mp hv
    obtain ⟨B,hb,ub,vb⟩ := D.cover u hu v va uv
    have h : ¬3 ≤ B.card := fun h => no (mem_biUnion.mpr
      ⟨B,hb,by rw [ite_eq_left h]; exact ub⟩)
    have s := card_erase_add_one ub
    refine ⟨B,mem_filter.mpr ⟨hb,ub⟩,?_⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_erase.mpr ⟨uv.ne.symm,vb⟩)) (by rw [card_singleton];omega)).symm
  classical
  choose! p hp ep using row
  refine hh.trans (card_le_card_of_injOn p hp ?_)
  intro s hs t ht eq
  have hst : ({s} : Finset V) = {t} := (ep s hs).symm.trans (by rw [eq,ep t ht])
  exact mem_singleton.mp (show s ∈ ({t} : Finset V) by rw [← hst]; simp)

theorem wide_limit : D.wide.card + 3*D.blocks.card + 3*(clusters G A).card ≤ 3*A.card := by
  have lim := card_biUnion_le (s:=D.blocks) (t:=fun J => if 3 ≤ J.card then J else ∅)
  have h (J) (hj : J ∈ D.blocks) :
      (if 3 ≤ J.card then J else ∅).card + 3 ≤ 3*(J.card-1) := by
    have := D.size_two hj
    split
    · omega
    rw [card_empty]
    omega
  have a := sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at a
  have := D.rank
  unfold wide
  omega

theorem row_count (hs : S ⊆ A) (hne : S.Nonempty) (hf : F ⊆ S)
    (cs : ∀ u ∈ S, 2 ≤ (D.rows u).card) (cf : ∀ u ∈ F, 3 ≤ (D.rows u).card) :
    S.card + F.card + 1 ≤ D.blocks.card := by
  have h (u) (hu : u ∈ A) :
      (if u ∈ S then 1 else 0) + (if u ∈ F then 1 else 0) + 1 ≤
        (D.rows u).card + (if u ∈ D.naked then 1 else 0) := by
    by_cases h : u ∈ F
    · rw [ite_eq_left h,ite_eq_left (hf h)]
      have := cf u h
      omega
    rw [ite_eq_right h]
    by_cases h' : u ∈ S
    · rw [ite_eq_left h']
      have := cs u h'
      omega
    rw [ite_eq_right h']
    by_cases hz : (D.rows u).card = 0
    · rw [ite_eq_left (show u ∈ D.naked from mem_filter.mpr ⟨hu,hz⟩)]
      omega
    omega
  have f (I : Finset V) (hi : I ⊆ A) :
      (∑ u ∈ A, if u ∈ I then (1:ℕ) else 0) = I.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,smul_eq_mul,mul_one]
  have bound := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,D.rows_sum,
    f S hs,f F (hf.trans hs),f D.naked (filter_subset _ _),sum_const,smul_eq_mul,mul_one] at bound
  have fe (J) (hj : J ∈ D.blocks) : J.card = J.card - 1 + 1 := by
    have := D.size_two hj
    omega
  rw [sum_congr rfl fe,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at bound
  obtain ⟨u,hu⟩ := hne
  have := D.naked_limit (hs hu) (cs u hu)
  have := D.rank
  omega

theorem high_cuts (hs : S ⊆ A) (hne : S.Nonempty) (hf : F ⊆ S)
    (cs : ∀ u ∈ S, 2 ≤ (D.rows u).card)
    (cf : ∀ u ∈ F, 3 ≤ (A.filter (G.Adj u)).card) :
    3*S.card + F.card + 6 ≤ 3*A.card := by
  have small : F \ D.wide ⊆ S := sdiff_subset.trans hf
  have h := D.row_count hs hne small cs (fun u hu =>
    D.rows_high (hs (small hu)) (cf u (mem_sdiff.mp hu).1) (mem_sdiff.mp hu).2)
  have i : (F ∩ D.wide).card ≤ D.wide.card := card_le_card inter_subset_right
  have j := card_sdiff_add_card_inter F D.wide
  have k := D.wide_limit
  have c : 0 < (clusters G A).card := card_pos.mpr ((hne.mono hs).image _)
  omega

end Reservations.Bands.Residual.Decomposition
#print axioms Reservations.Bands.Residual.Decomposition.high_cuts
