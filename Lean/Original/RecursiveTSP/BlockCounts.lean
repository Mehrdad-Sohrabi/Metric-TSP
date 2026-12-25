import RecursiveTSP.Decomposition

/-!
# Counting the shared vertices of a block decomposition

Write 'shared' for vertices occurring in at least two blocks. Their
total block incidence is at most twice the number of excess block
incidences. Isolated vertices and components consisting of one small
block are both accounted for by the component count.
-/
noncomputable section
namespace RecursiveTSP.Price.Exposure.Decomposition
open Finset Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {A J K : Finset V} {u v : V} (D : Decomposition G A)

def degree (u : V) := (D.blocks.filter fun J => u ∈ J).card
def shared (J : Finset V) := J.filter fun u => 2 ≤ D.degree u
def single (J : Finset V) := J.filter fun u => D.degree u < 2
def alone := A.filter fun u => D.degree u = 0
def small (O : Finset V) := D.blocks.filter fun J =>
  D.shared J = ∅ ∧ (J \ O).card ≤ 2

theorem conn (hJ : J ∈ D.blocks) : connectedOn G J :=
  (D.cases _ hJ).elim And.right Biconnected.connected

theorem at_least_two (hJ : J ∈ D.blocks) : 2 ≤ J.card :=
  (D.cases _ hJ).elim (fun h => h.1.ge) fun h => (by have := h.size; omega)

theorem in_degree (hJ : J ∈ D.blocks) (hu : u ∈ J) : 0 < D.degree u :=
  card_pos.mpr ⟨J,mem_filter.mpr ⟨hJ,hu⟩⟩

theorem single_unique (hJ : J ∈ D.blocks) (hu : u ∈ D.single J)
    (hK : K ∈ D.blocks) (hv : u ∈ K) : J = K :=
  card_le_one.mp (show (D.blocks.filter fun S => u ∈ S).card ≤ 1 from
    Nat.le_of_lt_succ (mem_filter.mp hu).2)
    _ (mem_filter.mpr ⟨hJ,(mem_filter.mp hu).1⟩) _ (mem_filter.mpr ⟨hK,hv⟩)

theorem single_neighbor (hJ : J ∈ D.blocks) (hu : u ∈ D.single J) (hv : v ∈ A)
    (hadj : G.Adj u v) : v ∈ J := by
  obtain ⟨K,hK,h₁,h₂⟩ := D.cover _ (D.sub J hJ (mem_filter.mp hu).1) _ hv hadj
  exact (D.single_unique hJ hu hK h₁).symm ▸ h₂

theorem single_disjoint : (D.blocks : Set (Finset V)).PairwiseDisjoint D.single := by
  intro J hJ K hK hne
  exact disjoint_left.mpr fun _ hu hv =>
    hne (D.single_unique hJ hu hK (mem_filter.mp hv).1)

theorem single_sub (hJ : J ∈ D.blocks) : D.single J ⊆ A :=
  (filter_subset _ _).trans (D.sub _ hJ)

theorem shared_sub (hJ : J ∈ D.blocks) : D.shared J ⊆ A :=
  (filter_subset _ _).trans (D.sub _ hJ)

theorem vertex_split (J : Finset V) : J = D.single J ∪ D.shared J := by
  ext u
  simp only [single,shared,mem_union,mem_filter]
  grind

theorem block_in_cluster (hJ : J ∈ D.blocks) (hu : u ∈ J) : J ⊆ cluster G A u :=
  fun v hv => mem_cluster.mpr ⟨D.sub J hJ hv,
    (D.conn hJ u hu v hv).mono (remaining_mono _ (D.sub _ hJ))⟩

theorem single_nonart (hJ : J ∈ D.blocks) (hb : Biconnected G J)
    (hu : u ∈ D.single J) : connectedOn G ((cluster G A u).erase u) := by
  have h := (mem_filter.mp hu).1
  have ha := D.sub _ hJ h
  let C := cluster G A u
  have hh : J.erase u ⊆ C.erase u := by
    intro w hw
    exact mem_erase.mpr ⟨(mem_erase.mp hw).1,D.block_in_cluster hJ h (mem_erase.mp hw).2⟩
  have aux (w : V) (hw : w ∈ C.erase u) :
      ∃ z ∈ J.erase u, (remaining G (C.erase u)).Reachable w z := by
    obtain ⟨z,hz,hz',hr⟩ := neighbor_of_reachable G C hw
      (cluster_connected G ha _ (mem_erase.mp hw).2 _ (cluster_self G ha))
    exact ⟨z,mem_erase.mpr ⟨(mem_erase.mp hz).1,D.single_neighbor hJ hu
      (mem_cluster.mp (mem_erase.mp hz).2).1 hz'⟩,hr⟩
  intro a ha b hb'
  obtain ⟨y,hy,hr⟩ := aux _ ha
  obtain ⟨z,hz,hr'⟩ := aux _ hb'
  exact (hr.trans ((hb.erase u h _ hy _ hz).mono (remaining_mono _ hh))).trans hr'.symm

private theorem isolated (hu : u ∈ D.alone) : {u} ∈ clusters G A := by
  obtain ⟨hu,hdeg⟩ := mem_filter.mp hu
  refine mem_image.mpr ⟨u,hu,?_⟩
  apply Subset.antisymm _ (singleton_subset_iff.mpr (cluster_self _ hu))
  intro v hv
  obtain ⟨-,hr⟩ := mem_cluster.mp hv
  by_contra hn
  have hne : u ≠ v := fun h => hn (mem_singleton.mpr h.symm)
  obtain ⟨w,hw⟩ := hr.nonempty_neighborSet_left hne
  have hh : (remaining G A).Adj u w := hw
  obtain ⟨J,hJ,h,-⟩ := D.cover u hu w hh.2.2 hh.1
  exact (D.in_degree hJ h).ne hdeg.symm

private theorem closed_cluster {O : Finset V} (hJ : J ∈ D.small O) :
    J ∈ clusters G A := by
  obtain ⟨hJ,hs,-⟩ := mem_filter.mp hJ
  obtain ⟨u,hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (D.at_least_two hJ))
  refine mem_image.mpr ⟨u,D.sub _ hJ hu,Subset.antisymm ?_ (D.block_in_cluster hJ hu)⟩
  intro v hv
  refine propagate_reachable (mem_cluster.mp hv).2 (fun w => w ∈ J) hu ?_
  intro a b ha hadj
  have hsingle : a ∈ D.single J := by
    have he := D.vertex_split J
    rw [hs,union_empty] at he
    rwa [← he]
  exact D.single_neighbor hJ hsingle hadj.2.2 hadj.1

private theorem count_small (O : Finset V) (ht : ∃ J ∈ D.blocks, 2 < (J \ O).card) :
    D.alone.card + (D.small O).card + 1 ≤ (clusters G A).card := by
  let f (u : V) : Finset V := {u}
  have hdis : Disjoint (D.alone.image f) (D.small O) := by
    refine disjoint_left.mpr ?_
    intro J h h'
    obtain ⟨u,-,rfl⟩ := mem_image.mp h
    have h := D.at_least_two (mem_filter.mp h').1
    simp [f] at h
  obtain ⟨J,hJ,hsize⟩ := ht
  obtain ⟨u,hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (D.at_least_two hJ))
  let C := cluster G A u
  have hC := D.block_in_cluster hJ hu
  have hm : C ∈ clusters G A := mem_image_of_mem _ (D.sub _ hJ hu)
  have hmiss : C ∉ D.alone.image f ∪ D.small O := by
    intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨v,-,he⟩ := mem_image.mp h
      have hc : C.card = 1 := by rw [← he]; rfl
      have hlt : 2 ≤ C.card := (D.at_least_two hJ).trans (card_le_card hC)
      omega
    · exact hsize.not_ge ((card_le_card (sdiff_subset_sdiff hC Subset.rfl)).trans
        (mem_filter.mp h).2.2)
  have hs : D.alone.image f ∪ D.small O ⊆ (clusters G A).erase C := by
    intro K hK
    refine mem_erase.mpr ⟨fun h => hmiss (h ▸ hK),?_⟩
    rcases mem_union.mp hK with h | h
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact D.isolated hv
    · exact D.closed_cluster h
  have hh := card_le_card hs
  have hinj : Function.Injective f := fun _ _ h => singleton_injective h
  rw [card_union_of_disjoint hdis,card_image_of_injective _ hinj] at hh
  have := card_erase_add_one hm
  omega

private theorem degree_sum (g : V → ℕ) :
    ∑ u ∈ A, D.degree u * g u = ∑ J ∈ D.blocks, ∑ u ∈ J, g u := by
  have h (u : V) : D.degree u * g u = ∑ J ∈ D.blocks, if u ∈ J then g u else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun J hJ => by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (D.sub J hJ)]

theorem shared_count (O : Finset V) (ht : ∃ J ∈ D.blocks, 2 < (J \ O).card) :
    (∑ J ∈ D.blocks, (D.shared J).card) + 2*(D.small O).card + 2 ≤ 2*D.blocks.card := by
  have hdeg := D.degree_sum (fun _ => 1)
  have hshare := D.degree_sum (fun u => if 2 ≤ D.degree u then 1 else 0)
  simp only [mul_one,sum_const,smul_eq_mul] at hdeg
  simp only [sum_boole,Nat.cast_id] at hshare
  have hpos (J : Finset V) (hJ : J ∈ D.blocks) : 1 ≤ J.card :=
    le_trans (by decide : 1 ≤ 2) (D.at_least_two hJ)
  have hr := D.rank
  rw [sum_tsub_distrib _ hpos,sum_const,smul_eq_mul,mul_one,← hdeg] at hr
  have hcount : D.blocks.card ≤ ∑ u ∈ A, D.degree u := by
    rw [hdeg]
    simpa using sum_le_sum hpos
  have hle : (∑ J ∈ D.blocks, (D.shared J).card) + 2*A.card ≤
      2*(∑ u ∈ A, D.degree u) + 2*D.alone.card := by
    unfold shared
    rw [← hshare]
    have hA : 2*A.card = ∑ _ ∈ A, 2 := by rw [sum_const,smul_eq_mul,mul_comm]
    have hB : 2*D.alone.card = ∑ u ∈ A, if D.degree u = 0 then 2 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]; rfl
    rw [hA,hB,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  have hs := D.count_small O ht
  omega

end RecursiveTSP.Price.Exposure.Decomposition
