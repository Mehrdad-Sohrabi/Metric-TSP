import Reservations.PathBoundary

/-!
# Strings in cyclic blocks of the residual graph
A nonarticulation belongs to a unique block. Components induced on
ordinary vertices have exactly two terminal incidences whenever at
least two terminals exist. The two terminal ends must be different.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {A J K : Finset (Piece n)}

theorem only_block (hj : J ∈ q.blocks.blocks) (hk : K ∈ q.cyclic)
    (hu : U ∈ J) (hu' : U ∈ K) (h : U ∈ q.contributes) : J = K := by
  obtain ⟨_,_,hn,_⟩ := mem_filter.mp h
  obtain ⟨hk,hb⟩ := mem_filter.mp hk
  obtain ⟨V,hv⟩ := card_pos.mp (show 0 < (usable R.graph K U).card from
    (by norm_num : 0 < 2).trans_le (hb.two hu'))
  obtain ⟨hvK,hadj,_⟩ := mem_usable.mp hv
  have hvJ := q.blocks.absorb J hj _ hu hn V (q.blocks.sub _ hk hvK) hadj
  by_contra hne
  exact not_lt_of_ge (q.blocks.meet J hj K hk hne)
    (one_lt_card.mpr ⟨U,mem_inter.mpr ⟨hu,hu'⟩,V,mem_inter.mpr ⟨hvJ,hvK⟩,hadj.ne⟩)

theorem ordinary_degree (hj : J ∈ q.blocks.blocks) (hu : U ∈ J) (h : U ∈ q.ordinary) :
    (usable R.graph J U).card = 2 := by
  obtain ⟨hc,_,K,hk,hb,hu',ht⟩ := mem_filter.mp h
  exact (q.only_block hj (mem_filter.mpr ⟨hk,hb⟩) hu hu' hc).symm ▸ ht

theorem core_neighbors (J : Finset (Piece n)) (u : Piece n) :
    J.filter ((core R.graph J).Adj u) = usable R.graph J u := by
  ext v
  rw [mem_filter,mem_usable]
  rfl

def ends (q : Schedule R R.children) (J A : Finset (Piece n)) :=
  directed (core R.graph J) A (q.terminals J)

theorem ends_eq (ha : A ∈ q.strings J) :
    q.ends J A = directed (core R.graph J) A (J \ A) := by
  have hs := component_sub ha
  ext ⟨u,v⟩
  rw [ends,directed_mem,directed_mem,terminals,mem_sdiff,mem_sdiff]
  constructor
  · rintro ⟨hu,⟨hv,hn⟩,he⟩
    exact ⟨hu,⟨hv,fun h => hn (mem_inter.mp (hs h)).2⟩,he⟩
  rintro ⟨hu,⟨hv,hn⟩,he⟩
  exact ⟨hu,⟨hv,fun h => hn (component_adj ha hu (mem_inter.mpr ⟨hv,h⟩) he)⟩,he⟩

theorem string_ends (hj : J ∈ q.cyclic) (hs : 2 ≤ (q.terminals J).card)
    (ha : A ∈ q.strings J) :
    ∃ p r : Piece n × Piece n, p.2 ≠ r.2 ∧ q.ends J A = {p,r} := by
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  have h := component_sub ha
  have ho : A ⊆ q.ordinary := h.trans inter_subset_right
  rw [q.ends_eq ha]
  exact boundary_exact hb.core_biconnected (h.trans inter_subset_left)
    (component_nonempty ha) (hs.trans (card_le_card (sdiff_subset_sdiff Subset.rfl ho)))
    (component_connected ha)
    (fun u hu => by rw [core_neighbors]; exact q.ordinary_degree hj (mem_inter.mp (h hu)).1 (ho hu))

theorem string_size (hj : J ∈ q.cyclic) (hs : 2 ≤ (q.terminals J).card)
    (ha : A ∈ q.strings J) :
    (directed (core R.graph J) A A).card + 2 = 2*A.card := by
  obtain ⟨p,r,hn,he⟩ := q.string_ends hj hs ha
  have h := component_sub ha
  have hd : ∀ u ∈ A, (J.filter ((core R.graph J).Adj u)).card = 2 :=
    fun u hu => by
      rw [core_neighbors]
      exact q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp (h hu)).1 (mem_inter.mp (h hu)).2
  have hh := directed_split (core R.graph J) (h.trans inter_subset_left)
  rw [← q.ends_eq ha,he,card_pair (fun h => hn (congrArg Prod.snd h)),directed_count _ A J,
    sum_congr rfl hd,sum_const,smul_eq_mul,mul_comm] at hh
  exact hh

end Reservations.Bands.Region.Schedule
