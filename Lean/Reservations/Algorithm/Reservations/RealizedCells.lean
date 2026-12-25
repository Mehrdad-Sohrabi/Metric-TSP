import Reservations.PairDefect

/-!
# Band cells in the realized tree, and forests spanning a set

**Band cells are joined in the realized tree.** The realized tree `T` of a schedule is
greedy for `priorityKey`, whose first coordinate is the band of a label, and every
threshold graph `d.F j` is a down-set of that order (`band_down`). So `T ∩ d.F j` has the
same components as `d.F j` (`Greedy.prefix_reach`), and a band cell `A` at level `j` is
joined by the realized labels inside it below its threshold (`cellTree`,
`cellTree_joined`). These labels are realized links, possibly ordinary links of lower
removals, which is why the spoke attachments use `Plan.Interleaved`.

**Forests spanning a set.** An acyclic edge set whose edges lie inside a nonempty set `K`
and which joins `K` has exactly `|K| − 1` edges (`card_spanning`); its components are `K`
and the isolated vertices outside (`reach_iff_inside`). Any joining set of labels inside
`K` contains such a forest (`exists_spanning_sub`).
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
set_option maxHeartbeats 1200000

variable {n : ℕ}

/-- The support of a finset's multiset is its edge graph. -/
theorem support_val (F : Finset (Sym2 (Fin n))) : support F.val = edgeGraph F := rfl

/-- **The components of a set joined from inside.** If every edge of `S` lies inside `K`
and `S` joins `K`, two vertices are reachable exactly when they are equal or both in `K`. -/
theorem reach_iff_inside {S : Finset (Sym2 (Fin n))} {K : Finset (Fin n)}
    (hin : S ⊆ insideEdges K)
    (hj : ∀ u ∈ K, ∀ w ∈ K, (edgeGraph S).Reachable u w) (u w : Fin n) :
    (edgeGraph S).Reachable u w ↔ u = w ∨ (u ∈ K ∧ w ∈ K) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .inl rfl
    | @cons a b c h q ih =>
      obtain ⟨hm,-⟩ := edgeGraph_adj.mp h
      have hin' := (mem_insideEdges.mp (hin hm)).2
      have ha : a ∈ K := hin' a (Sym2.mem_mk_left a b)
      have hb : b ∈ K := hin' b (Sym2.mem_mk_right a b)
      rcases ih with rfl|⟨-,hc⟩
      · exact .inr ⟨ha,hb⟩
      · exact .inr ⟨ha,hc⟩
  · rintro (rfl|⟨hu,hw⟩)
    · rfl
    · exact hj u hu w hw

/-- Two edge sets joined from inside the same set have the same components. -/
theorem reach_eq_inside {S S' : Finset (Sym2 (Fin n))} {K : Finset (Fin n)}
    (hin : S ⊆ insideEdges K) (hj : ∀ u ∈ K, ∀ w ∈ K, (edgeGraph S).Reachable u w)
    (hin' : S' ⊆ insideEdges K) (hj' : ∀ u ∈ K, ∀ w ∈ K, (edgeGraph S').Reachable u w) :
    (edgeGraph S).Reachable = (edgeGraph S').Reachable := by
  funext u w
  exact propext ((reach_iff_inside hin hj u w).trans (reach_iff_inside hin' hj' u w).symm)

theorem insideEdges_sub (K : Finset (Fin n)) : insideEdges K ⊆ edgeFinset n :=
  filter_subset _ _

/-- The star at `k₀` over `K`. -/
def starEdges (k₀ : Fin n) (K : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (K.erase k₀).image fun w => s(k₀,w)

theorem starEdges_card (k₀ : Fin n) (K : Finset (Fin n)) : (starEdges k₀ K).card = (K.erase k₀).card := by
  unfold starEdges
  refine card_image_of_injOn fun a _ b _ h => ?_
  rcases Sym2.eq_iff.mp h with ⟨-,h⟩|⟨h₁,h₂⟩
  · exact h
  · exact h₂.trans h₁

theorem starEdges_inside {k₀ : Fin n} {K : Finset (Fin n)} (hk : k₀ ∈ K) :
    starEdges k₀ K ⊆ insideEdges K := by
  intro e he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  refine mem_insideEdges.mpr ⟨?_,?_⟩
  · rw [Sym2.mk_isDiag_iff]
    exact fun h => (ne_of_mem_erase hw) h.symm
  · intro z hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    · exact hk
    · exact mem_of_mem_erase hw

theorem starEdges_joined {k₀ : Fin n} {K : Finset (Fin n)} :
    ∀ u ∈ K, ∀ w ∈ K, (edgeGraph (starEdges k₀ K)).Reachable u w := by
  have toc : ∀ u ∈ K, (edgeGraph (starEdges k₀ K)).Reachable k₀ u := by
    intro u hu
    by_cases h : u = k₀
    · rw [h]
    · refine (edgeGraph_adj.mpr ⟨mem_image.mpr ⟨u,mem_erase.mpr ⟨h,hu⟩,rfl⟩,
        fun e => h e.symm⟩).reachable
  intro u hu w hw
  exact (toc u hu).symm.trans (toc w hw)

/-- The star is acyclic. -/
theorem starEdges_acyclic (k₀ : Fin n) : ∀ K : Finset (Fin n), (edgeGraph (starEdges k₀ K)).IsAcyclic := by
  intro K
  induction K using Finset.induction_on with
  | empty =>
    have : starEdges k₀ (∅ : Finset (Fin n)) = ∅ := by simp [starEdges]
    rw [this,edgeGraph_empty]
    exact SimpleGraph.isAcyclic_bot
  | @insert w K hw ih =>
    by_cases hk : w = k₀
    · subst hk
      have : starEdges w (insert w K) = starEdges w K := by
        unfold starEdges
        congr 1
        ext z
        simp only [mem_erase,mem_insert]
        constructor
        · rintro ⟨h,h'|h'⟩
          · exact absurd h' h
          · exact ⟨h,h'⟩
        · rintro ⟨h,h'⟩
          exact ⟨h,.inr h'⟩
      rw [this]
      exact ih
    · have eq : starEdges k₀ (insert w K) = insert s(k₀,w) (starEdges k₀ K) := by
        unfold starEdges
        rw [erase_insert_of_ne hk,image_insert]
      have g : edgeGraph (insert s(k₀,w) (starEdges k₀ K)) =
          edgeGraph (starEdges k₀ K) ⊔ SimpleGraph.edge k₀ w := by
        ext a b
        simp only [edgeGraph_adj,mem_insert,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
        constructor
        · rintro ⟨h|h,hab⟩
          · right
            refine ⟨?_,hab⟩
            rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact .inl ⟨rfl,rfl⟩
            · exact .inr ⟨rfl,rfl⟩
          · exact .inl ⟨h,hab⟩
        · rintro (⟨h,hab⟩|⟨h,hab⟩)
          · exact ⟨.inr h,hab⟩
          · refine ⟨.inl ?_,hab⟩
            rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · rfl
            · exact Sym2.eq_swap
      rw [eq,g]
      refine ih.sup_edge_of_not_reachable fun hr => hw ?_
      -- `w` is isolated in the star over `K`, since `w ∉ K` and `w ≠ k₀`
      obtain ⟨p⟩ := hr.symm
      cases p with
      | nil => exact absurd rfl hk
      | cons h _ =>
        obtain ⟨hm,-⟩ := edgeGraph_adj.mp h
        obtain ⟨z,hz,he⟩ := mem_image.mp hm
        rcases Sym2.eq_iff.mp he with ⟨h1,-⟩|⟨-,h2⟩
        · exact absurd h1.symm hk
        · rw [← h2]
          exact mem_of_mem_erase hz

/-- **A forest spanning `K` has `|K| − 1` edges.** -/
theorem card_spanning {S : Finset (Sym2 (Fin n))} {K : Finset (Fin n)} (hK : K.Nonempty)
    (hin : S ⊆ insideEdges K) (hj : ∀ u ∈ K, ∀ w ∈ K, (edgeGraph S).Reachable u w)
    (hac : (edgeGraph S).IsAcyclic) : S.card + 1 = K.card := by
  obtain ⟨k₀,hk⟩ := hK
  have h1 := card_add_numComp_of_isAcyclic (hin.trans (insideEdges_sub K)) hac
  have h2 := card_add_numComp_of_isAcyclic ((starEdges_inside hk).trans (insideEdges_sub K))
    (starEdges_acyclic k₀ K)
  have eq := numComp_eq_of_reachable_eq (reach_eq_inside hin hj (starEdges_inside hk) starEdges_joined)
  have hs := starEdges_card k₀ K
  have he := card_erase_add_one hk
  omega

/-- **Every joining set inside `K` contains a spanning forest of `K`.** -/
theorem exists_spanning_sub {L : Finset (Sym2 (Fin n))} {K : Finset (Fin n)}
    (hin : L ⊆ insideEdges K) (hj : ∀ u ∈ K, ∀ w ∈ K, (edgeGraph L).Reachable u w) :
    ∃ A ⊆ L, (edgeGraph A).IsAcyclic ∧ ∀ u ∈ K, ∀ w ∈ K, (edgeGraph A).Reachable u w := by
  obtain ⟨A,hA,hac,hr⟩ := exists_acyclic_of_chain {L}
    (fun F hF => by rw [mem_singleton.mp hF]; exact hin.trans (insideEdges_sub K))
    (fun F hF G hG => by rw [mem_singleton.mp hF,mem_singleton.mp hG]; exact .inl Subset.rfl)
  have hsub : A ⊆ L := by simpa using hA
  have hreach := hr L (mem_singleton_self L)
  rw [inter_eq_left.mpr hsub] at hreach
  refine ⟨A,hsub,hac,fun u hu w hw => ?_⟩
  rw [hreach]
  exact hj u hu w hw

variable {c x : Vec n} {d : Bands c x}

/-- The realized labels inside a cell below its threshold. -/
def cellTree (d : Bands c x) (T : Labels n) (j : ℤ) (A : Finset (Fin n)) : Labels n :=
  (T ∩ d.F j) ∩ insideEdges A

theorem cellTree_sub (T : Labels n) (j : ℤ) (A : Finset (Fin n)) : d.cellTree T j A ⊆ T :=
  fun _ he => (mem_inter.mp (mem_inter.mp he).1).1

theorem cellTree_inside (T : Labels n) (j : ℤ) (A : Finset (Fin n)) :
    d.cellTree T j A ⊆ insideEdges A :=
  fun _ he => (mem_inter.mp he).2

theorem cellTree_low (T : Labels n) (j : ℤ) (A : Finset (Fin n)) :
    ∀ e ∈ d.cellTree T j A, c e < d.s j :=
  fun _ he => (mem_filter.mp (mem_inter.mp (mem_inter.mp he).1).2).2

namespace Schedules
variable {hx : x ∈ subtourLP n} (P : Schedules d hx) {T : Labels n}

/-- **Band cells are joined in the realized tree**, through realized labels below the
cell's threshold. -/
theorem cell_tree_reach (hT : Greedy P.priorityKey T) {j : ℤ} {A : Finset (Fin n)}
    (hA : d.Cell j A) {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) :
    (edgeGraph (T ∩ d.F j)).Reachable a b := by
  rw [hT.prefix_reach _ (P.band_down j)]
  exact hA.reach ha hb

/-- The same, through realized labels inside the cell. -/
theorem cellTree_reach (hT : Greedy P.priorityKey T) {j : ℤ} {A : Finset (Fin n)}
    (hA : d.Cell j A) {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) :
    (edgeGraph (d.cellTree T j A)).Reachable a b := by
  obtain ⟨p⟩ := P.cell_tree_reach hT hA ha hb
  suffices key : ∀ {u w : Fin n} (q : (edgeGraph (T ∩ d.F j)).Walk u w), u ∈ A →
      (edgeGraph (d.cellTree T j A)).Reachable u w from key p ha
  intro u w q
  induction q with
  | nil => exact fun _ => SimpleGraph.Reachable.refl _
  | @cons a' b' c' h q ih =>
    intro hu
    have hv : b' ∈ A := hA.absorb hu (h.reachable.mono (edgeGraph_mono inter_subset_right))
    obtain ⟨hm,hne⟩ := edgeGraph_adj.mp h
    have hmem : s(a',b') ∈ d.cellTree T j A := by
      refine mem_inter.mpr ⟨hm,mem_insideEdges.mpr ⟨?_,?_⟩⟩
      · rw [Sym2.mk_isDiag_iff]
        exact hne
      · intro z hz
        rcases Sym2.mem_iff.mp hz with rfl|rfl
        · exact hu
        · exact hv
    exact (edgeGraph_adj.mpr ⟨hmem,hne⟩).reachable.trans (ih hv)

/-- **A band cell is joined by its realized internal labels.** -/
theorem cellTree_joined (hT : Greedy P.priorityKey T) {j : ℤ} {A : Finset (Fin n)}
    (hA : d.Cell j A) : Joined (d.cellTree T j A).val A := by
  intro u hu w hw
  rw [support_val]
  exact P.cellTree_reach hT hA hu hw

theorem cellTree_acyclic (hT : Greedy P.priorityKey T) (j : ℤ) (A : Finset (Fin n)) :
    (edgeGraph (d.cellTree T j A)).IsAcyclic :=
  isAcyclic_of_subset (cellTree_sub T j A) (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)

/-- **The realized internal labels of a band cell form a spanning tree of it:** they are
`|A| − 1` acyclic labels joining `A`. -/
theorem cellTree_card (hT : Greedy P.priorityKey T) {j : ℤ} {A : Finset (Fin n)}
    (hA : d.Cell j A) : (d.cellTree T j A).card + 1 = A.card :=
  card_spanning hA.nonempty (cellTree_inside T j A) (fun _ hu _ hw => P.cellTree_reach hT hA hu hw)
    (P.cellTree_acyclic hT j A)

end Schedules
end Reservations.Bands
