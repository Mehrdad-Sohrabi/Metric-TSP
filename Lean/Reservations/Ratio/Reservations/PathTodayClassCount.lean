import Reservations.PathTodaySaved

/-!
# §6.7. Intact strings outside two-terminal components

Every nontrivial component contains an intact string.  Components with
more than two terminals number at most the spare rank. Removing one
intact string for each two-terminal component therefore leaves at most
twice the spare rank, independent of the number of bridge failures.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3100000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A K : Finset (Piece n)} {U V W X Y : Piece n}
  {H T : Labels q.final.card}

def pairClasses (H : Labels q.final.card) (J : Finset (Piece n)) :=
  (q.heavyClasses H J).filter fun K => (K ∩ q.terminals J).card = 2

def largeStrings (H : Labels q.final.card) (J : Finset (Piece n)) :=
  (q.unbroken H J).filter fun A => ¬ ∃ K ∈ q.pairClasses H J, A ⊆ K

theorem heavy_class_two (hj : q.relevant J) (h : Forest H (q.heavyPool J))
    (hk : K ∈ q.heavyClasses H J) : 2 ≤ (K ∩ q.terminals J).card :=
  selected_exits (mem_filter.mp hj.1).2.core_biconnected (q.ordinary_kept hj.1 h)
    (mem_selected.mp hk).1 (q.terminal_sub J) (q.rim_two hj) (mem_selected.mp hk).2

theorem class_pairs_count (hj : q.relevant J) (h : Forest H (q.heavyPool J)) :
    3*(q.heavyClasses H J).card + (q.isolates J).card ≤
      (q.terminals J).card + (q.pairClasses H J).card := by
  have h₀ := selected_terms (q.indexed H) (q.terminal_sub J)
  rw [q.unabsorbed_eq hj.1 h Subset.rfl,inter_eq_left.mpr
    (show q.isolates J ⊆ q.terminals J from filter_subset _ _),← heavyClasses] at h₀
  have h₁ (L) (hl : L ∈ q.heavyClasses H J) :
      3 ≤ (L ∩ q.terminals J).card + if (L ∩ q.terminals J).card = 2 then 1 else 0 := by
    have := q.heavy_class_two hj h hl
    split <;> omega
  have h₂ := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,sum_add_distrib,← card_filter,← pairClasses] at h₂
  omega

theorem string_in_class (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (ha : A ∈ q.strings J) (hk : K ∈ q.heavyClasses H J)
    (hu : U ∈ A) (hc : U ∈ K) : A ⊆ K := by
  intro V hv
  rw [component_eq (mem_selected.mp hk).1 hc]
  refine mem_cluster.mpr ⟨(mem_inter.mp (component_sub ha hv)).1,?_⟩
  refine propagate_reachable (component_connected ha _ hu _ hv)
    (fun W => (remaining (q.indexed H) J).Reachable U W) (.refl _) ?_
  intro X Y hX hadj
  obtain ⟨hx,ho⟩ := mem_inter.mp (component_sub ha hadj.2.1)
  exact hX.trans (q.basis_join h hj hx ho (mem_usable.mpr
    ⟨(mem_inter.mp (component_sub ha hadj.2.2)).1,hadj.1⟩))

theorem rim_for_terminal (h : Forest H (q.heavyPool J)) (hu : U ∈ A)
    (hv : V ∈ q.terminals J) (ha : (q.indexed H).Adj U V) :
    ∃ e ∈ H, e ∈ q.rimLinks J A ∧ Sym2.map q.U e = s(U,V) := by
  obtain ⟨i,j,rfl,rfl,he⟩ := ha
  have hm := (edgeGraph_adj.mp he).1
  exact ⟨_,hm,mem_sdiff.mpr ⟨mem_filter.mpr ⟨h.sub hm,i,Sym2.mem_mk_left _ _,hu⟩,
    fun hh => (mem_sdiff.mp hv).2 ((mem_filter.mp hh).2 _ (Sym2.mem_mk_right _ _))⟩,rfl⟩

theorem unbroken_of_distinct (hj : q.relevant J) (h : q.First H J)
    (ha : A ∈ q.strings J) (hu : U ∈ A) (hw : W ∈ A)
    (hv : V ∈ q.terminals J) (hy : Y ∈ q.terminals J)
    (huv : (q.indexed H).Adj U V) (hwy : (q.indexed H).Adj W Y) (hne : V ≠ Y) :
    A ∈ q.unbroken H J := by
  obtain ⟨e,he,her,heq⟩ := q.rim_for_terminal h.1 hu hv huv
  obtain ⟨p,hp,hpr,hpq⟩ := q.rim_for_terminal h.1 hw hy hwy
  have hn : e ≠ p := by
    rintro rfl
    have hm := Sym2.eq_iff.mp (heq.symm.trans hpq)
    rcases hm with hh|hh
    · exact hne hh.2
    exact (mem_sdiff.mp hy).2 (hh.1 ▸ (mem_inter.mp (component_sub ha hu)).2)
  refine q.unbroken_mem.mpr ⟨ha,fun z hz => ?_⟩
  by_cases hi : z ∈ q.insideLinks J
  · exact q.no_internal_cycle hj h hi
  have hr : z ∈ q.rimLinks J A := mem_sdiff.mpr ⟨hz,hi⟩
  rw [q.rim_exhaust hj ha her hpr hn,mem_insert,mem_singleton] at hr
  exact hr.elim (fun g => g.symm ▸ he) (fun g => g.symm ▸ hp)

theorem class_has_unbroken (hj : q.relevant J) (h : q.First H J)
    (hk : K ∈ q.heavyClasses H J) :
    ∃ A ∈ q.unbroken H J, A ⊆ K := by
  obtain ⟨V,hv,Y,hy,ne⟩ := one_lt_card.mp (q.heavy_class_two hj h.1 hk)
  obtain ⟨hv,hv'⟩ := mem_inter.mp hv
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  by_contra hf
  have hc := (mem_selected.mp hk).1
  have hr := component_connected hc V hv Y hy
  let P := fun W => W = V ∨ ∃ A ∈ q.strings J, W ∈ A ∧
    ∃ U ∈ A, (q.indexed H).Adj U V
  have h₀ : P Y := by
    refine propagate_reachable hr P (.inl rfl) ?_
    intro W X hW he
    have hx := component_sub hc he.2.2
    rcases hW with rfl|⟨A,ha,hw,U,hu,huv⟩
    · have ho := (q.basis_touches h.1 he.1).resolve_left (mem_sdiff.mp hv').2
      have ht : X ∈ J ∩ q.ordinary := mem_inter.mpr ⟨hx,ho⟩
      exact .inr ⟨_,mem_image_of_mem _ ht,cluster_self _ ht,X,cluster_self _ ht,he.1.symm⟩
    by_cases ho : X ∈ q.ordinary
    · exact .inr ⟨A,ha,component_adj ha hw (mem_inter.mpr ⟨hx,ho⟩)
        (mem_usable.mp (q.basis_core hj.1 h.1 he.1)).2,U,hu,huv⟩
    refine .inl (by_contra fun hn => ?_)
    exact hf ⟨A,q.unbroken_of_distinct hj h ha hu hw hv' (mem_sdiff.mpr ⟨hx,ho⟩)
      huv he.1 (Ne.symm hn),q.string_in_class hj.1 h.1 ha hk hw he.2.1⟩
  rcases h₀ with he|⟨A,ha,hA,_⟩
  · exact ne he.symm
  exact (mem_sdiff.mp hy').2 (mem_inter.mp (component_sub ha hA)).2

theorem largeStrings_bound (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.largeStrings H J).card ≤
      2*((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses H J).card) := by
  choose! f hf hs using fun L (hl : L ∈ q.pairClasses H J) =>
    q.class_has_unbroken hj h (mem_filter.mp hl).1
  have hle : (q.pairClasses H J).card ≤ (q.unbroken H J \ q.largeStrings H J).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro L hl
      exact mem_sdiff.mpr ⟨hf _ hl,fun hc =>
        (mem_filter.mp hc).2 ⟨L,hl,hs _ hl⟩⟩
    intro L hl M hm eq
    obtain ⟨U,hu⟩ := component_nonempty (q.unbroken_mem.mp (hf _ hl)).1
    rw [component_eq (mem_selected.mp (mem_filter.mp hl).1).1 (hs _ hl hu),
      component_eq (mem_selected.mp (mem_filter.mp hm).1).1 (hs _ hm (eq ▸ hu))]
  rw [card_sdiff_of_subset (show q.largeStrings H J ⊆ q.unbroken H J from filter_subset _ _),
    q.unbroken_count hj h.1 t hk] at hle
  have hp := q.class_pairs_count hj h.1
  have hh := card_le_card (show q.largeStrings H J ⊆ q.unbroken H J from filter_subset _ _)
  rw [q.unbroken_count hj h.1 t hk] at hh
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.largeStrings_bound
