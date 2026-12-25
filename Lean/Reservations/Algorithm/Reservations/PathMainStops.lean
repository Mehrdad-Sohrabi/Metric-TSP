import Reservations.PathEndBudget
import Reservations.PathBlockBasis

/-!
# Main stops of the assignment rule: discharging `hsi` (draft lines 2490–2533)

The draft counts the stops of the rule in two kinds ("Counting stops"): stops at main contacts,
at most one per direction at each main contact end, hence at most `4(q-1)` of them, and stops at
nonleaf ends, at most `2a_b`, paid from the reserve `A_E a_b` (`A_E ≥ 2ε_b`, line 2607). Only the
main stops use the main-stop reserve `iε(q-1)` of `path:surplus`.

`block_budget_rule` charged all stops of the rule to the main-stop reserve, with the hypothesis
`hsi : #stops ≤ i(q-1)`. That hypothesis fails in general: for `q = 1` there are no main contacts
and `i(q-1) = 0`, but nonleaf stops can occur. Here the stops are split.

* `mainEndsJ`: the main contact ends of the actual block, the `K_J` links `(v, w)` from a vertex
  `v` of a nontrivial heavy component that are not pendant attachments (`MainContact`).
* `mainEnds_le`: there are at most `2(q-1)` of them. This is the draft's count, done in the
  uncontracted `K_J`: the covering tree `T ⊇ H` has `|T \ H| = q + p - 1` links outside the heavy
  forest (`Covers.rank_eq`, `block_rank`), each isolate tree has a link to a nontrivial component
  (`isolateTree_contact`, from the covering tree spanning the block), and an isolate tree of `s`
  isolates has at least `s - 1` internal links.
* `MainStops`: a set of owners of the rule whose stops are located at main contact ends and
  directions, at most one per end and direction (an injective location, the draft's "at most one
  stop per direction at a specified contact"). `MainStops.card_le`: at most `4(q-1)`.
* `main_stop_bound`: `s ≤ p` and `s ≤ 4(q-1)` give `s ≤ i(q-1)`, the hypothesis `hsi`.
* `Orientation.block_budget_main`: the block budget with the end deduction at the counted heights
  (`block_budget_stopsW`) and the main stops of the rule, with `s ≤ p`, `hsi` and the special-block
  bound discharged; the nonleaf stops `s_n ≤ 2a_b` are paid from `A_E a_b`, leaving `A_E (a - a_b)`.
* `Orientation.block_budget_main_paid`: the same with `ω = 0.065`, the end term paid by the end
  allowances `0.056(2ℓ_i + e_w)`.

The injectivity of the main-stop locations (the confinement argument of the draft) and the bound
`s_n ≤ 2a_b` are hypotheses here.
-/
noncomputable section
namespace Reservations.Paths.Price

/-- `s ≤ p` and `s ≤ 4(q-1)` give `s ≤ i(q-1)` with `i = 0, 1, 4` for `p = 0, 1, ≥ 2`. -/
theorem main_stop_bound (p k s : ℤ) (hp : s ≤ p) (hk : s ≤ 4*(k-1)) :
    s ≤ stopNum p*(k-1) := by
  unfold stopNum
  split_ifs <;> omega

/-- The nonleaf stops `s_n ≤ 2a_b` fit the reserve `A_E a_b` since `2ε_b ≤ A_E`. -/
theorem nonleaf_reserve (sn ab a : ℝ) (hsn : sn ≤ 2*ab) (hab : 0 ≤ ab) :
    (eps:ℝ)*sn + (ae:ℝ)*(a - ab) ≤ (ae:ℝ)*a := by
  obtain ⟨-,-,-,h2,-⟩ := ends
  have h2R := (Rat.cast_le (K := ℝ)).mpr h2
  have he : (0:ℝ) ≤ eps := by exact_mod_cast (show (0:ℚ) ≤ eps by unfold eps; norm_num)
  push_cast at h2R
  nlinarith

end Reservations.Paths.Price

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S T : Labels q.final.card} {J : Finset (Piece n)}

/-- An edge set has at most twice as many ordered adjacent pairs. -/
theorem ordered_pairs_le {m : ℕ} (B : Labels m) :
    ((univ ×ˢ univ : Finset (Fin m × Fin m)).filter
      (fun p => (edgeGraph B).Adj p.1 p.2)).card ≤ 2*B.card := by
  have h := card_le_card_of_injOn (t := B ×ˢ (univ : Finset Bool))
    (s := (univ ×ˢ univ : Finset (Fin m × Fin m)).filter (fun p => (edgeGraph B).Adj p.1 p.2))
    (fun p : Fin m × Fin m => (s(p.1,p.2),decide (p.1 < p.2))) ?_ ?_
  · rw [card_product,card_univ,Fintype.card_bool] at h
    omega
  · intro p hp
    exact mem_coe.mpr (mem_product.mpr
      ⟨(edgeGraph_adj.mp (mem_filter.mp (mem_coe.mp hp)).2).1,mem_univ _⟩)
  · intro p hp p' _ he
    have hne := (edgeGraph_adj.mp (mem_filter.mp (mem_coe.mp hp)).2).2
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1,h2⟩ := he
    rcases Sym2.eq_iff.mp h1 with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Prod.ext ha hb
    · exfalso
      rw [← ha,← hb] at h2
      rcases lt_or_gt_of_ne hne with hl|hl
      · have h3 : p.2 < p.1 := by simpa [hl] using h2
        exact lt_asymm hl h3
      · have h3 : p.1 < p.2 := by simpa [hl] using h2.symm
        exact lt_asymm hl h3

/-- The ordered pairs of an indexed graph number at most twice its labels. -/
theorem directed_indexed_le (B : Labels q.final.card) (A C : Finset (Piece n)) :
    (directed (q.indexed B) A C).card ≤ 2*B.card := by
  have hsub : directed (q.indexed B) A C ⊆
      ((univ ×ˢ univ : Finset (Fin q.final.card × Fin q.final.card)).filter
        (fun p => (edgeGraph B).Adj p.1 p.2)).image (fun p => (q.U p.1,q.U p.2)) := by
    rintro ⟨u,v⟩ huv
    obtain ⟨-,-,i,j,rfl,rfl,he⟩ := directed_mem.mp huv
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,he⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (ordered_pairs_le B))

/-- The main contact ends: the `K_J` links `(v, w)` from a vertex `v` of a nontrivial heavy
component that are not pendant attachments (draft line 2490). -/
def mainEndsJ (H T : Labels q.final.card) (J : Finset (Piece n)) : Finset (Piece n × Piece n) :=
  (directed (q.kGraph H T) (J \ q.isolates J) J).filter
    (fun e => ¬ (e.2 ∈ q.isolates J ∧ ∃ C, q.AttachedAt H T J C e.1 ∧ e.2 ∈ C))

/-- The first vertex of a main contact end is a main contact. -/
theorem mainContact_of_mainEnds {v w : Piece n} (h : (v,w) ∈ q.mainEndsJ H T J) :
    q.MainContact H T J v := by
  obtain ⟨hd,hn⟩ := mem_filter.mp h
  obtain ⟨hv,-,he⟩ := directed_mem.mp hd
  exact ⟨hv,w,he,hn⟩

/-- Every isolate tree has a `K_J` link to a nontrivial heavy component: the covering tree spans
the block, and an isolate carries no heavy-forest edge. -/
theorem isolateTree_contact (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap) (hk : 1 ≤ (q.heavyClasses H J).card)
    {C : Finset (Piece n)} (hC : C ∈ clusters (q.kGraph H T) (q.isolates J)) :
    1 ≤ (directed (q.kGraph H T) C (J \ q.isolates J)).card := by
  have hJf : J ⊆ q.final := q.blocks.sub _ (mem_filter.mp hj).1
  have hCI : C ⊆ q.isolates J := component_sub hC
  obtain ⟨c,hc⟩ := component_nonempty hC
  have hcJ : c ∈ J := (mem_sdiff.mp (mem_filter.mp (hCI hc)).1).1
  obtain ⟨K,hK⟩ := card_pos.mp (show 0 < (q.heavyClasses H J).card by omega)
  obtain ⟨hKc,o,ho⟩ := mem_selected.mp hK
  have hoJ : o ∈ J := component_sub hKc (mem_sdiff.mp ho).1
  have hoI : o ∉ q.isolates J := fun hi => (mem_sdiff.mp ho).2 (mem_filter.mp hi).1
  obtain ⟨i,hi⟩ := q.U_onto (hJf hcJ)
  obtain ⟨k,hk'⟩ := q.U_onto (hJf hoJ)
  have hr : (edgeGraph T).Reachable i k := by
    rw [hT.reach]
    have h1 := q.block_connected (mem_filter.mp hj).1 _ hcJ _ hoJ
    rw [← hi,← hk'] at h1
    exact q.indexed_reach.mpr (h1.mono (remaining_mono _ hJf))
  by_contra hcon
  have hstep : ∀ a b, q.U a ∈ C → (edgeGraph T).Adj a b → q.U b ∈ C := by
    intro a b ha hab
    obtain ⟨hTab,hne⟩ := edgeGraph_adj.mp hab
    have hnH : s(a,b) ∉ H := fun hH => q.isolate_no_heavy hj hh (hCI ha)
      (q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨hH,hne⟩))
    have hG : (q.kGraph H T).Adj (q.U a) (q.U b) :=
      q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨mem_sdiff.mpr ⟨hTab,hnH⟩,hne⟩)
    have hbJ : q.U b ∈ J := (q.indexed_local hT.sub (q.indexed_adj.mpr hab)).2
    by_cases hbI : q.U b ∈ q.isolates J
    · exact component_adj hC ha hbI hG
    · exfalso
      apply hcon
      exact card_pos.mpr ⟨_,directed_mem.mpr ⟨ha,mem_sdiff.mpr ⟨hbJ,hbI⟩,hG⟩⟩
  have hkC := propagate_reachable hr (fun l => q.U l ∈ C) (by rw [hi]; exact hc) hstep
  exact hoI (hCI (by rw [← hk']; exact hkC))

/-- There are at most `2(q-1)` main contact ends (draft line 2490). -/
theorem mainEnds_le (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap) (hk : 1 ≤ (q.heavyClasses H J).card) :
    (q.mainEndsJ H T J).card ≤ 2*((q.heavyClasses H J).card - 1) := by
  set G := q.kGraph H T with hG
  set I := q.isolates J with hI
  set N := J \ q.isolates J with hN
  have hcontact : ∀ C ∈ clusters G I, 1 ≤ (directed G C N).card :=
    fun C hC => q.isolateTree_contact hj hh hT hk hC
  have hsub : q.mainEndsJ H T J ⊆ directed G N N ∪
      ((clusters G I).filter (fun C => 2 ≤ (directed G C N).card)).biUnion
        (fun C => directed G N C) := by
    rintro ⟨v,w⟩ hm
    obtain ⟨hd,hn⟩ := mem_filter.mp hm
    obtain ⟨hv,hw,he⟩ := directed_mem.mp hd
    by_cases hwI : w ∈ I
    · refine mem_union_right _ (mem_biUnion.mpr ⟨cluster G I w,mem_filter.mpr
        ⟨mem_image_of_mem _ hwI,?_⟩,directed_mem.mpr ⟨hv,cluster_self G hwI,he⟩⟩)
      by_contra hlt
      push Not at hlt
      have h1 : 1 ≤ (directed G (cluster G I w) N).card := hcontact _ (mem_image_of_mem _ hwI)
      apply hn
      refine ⟨hwI,cluster G I w,⟨mem_image_of_mem _ hwI,?_,w,cluster_self G hwI,?_⟩,
        cluster_self G hwI⟩
      · show (directed G (cluster G I w) N).card = 1
        omega
      · show (w,v) ∈ directed G (cluster G I w) N
        exact directed_mem.mpr ⟨cluster_self G hwI,hv,he.symm⟩
    · exact mem_union_left _ (directed_mem.mpr ⟨hv,mem_sdiff.mpr ⟨hw,hwI⟩,he⟩)
  have hc1 := card_le_card hsub
  have hc2 := card_union_le (directed G N N)
    (((clusters G I).filter (fun C => 2 ≤ (directed G C N).card)).biUnion
      (fun C => directed G N C))
  have hc3 := card_biUnion_le (s := (clusters G I).filter (fun C => 2 ≤ (directed G C N).card))
    (t := fun C => directed G N C)
  have hsw : (∑ C ∈ (clusters G I).filter (fun C => 2 ≤ (directed G C N).card),
      (directed G N C).card) = ∑ C ∈ (clusters G I).filter (fun C => 2 ≤ (directed G C N).card),
      (directed G C N).card := sum_congr rfl fun C _ => directed_swap_card G N C
  have hterm : (∑ C ∈ (clusters G I).filter (fun C => 2 ≤ (directed G C N).card),
      (directed G C N).card) + 2*(clusters G I).card ≤
      2*∑ C ∈ clusters G I, (directed G C N).card := by
    rw [sum_filter,card_eq_sum_ones (clusters G I),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun C hC => ?_
    have h1 := hcontact C hC
    split_ifs <;> omega
  have hcl := directed_over_clusters G I N
  have hconnC : ∀ C ∈ clusters G I, 2*C.card ≤ (directed G C C).card + 2 := fun C hC =>
    connected_count (component_connected hC) (component_nonempty hC)
  have hin := inside_clusters_le G I
  have hsum := clusters_sum_card G I
  have hlow : 2*I.card ≤ (directed G I I).card + 2*(clusters G I).card := by
    have h := sum_le_sum hconnC
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hsum] at h
    omega
  have hIJ : I ⊆ J := (filter_subset _ _).trans (q.terminal_sub J)
  have hNI : Disjoint N I := sdiff_disjoint
  have hJ : J = N ∪ I := (sdiff_union_of_subset hIJ).symm
  have h1 := directed_union_left (G := G) hNI (N ∪ I)
  have h2 := directed_union_right (G := G) hNI N
  have h3 := directed_union_right (G := G) hNI I
  have hsw' := directed_swap_card G N I
  have htot : (directed G (N ∪ I) (N ∪ I)).card ≤ 2*(T \ H).card := by
    rw [← hJ]
    exact q.directed_indexed_le (T \ H) J J
  have hrank : (T \ H).card + 1 = (q.heavyClasses H J).card + I.card := by
    have h2' := hT.rank_eq ((q.block_sub J).trans q.F_sub)
    have h3' := q.block_rank hj hh
    have : ((T \ H).card:ℝ) + 1 = (q.heavyClasses H J).card + (q.isolates J).card := by
      linarith
    exact_mod_cast this
  omega

/-- Main stops of the rule: owners whose traced assignment stops at a main contact, located at a
main contact end and a direction, at most one per end and direction (draft line 2529). -/
structure MainStops (H T : Labels q.final.card) (J St : Finset (Piece n)) : Prop where
  owned : ∀ u ∈ St, ∃ y, q.Owned H T J u y
  located : ∃ loc : Piece n → (Piece n × Piece n) × Bool, Set.InjOn loc St ∧
    ∀ u ∈ St, (loc u).1 ∈ q.mainEndsJ H T J

/-- There are at most `4(q-1)` main stops. -/
theorem MainStops.card_le {St : Finset (Piece n)} (hm : q.MainStops H T J St)
    (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap) (hk : 1 ≤ (q.heavyClasses H J).card) :
    St.card ≤ 4*((q.heavyClasses H J).card - 1) := by
  obtain ⟨loc,hinj,hloc⟩ := hm.located
  have h1 : (St.image loc).card = St.card := card_image_of_injOn hinj
  have h2 : St.image loc ⊆ q.mainEndsJ H T J ×ˢ (univ : Finset Bool) := by
    intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨hloc s hs,mem_univ _⟩
  have h3 := card_le_card h2
  rw [card_product,card_univ,Fintype.card_bool] at h3
  have h4 := q.mainEnds_le hj hh hT hk
  omega

/-- The hypotheses of the main-stop reserve hold for the main stops of the rule. -/
theorem MainStops.reserve {St : Finset (Piece n)} (hm : q.MainStops H T J St)
    (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap) (hk : 1 ≤ (q.heavyClasses H J).card) :
    (St.card:ℤ) ≤ (q.isolates J).card ∧
      (St.card:ℤ) ≤ Paths.Price.stopNum (q.isolates J).card*(((q.heavyClasses H J).card:ℤ)-1) := by
  have hp : St.card ≤ (q.isolates J).card :=
    q.owner_stops_le hj hh hT.keeps hT.sub St hm.owned
  have h4 := hm.card_le q hj hh hT hk
  refine ⟨by exact_mod_cast hp,Paths.Price.main_stop_bound _ _ _
    (by exact_mod_cast hp) (by omega)⟩

/-- Without the per-direction bound: owners stopping at main contact ends satisfy `hsi` whenever
`p ≤ 4(q-1)`. For `q = 1` there are no main contact ends (`mainEnds_le`), hence no such stops. -/
theorem located_hsi (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap) (hk : 1 ≤ (q.heavyClasses H J).card)
    {St : Finset (Piece n)} (hown : ∀ u ∈ St, ∃ y, q.Owned H T J u y)
    (hloc : St.Nonempty → (q.mainEndsJ H T J).Nonempty)
    (hp : (q.isolates J).card ≤ 4*((q.heavyClasses H J).card - 1)) :
    (St.card:ℤ) ≤ Paths.Price.stopNum (q.isolates J).card*(((q.heavyClasses H J).card:ℤ)-1) := by
  have hsp : St.card ≤ (q.isolates J).card := q.owner_stops_le hj hh hT.keeps hT.sub St hown
  have hm := q.mainEnds_le hj hh hT hk
  by_cases hq1 : (q.heavyClasses H J).card = 1
  · have he : q.mainEndsJ H T J = ∅ := card_eq_zero.mp (by omega)
    have hS : St = ∅ := by
      by_contra hS
      obtain ⟨e,he'⟩ := hloc (nonempty_iff_ne_empty.mpr hS)
      rw [he] at he'
      simp at he'
    have hq1' : ((q.heavyClasses H J).card:ℤ) = 1 := by exact_mod_cast hq1
    rw [hS,card_empty,hq1']
    simp
  · exact Paths.Price.main_stop_bound _ _ _ (by exact_mod_cast hsp) (by omega)

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include o a in
/-- The block budget with the end deduction at the counted heights and the stops of the rule:
the main stops `St` use the main-stop reserve (`s ≤ p`, `hsi` and the special-block bound are
discharged), and the nonleaf stops `s_n ≤ 2a_b` use `A_E a_b`, leaving `A_E (a - a_b)`. -/
theorem block_budget_main (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    (St : Finset (Piece n)) (hm : q.MainStops H T J St)
    (sn ab : ℝ) (hsn : sn ≤ 2*ab) (hab : 0 ≤ ab)
    {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 0.065) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*(St.card:ℝ) + (Paths.Price.eps:ℝ)*sn +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*((q.spare H J:ℝ) - ab)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b ω -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) +
      ω*(∑ w ∈ q.twoEnds H J, q.height J w) := by
  obtain ⟨hsp,hsi⟩ := hm.reserve q hj hh hT hk
  have h := o.block_budget_stopsW a hx hq hj hh hT g debt hs hc hk ht b size bridge
    (St.card:ℤ) (by positivity) hsp hsi ?_ hω0 hω
  · have hr := Paths.Price.nonleaf_reserve sn ab (q.spare H J:ℝ) hsn hab
    push_cast at h
    linarith
  · intro hu ha' hp hq'
    have hall : q.terminals J ⊆ q.marked J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hu)
    have h1 := q.special_owners_le_one hj hh hT.keeps hT.sub hall ha' (by exact_mod_cast hp)
      (by exact_mod_cast hq') St hm.owned
    exact_mod_cast h1

include o a in
/-- `block_budget_main` with the higher end deduction `ω = 0.065` paid by the end allowances
`0.056(2ℓ_i + e_w)` at the first ordinary vertices of the two-terminal ends. -/
theorem block_budget_main_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    (St : Finset (Piece n)) (hm : q.MainStops H T J St)
    (sn ab : ℝ) (hsn : sn ≤ 2*ab) (hab : 0 ≤ ab) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*(St.card:ℝ) + (Paths.Price.eps:ℝ)*sn +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*((q.spare H J:ℝ) - ab)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedW (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b 0.065 -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) +
      ∑ w ∈ q.twoEnds H J, 0.056*(2*q.loss (q.firstOrd H J w) + (cutSum x w - 2)) := by
  have h := o.block_budget_main a hx hq hj hh hT g debt hs hc hk ht b size bridge St hm sn ab
    hsn hab (ω := 0.065) (by norm_num) le_rfl
  have hp := (q.twoEnds_paid hx hq hj hh).2
  linarith

end Orientation
end Reservations.Bands.Region.Schedule
