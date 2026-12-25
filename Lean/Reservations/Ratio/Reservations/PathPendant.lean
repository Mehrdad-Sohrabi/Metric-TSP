import Reservations.PathBlockBudget

/-!
# Pendant trees, main contacts and stops: the counting core of the assignments

Draft, "Assignments at pendant trees" and "Counting stops" (lines 2490–2533). Contract
the nontrivial heavy components of an active block to the vertex set `Q` and keep the
isolates `P`, so that the covering-forest links `K_J` form a tree on `Q ∪ P`. The isolate
trees are the components of the tree on `P`. A pendant tree has one contact with `Q`;
the main contacts are both ends of the links inside `Q` and the contact ends of the
other isolate trees. There are at most `2(|Q|-1)` main contact ends (`main_ends_le`):
contracting each isolate tree towards one adjacent heavy component leaves `|Q|-1`
links, and an isolate tree with `j ≥ 2` contacts uses `j-1` of them.

Stops are the fixed charges `ε_b` made while tracing a single positive assignment. With
at most one stop per direction at a main contact there are at most `4(|Q|-1)` main stops
(`main_stops_le`), and since every stop belongs to an owner with its own nonempty set of
pendant isolates there are at most `|P|` stops (`stops_le_isolates`). These two facts give
the hypotheses of `Paths.Price.stop_reserve` (`stop_bound`, `stop_reserve_of_counts`).

The statements here are abstract: they take the contracted tree, the owners and their
pendant sets, and the location of each stop as data. Building that data from the
actual block (the assignment rule of the draft) is a separate step.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1600000

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {Q P A B C : Finset V}

omit [DecidableEq V] in
theorem directed_swap_card (G : SimpleGraph V) (A B : Finset V) :
    (directed G A B).card = (directed G B A).card := by
  refine card_bij (fun p _ => (p.2,p.1)) ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb,he⟩ := directed_mem.mp hp
    exact directed_mem.mpr ⟨hb,ha,he.symm⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [h.1,h.2]
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb,he⟩ := directed_mem.mp hp
    exact ⟨(b,a),directed_mem.mpr ⟨hb,ha,he.symm⟩,rfl⟩

theorem directed_union_left (hd : Disjoint A C) (B : Finset V) :
    (directed G (A ∪ C) B).card = (directed G A B).card + (directed G C B).card := by
  rw [directed_count,directed_count,directed_count,sum_union hd]

theorem directed_union_right (hd : Disjoint B C) (A : Finset V) :
    (directed G A (B ∪ C)).card = (directed G A B).card + (directed G A C).card := by
  rw [directed_count,directed_count,directed_count,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter hd)]

theorem clusters_disjoint (G : SimpleGraph V) (P : Finset V) :
    ((clusters G P : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  intro C hC D hD hne
  refine disjoint_left.mpr fun u hu hu' => hne ?_
  rw [component_eq (mem_coe.mp hC) hu,component_eq (mem_coe.mp hD) hu']

theorem clusters_biUnion (G : SimpleGraph V) (P : Finset V) :
    (clusters G P).biUnion id = P := by
  ext u
  rw [mem_biUnion]
  constructor
  · rintro ⟨C,hC,hu⟩
    exact component_sub hC hu
  · intro hu
    exact ⟨cluster G P u,mem_image_of_mem _ hu,cluster_self G hu⟩

theorem clusters_sum_card (G : SimpleGraph V) (P : Finset V) :
    (∑ C ∈ clusters G P, C.card) = P.card := by
  conv_rhs => rw [← clusters_biUnion G P]
  rw [card_biUnion (clusters_disjoint G P)]
  rfl

theorem directed_over_clusters (G : SimpleGraph V) (P B : Finset V) :
    (directed G P B).card = ∑ C ∈ clusters G P, (directed G C B).card := by
  conv_lhs => rw [← clusters_biUnion G P]
  rw [directed_count,sum_biUnion (clusters_disjoint G P)]
  refine sum_congr rfl fun C _ => ?_
  rw [directed_count]
  rfl

theorem inside_clusters_le (G : SimpleGraph V) (P : Finset V) :
    (∑ C ∈ clusters G P, (directed G C C).card) ≤ (directed G P P).card := by
  rw [directed_over_clusters G P P]
  refine sum_le_sum fun C hC => card_le_card ?_
  rintro ⟨a,b⟩ hp
  obtain ⟨ha,hb,he⟩ := directed_mem.mp hp
  exact directed_mem.mpr ⟨ha,component_sub hC hb,he⟩

/-- Every isolate tree has a contact with the heavy components. -/
theorem cluster_contact (hconn : connectedOn G (Q ∪ P)) (hQ : Q.Nonempty) (hd : Disjoint Q P)
    (hC : C ∈ clusters G P) : 1 ≤ (directed G C Q).card := by
  have hsub : C ⊆ Q ∪ P := (component_sub hC).trans subset_union_right
  have hss : C ⊂ Q ∪ P := by
    refine ⟨hsub,fun h => ?_⟩
    obtain ⟨w,hw⟩ := hQ
    exact disjoint_left.mp hd hw (component_sub hC (h (mem_union_left _ hw)))
  obtain ⟨c,hc,z,hz,he,hzC⟩ := cross_of_connected hconn hss (component_nonempty hC)
  rcases mem_union.mp hz with hzQ|hzP
  · exact card_pos.mpr ⟨(c,z),directed_mem.mpr ⟨hc,hzQ,he⟩⟩
  · exact absurd (component_adj hC hc hzP he) hzC

/-- The main contact ends of a tree on the heavy components `Q` and the isolates `P`:
both ends of every link inside `Q` and every contact of an isolate tree with at least
two contacts. There are at most `2(|Q|-1)` of them. -/
theorem main_ends_le (hd : Disjoint Q P) (hQ : Q.Nonempty)
    (hconn : connectedOn G (Q ∪ P))
    (htree : (directed G (Q ∪ P) (Q ∪ P)).card + 2 ≤ 2*(Q ∪ P).card) :
    (directed G Q Q).card +
      ∑ C ∈ (clusters G P).filter (fun C => 2 ≤ (directed G C Q).card), (directed G C Q).card
      ≤ 2*(Q.card - 1) := by
  have hQP : (Q ∪ P).card = Q.card + P.card := card_union_of_disjoint hd
  have h1 := directed_union_left (G := G) hd (Q ∪ P)
  have h2 := directed_union_right (G := G) hd Q
  have h3 := directed_union_right (G := G) hd P
  have hsw := directed_swap_card G Q P
  have hcl := directed_over_clusters G P Q
  have hsum := clusters_sum_card G P
  have hconnC : ∀ C ∈ clusters G P, 2*C.card ≤ (directed G C C).card + 2 := fun C hC =>
    connected_count (component_connected hC) (component_nonempty hC)
  have hin := inside_clusters_le G P
  have hlow : 2*P.card ≤ (directed G P P).card + 2*(clusters G P).card := by
    have h := sum_le_sum hconnC
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hsum] at h
    omega
  have hterm : (∑ C ∈ (clusters G P).filter (fun C => 2 ≤ (directed G C Q).card),
      (directed G C Q).card) + 2*(clusters G P).card ≤
      2*∑ C ∈ clusters G P, (directed G C Q).card := by
    rw [sum_filter,card_eq_sum_ones (clusters G P),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun C hC => ?_
    have h1 := cluster_contact hconn hQ hd hC
    split_ifs <;> omega
  rw [← hcl] at hterm
  omega

/-- The main contact ends as a set of directed links. -/
def mainEnds (G : SimpleGraph V) (Q P : Finset V) : Finset (V × V) :=
  directed G Q Q ∪
    ((clusters G P).filter (fun C => 2 ≤ (directed G C Q).card)).biUnion
      (fun C => directed G C Q)

theorem mainEnds_card_le (hd : Disjoint Q P) (hQ : Q.Nonempty)
    (hconn : connectedOn G (Q ∪ P))
    (htree : (directed G (Q ∪ P) (Q ∪ P)).card + 2 ≤ 2*(Q ∪ P).card) :
    (mainEnds G Q P).card ≤ 2*(Q.card - 1) := by
  have h := main_ends_le hd hQ hconn htree
  have h1 := card_union_le (directed G Q Q)
    (((clusters G P).filter (fun C => 2 ≤ (directed G C Q).card)).biUnion
      (fun C => directed G C Q))
  have h2 := card_biUnion_le (s := (clusters G P).filter (fun C => 2 ≤ (directed G C Q).card))
    (t := fun C => directed G C Q)
  unfold mainEnds
  omega

/-- Stops located at main contact ends, at most one per end and direction, number at
most `4(|Q|-1)`. -/
theorem main_stops_le {σ : Type*} (hd : Disjoint Q P) (hQ : Q.Nonempty)
    (hconn : connectedOn G (Q ∪ P))
    (htree : (directed G (Q ∪ P) (Q ∪ P)).card + 2 ≤ 2*(Q ∪ P).card)
    (St : Finset σ) (loc : σ → (V × V) × Bool) (hinj : Set.InjOn loc St)
    (hloc : ∀ s ∈ St, (loc s).1 ∈ mainEnds G Q P) :
    St.card ≤ 4*(Q.card - 1) := by
  have h1 : (St.image loc).card = St.card := card_image_of_injOn hinj
  have h2 : St.image loc ⊆ mainEnds G Q P ×ˢ (univ : Finset Bool) := by
    intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨hloc s hs,mem_univ _⟩
  have h3 := card_le_card h2
  rw [card_product,card_univ,Fintype.card_bool] at h3
  have h4 := mainEnds_card_le hd hQ hconn htree
  omega

omit [DecidableEq V] in
/-- A tree has at least two leaves: in a connected set with at least two vertices whose
links form a tree, the directed incidences at vertices of degree at least two number at
most `|dir A A| - 2`. These are the nonleaf ends of the draft's count. -/
theorem nonleaf_ends_le (hconn : connectedOn G A) (h2 : 2 ≤ A.card)
    (htree : (directed G A A).card + 2 ≤ 2*A.card) :
    (∑ u ∈ A.filter (fun u => 2 ≤ (A.filter (G.Adj u)).card), (A.filter (G.Adj u)).card) + 2
      ≤ (directed G A A).card := by
  have hdeg : ∀ u ∈ A, 1 ≤ (A.filter (G.Adj u)).card := by
    intro u hu
    have hss : ({u} : Finset V) ⊂ A := by
      refine ⟨singleton_subset_iff.mpr hu,fun h => ?_⟩
      have := card_le_card h
      rw [card_singleton] at this
      omega
    obtain ⟨w,hw,z,hz,he,hzu⟩ := cross_of_connected hconn hss (singleton_nonempty u)
    rw [mem_singleton.mp hw] at he
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
  have hsplit := sum_filter_add_sum_filter_not A (fun u => 2 ≤ (A.filter (G.Adj u)).card)
    (fun u => (A.filter (G.Adj u)).card)
  have hcard := card_filter_add_card_filter_not (s := A)
    (fun u => 2 ≤ (A.filter (G.Adj u)).card)
  have hbig : 2*(A.filter (fun u => 2 ≤ (A.filter (G.Adj u)).card)).card ≤
      ∑ u ∈ A.filter (fun u => 2 ≤ (A.filter (G.Adj u)).card), (A.filter (G.Adj u)).card := by
    rw [card_eq_sum_ones,mul_sum]
    refine sum_le_sum fun u hu => ?_
    have := (mem_filter.mp hu).2
    omega
  have hleaf : (A.filter (fun u => ¬ 2 ≤ (A.filter (G.Adj u)).card)).card =
      ∑ u ∈ A.filter (fun u => ¬ 2 ≤ (A.filter (G.Adj u)).card), (A.filter (G.Adj u)).card := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun u hu => ?_
    have h1 := hdeg u (mem_filter.mp hu).1
    have h2' := (mem_filter.mp hu).2
    omega
  have hdc := directed_count G A A
  omega

/-- The excess terminals of a heavy component split as `a = a_c + a_b`: contracting its
`j` surviving components (with `m_i` terminals) leaves a tree on `r+1` vertices, so it has
`r+1-j+Σ m_i` terminals and contributes `r+j-1` to `a_b`. -/
theorem ab_contribution (r j T sm sc : ℤ) (hT : T = r + 1 - j + sm) (hc : sc = sm - 2*j) :
    (T - 2) - sc = r + j - 1 := by
  subst hT hc
  ring

/-- The nonleaf ends of one heavy component are at most twice its contribution to `a_b`:
with no surviving component its bridge tree has two leaf ends, otherwise all `2r` ends
count. -/
theorem nonleaf_le_ab (r j e : ℤ) (hj : 0 ≤ j) (he : e ≤ 2*r)
    (hleaf : j = 0 → e + 2 ≤ 2*r) : e ≤ 2*(r + j - 1) := by
  rcases eq_or_lt_of_le hj with h|h
  · have := hleaf h.symm
    omega
  · omega

/-- Counted ends in two-terminal components (draft, `ω₂` deduction): among the heavy
components with exactly two terminals there are at least `2q-2a-j` counted terminals,
where `a` is the excess over two terminals per component and `j` counts the uncounted
terminals in all nontrivial components. -/
theorem counted_two_ends {ι : Type*} (Ks : Finset ι) (T : ι → Finset V) (U : Finset V)
    (h2 : ∀ K ∈ Ks, 2 ≤ (T K).card) (hdisj : (Ks : Set ι).PairwiseDisjoint T) :
    2*(Ks.card:ℤ) - 2*(∑ K ∈ Ks, (((T K).card:ℤ) - 2)) - ((Ks.biUnion T) ∩ U).card ≤
      (((Ks.filter (fun K => (T K).card = 2)).biUnion T) \ U).card := by
  set Two := Ks.filter (fun K => (T K).card = 2) with hTwo
  set More := Ks.filter (fun K => ¬ (T K).card = 2) with hMore
  have hcard := card_filter_add_card_filter_not (s := Ks) (fun K => (T K).card = 2)
  have hsplit := sum_filter_add_sum_filter_not Ks (fun K => (T K).card = 2)
    (fun K => (((T K).card:ℤ) - 2))
  have hzero : (∑ K ∈ Two, (((T K).card:ℤ) - 2)) = 0 := by
    refine sum_eq_zero fun K hK => ?_
    rw [(mem_filter.mp hK).2]
    norm_num
  have hmore : (More.card:ℤ) ≤ ∑ K ∈ More, (((T K).card:ℤ) - 2) := by
    rw [card_eq_sum_ones,Nat.cast_sum]
    refine sum_le_sum fun K hK => ?_
    have h1 := h2 K (mem_filter.mp hK).1
    have h3 := (mem_filter.mp hK).2
    have : 3 ≤ (T K).card := by omega
    push_cast
    omega
  have hdisj2 : (Two : Set ι).PairwiseDisjoint T :=
    hdisj.subset (coe_subset.mpr (filter_subset _ _))
  have hbu : (Two.biUnion T).card = ∑ K ∈ Two, (T K).card := card_biUnion hdisj2
  have htwo : (Two.biUnion T).card = 2*Two.card := by
    rw [hbu,card_eq_sum_ones,mul_sum]
    refine sum_congr rfl fun K hK => ?_
    rw [(mem_filter.mp hK).2]
    norm_num
  have hsub : Two.biUnion T ∩ U ⊆ Ks.biUnion T ∩ U :=
    inter_subset_inter_right (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))
  have hle := card_le_card hsub
  have hsd := card_sdiff_add_card_inter (Two.biUnion T) U
  have hcardZ : (Two.card:ℤ) + More.card = Ks.card := by exact_mod_cast hcard
  have hsZ : (∑ K ∈ Two, (((T K).card:ℤ) - 2)) + (∑ K ∈ More, (((T K).card:ℤ) - 2)) =
      ∑ K ∈ Ks, (((T K).card:ℤ) - 2) := hsplit
  have htwoZ : ((Two.biUnion T).card:ℤ) = 2*Two.card := by exact_mod_cast htwo
  have hsdZ : (((Two.biUnion T) \ U).card:ℤ) + ((Two.biUnion T) ∩ U).card =
      (Two.biUnion T).card := by exact_mod_cast hsd
  have hleZ : (((Two.biUnion T) ∩ U).card:ℤ) ≤ ((Ks.biUnion T) ∩ U).card := by
    exact_mod_cast hle
  linarith

end Reservations.Bands.Residual

namespace Reservations.Paths.Price
open Finset Classical Column

/-- Stops charged to distinct owners, each with its own nonempty set of pendant isolates
(the sets `P_u` are disjoint), number at most the isolate count. -/
theorem stops_le_isolates {σ V : Type*} [DecidableEq V] (St : Finset σ) (owner : σ → V)
    (hinj : Set.InjOn owner St) (Pu : V → Finset V) (P : Finset V)
    (hsub : ∀ s ∈ St, Pu (owner s) ⊆ P) (hne : ∀ s ∈ St, (Pu (owner s)).Nonempty)
    (hdisj : ∀ s ∈ St, ∀ t ∈ St, owner s ≠ owner t →
      Disjoint (Pu (owner s)) (Pu (owner t))) :
    St.card ≤ P.card := by
  have h1 : (St.image owner).card = St.card := card_image_of_injOn hinj
  have hpd : ((St.image owner : Finset V) : Set V).PairwiseDisjoint Pu := by
    intro u hu v hv hne'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (mem_coe.mp hu)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_coe.mp hv)
    exact hdisj s hs t ht hne'
  have h2 : ((St.image owner).biUnion Pu).card = ∑ u ∈ St.image owner, (Pu u).card :=
    card_biUnion hpd
  have h3 : (St.image owner).biUnion Pu ⊆ P := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact hsub s hs hx
  have h4 : (St.image owner).card ≤ ∑ u ∈ St.image owner, (Pu u).card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact card_pos.mpr (hne s hs)
  have h5 := card_le_card h3
  omega

/-- The two stop counts give the reserve condition `s ≤ i(q-1)` with `i = 0, 1, 4` for
`p = 0, 1, ≥ 2`. -/
theorem stop_bound (p q s : ℕ) (hq : 1 ≤ q) (hsp : s ≤ p) (hsq : s ≤ 4*(q-1)) :
    (s:ℤ) ≤ stopNum p*((q:ℤ)-1) := by
  unfold stopNum
  split_ifs <;> omega

/-- The main-stop reserve of `path:surplus` pays the actual stops and the stop credit of
the mark deductions, given the two counts and the special block `a = 0, p = q = 2`. -/
theorem stop_reserve_of_counts (p q a s : ℕ) (hq : 1 ≤ q) (hsp : s ≤ p)
    (hsq : s ≤ 4*(q-1)) (hspecial : a = 0 → p = 2 → q = 2 → s = 0) :
    eps*(s:ℤ) + 0.152*ell*(Rank.stops p q 0 a) ≤ stopRate p*eps*((q:ℤ)-1) := by
  have h := stop_reserve (p:ℤ) (q:ℤ) (a:ℤ) (s:ℤ) (by exact_mod_cast hq) (by positivity)
    (by exact_mod_cast hsp) (stop_bound p q s hq hsp hsq) (by
      intro ha hp hq'
      have : s = 0 := hspecial (by exact_mod_cast ha) (by exact_mod_cast hp) (by exact_mod_cast hq')
      simp [this])
  exact_mod_cast h

/-- The stop credit with the actual number `u` of uncounted terminals is largest at the
smallest `u`: the extra unit of the special block applies only at `u = 0`. -/
theorem stops_le_of_le (p q u₀ u a : ℤ) (h0 : 0 ≤ u₀) (h : u₀ ≤ u) :
    Rank.stops p q u a ≤ Rank.stops p q u₀ a := by
  unfold Rank.stops
  split_ifs <;> omega

/-- `stop_reserve` with the stop credit at the actual `u`. The special block needs no
stops only when `u = 0`, which is the case the draft proves (all six terminals counted,
hence of degree three). -/
theorem stop_reserve_u (p q u a s : ℤ) (hq : 1 ≤ q) (hs0 : 0 ≤ s) (hsp : s ≤ p)
    (hsi : s ≤ stopNum p*(q-1))
    (hspecial : u = 0 → a = 0 → p = 2 → q = 2 → s = 0) :
    eps*s + 0.152*ell*(Rank.stops p q u a) ≤ stopRate p*eps*(q-1) := by
  obtain ⟨-,-,-,-,h152,-⟩ := ends
  have heps : 0 ≤ eps := by unfold eps; norm_num
  have hint : s + Rank.stops p q u a ≤ stopNum p*(q-1) := by
    unfold Rank.stops stopNum at *
    split_ifs at * <;> omega
  have hst := Rank.stops_nn p q u a
  have hintQ : ((s:ℚ) + (Rank.stops p q u a : ℚ)) ≤ (stopNum p : ℚ)*((q:ℚ)-1) := by
    exact_mod_cast hint
  have hstQ : (0:ℚ) ≤ (Rank.stops p q u a : ℚ) := by exact_mod_cast hst
  rw [stopRate_eq]
  have k1 := mul_le_mul_of_nonneg_right h152 hstQ
  have k2 := mul_le_mul_of_nonneg_left hintQ heps
  nlinarith

/-- `stop_reserve_u` from the two stop counts. -/
theorem stop_reserve_of_counts_u (p q u a s : ℕ) (hq : 1 ≤ q) (hsp : s ≤ p)
    (hsq : s ≤ 4*(q-1)) (hspecial : u = 0 → a = 0 → p = 2 → q = 2 → s = 0) :
    eps*(s:ℤ) + 0.152*ell*(Rank.stops p q u a) ≤ stopRate p*eps*((q:ℤ)-1) := by
  have h := stop_reserve_u (p:ℤ) (q:ℤ) (u:ℤ) (a:ℤ) (s:ℤ) (by exact_mod_cast hq) (by positivity)
    (by exact_mod_cast hsp) (stop_bound p q s hq hsp hsq) (by
      intro hu ha hp hq'
      have : s = 0 := hspecial (by exact_mod_cast hu) (by exact_mod_cast ha)
        (by exact_mod_cast hp) (by exact_mod_cast hq')
      simp [this])
  exact_mod_cast h

end Reservations.Paths.Price
