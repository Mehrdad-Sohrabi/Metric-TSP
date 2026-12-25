import Reservations.PathRankLayer

/-!
# At most one uncounted terminal: the two direct ranks at one height

Draft, paragraph "At most one uncounted terminal" (lines 2726–2732). With at
most one uncounted terminal every core adjacency meets a retained vertex,
so the retained graph connects the whole biconnected block. Then the heavy
rank is `n+u-j-1` and the star rank is `n-1` plus the number of uncounted
isolates that the stars leave unabsorbed. With no uncounted terminal all
terminals have degree three, so their number is even.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1600000

variable {V : Type*} [DecidableEq V] {G H A S T : SimpleGraph V} {J U : Finset V} {u : V}

/-- With at most one vertex outside the retained adjacencies, the retained graph
connects the block. -/
theorem retains_connected_one (hc : connectedOn G J) (g : Retains G A J U) (hu : U.card ≤ 1) :
    connectedOn A J := by
  intro a ha b hb
  refine propagate_reachable (hc a ha b hb) (fun v => (remaining A J).Reachable a v)
    (SimpleGraph.Reachable.refl _) ?_
  intro x y hx hxy
  obtain ⟨he,hxJ,hyJ⟩ := hxy
  by_cases hxU : x ∈ U
  · have hyU : y ∉ U := fun hyU => he.ne (card_le_one.mp hu x hxU y hyU)
    exact hx.trans (g y hyJ hyU x hxJ he.symm).symm
  · exact hx.trans (g x hxJ hxU y hyJ he)

omit [DecidableEq V] in
theorem cluster_all (hA : connectedOn A J) (hu : u ∈ J) : cluster A J u = J :=
  Subset.antisymm (filter_subset _ _) fun v hv => mem_cluster.mpr ⟨hv,hA u hu v hv⟩

theorem clusters_all (hA : connectedOn A J) (hJ : J.Nonempty) : clusters A J = {J} := by
  obtain ⟨u,hu⟩ := hJ
  ext C
  rw [clusters,mem_image,mem_singleton]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact cluster_all hA hv
  · rintro rfl
    exact ⟨u,hu,cluster_all hA hu⟩

theorem selected_all (hA : connectedOn A J) (hJU : (J \ U).Nonempty) :
    selected A J U = {J} := by
  have hJ : J.Nonempty := hJU.mono sdiff_subset
  ext C
  rw [mem_selected,clusters_all hA hJ,mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl,hJU⟩

theorem unabsorbed_all (hA : connectedOn A J) (hUJ : U ⊆ J) (hJU : (J \ U).Nonempty) :
    unabsorbed A J U = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨hv,hsub⟩ := mem_filter.mp hv
  rw [cluster_all hA (hUJ hv)] at hsub
  obtain ⟨w,hw⟩ := hJU
  exact (mem_sdiff.mp hw).2 (hsub (mem_sdiff.mp hw).1)

namespace Layer
variable (g : Layer G H A S T J U)
include g

theorem outside_one (hu : U.card ≤ 1) : (J \ U).Nonempty := by
  have h3 := g.core.size
  have hs := card_sdiff_add_card_inter J U
  have h2 : (J ∩ U).card ≤ 1 := (card_le_card inter_subset_right).trans hu
  exact card_pos.mp (by omega)

/-- The two component ranks with at most one uncounted vertex. -/
theorem one_exit (hu : U.card ≤ 1) :
    componentRank H A J =
      (selected H J U).card - ((U.card:ℤ)-(unabsorbed H J U).card) + U.card - 1 ∧
    componentRank S T J = (selected H J U).card + (unabsorbed S J U).card - 1 ∧
    1 ≤ (selected H J U).card := by
  have hA := retains_connected_one g.core.connected g.kept hu
  have hT : connectedOn T J := fun a ha b hb => (hA a ha b hb).mono (remaining_le g.direct J)
  have hJU := g.outside_one hu
  have h1 := g.first
  have h2 := g.second
  rw [selected_all hA hJU,unabsorbed_all hA g.sub hJU] at h1
  rw [selected_all hT hJU,unabsorbed_all hT g.sub hJU] at h2
  simp only [card_singleton,card_empty,Nat.cast_one,Nat.cast_zero] at h1 h2
  have hpos : 1 ≤ (selected H J U).card := by
    obtain ⟨v,hv⟩ := hJU
    rw [selected_image]
    exact card_pos.mpr ⟨_,mem_image_of_mem _ hv⟩
  refine ⟨by omega,by omega,hpos⟩

end Layer

theorem clusters_card_le (h : G ≤ H) (J : Finset V) :
    (clusters H J).card ≤ (clusters G J).card := by
  let f (C : Finset V) := if h : C.Nonempty then cluster H J h.choose else ∅
  have hs : clusters H J ⊆ (clusters G J).image f := by
    intro C hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    have hn : (cluster G J u).Nonempty := ⟨u,cluster_self _ hu⟩
    refine mem_image.mpr ⟨cluster G J u,mem_image_of_mem _ hu,?_⟩
    unfold f
    rw [dite_eq_left hn]
    exact (cluster_eq (monotone_cluster h _ hn.choose_spec)).symm
  exact (card_le_card hs).trans card_image_le

theorem componentRank_nonneg (h : G ≤ H) (J : Finset V) : 0 ≤ componentRank G H J := by
  have := clusters_card_le h J
  unfold componentRank
  omega

omit [DecidableEq V] in
/-- Directed incidences inside one set come in reversed pairs. -/
theorem directed_card_even (G : SimpleGraph V) (A : Finset V) : Even (directed G A A).card := by
  have h : ∑ p ∈ directed G A A, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun p _ => (p.2,p.1)) (fun _ _ => by decide) ?_ ?_ ?_
    · rintro ⟨a,b⟩ hp - h
      obtain ⟨-,-,he⟩ := directed_mem.mp hp
      exact he.ne (congrArg Prod.fst h).symm
    · rintro ⟨a,b⟩ hp
      obtain ⟨ha,hb,he⟩ := directed_mem.mp hp
      exact directed_mem.mpr ⟨hb,ha,he.symm⟩
    · rintro ⟨a,b⟩ _
      rfl
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

end Reservations.Bands.Residual

namespace Reservations.Paths.Rank

/-- One nontrivial heavy class at a height with at most one uncounted terminal, in
hundred-millionths: the marks are paid by the two ranks, the spare reserve and the
positive part of `lossOne`. The bridge exclusion is needed only with at most five
terminals; with six or more an absorbed isolate already leaves no loss. -/
theorem one_exit_single (m a j u s T : ℤ) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hT : T = m + u - j + 2 + a)
    (bridge : u = 1 → j = 0 → T ≤ 5 → ¬(a = 2 ∧ m = 0) → 1 ≤ s) :
    125000000*(m+a+2-j) ≤ 83200000*(m-j+u) + 115400023*(m+s) + 200400000*a +
      max 0 (lossOne m a j u) := by
  have h0 := le_max_left 0 (lossOne m a j u)
  have hL := le_max_right 0 (lossOne m a j u)
  generalize max 0 (lossOne m a j u) = M at h0 hL ⊢
  unfold lossOne at hL
  dsimp only at hL
  split_ifs at hL with hc
  · obtain ⟨hu1,hj0,hn⟩ := hc
    by_cases hT5 : T ≤ 5
    · have := bridge hu1 hj0 hT5 hn
      omega
    · omega
  · omega

/-- Several nontrivial heavy classes at a height with at most one uncounted terminal,
in thousandths: the marks are paid by the two ranks and the deductions
`2.004a+(2-λ)(q-1)+0.038(2q-j-2a)+0.152·stops`, except for the shortfall `1.212` at
`(u,q,m,a,j) = (0,2,0,0,0)` in an unaffected block and `0.436` at `(1,3,0,0,0)` in an
affected one. The bridge exclusion removes the other negative entry of the table. -/
theorem one_exit_several (m a j u s q : ℤ) (b : Bool) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hj : 0 ≤ j) (hju : j ≤ u) (hu : u ≤ 1) (hs : 0 ≤ s) (hq : 2 ≤ q)
    (par : u = 0 → (m+a)%2 = 0)
    (size : b = true → 8-u ≤ m+u-j+a+2*q)
    (bridge : u = 1 → j = 0 → (m+u-j)+2*q+a ≤ 5 → ¬(a = 2 ∧ m = 0 ∧ q = 1) → 1 ≤ s) :
    1250*(m+a+2*q-j) ≤ 832*(m+q-j+u-1) + 1154*(m+q-1+s) +
      (2004*a + (2000-price (m+u-j) b)*(q-1) + 38*(2*q-j-2*a) + 152*stops (m+u-j) q u a) +
      (if b = false ∧ u = 0 ∧ q = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 1212 else 0) +
      (if b = true ∧ u = 1 ∧ q = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 436 else 0) := by
  have hid := gap_identity u j m a q (price (m+u-j) b) (152*stops (m+u-j) q u a)
  have hgap : gap u j m a q b = 736*m+678*a+380*j+(1562-price (m+u-j) b)*(q-1)+
      152*stops (m+u-j) q u a-2424+832*u := rfl
  have e1 : (0:ℤ) ≤ (if b = false ∧ u = 0 ∧ q = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 1212 else 0) := by
    split_ifs <;> omega
  have e2 : (0:ℤ) ≤ (if b = true ∧ u = 1 ∧ q = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 436 else 0) := by
    split_ifs <;> omega
  by_cases hg : 0 ≤ gap u j m a q b
  · nlinarith
  · have hf := small_failures (show 0 ≤ u by omega) hu hj hju hm ha hq par size (by omega)
    obtain ⟨rfl,rfl,rfl,hc⟩ := hf
    rcases hc with ⟨rfl,rfl,rfl,hv⟩|⟨rfl,rfl,rfl,hv⟩|⟨rfl,rfl,rfl,hv⟩
    · simp only [and_self,ite_true,true_and] at *
      rw [ite_eq_right (by decide)]
      nlinarith
    · have h1 := bridge rfl rfl (by omega) (by omega)
      rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      nlinarith
    · rw [ite_eq_right (by decide)]
      simp only [and_self,ite_true,true_and] at *
      nlinarith

/-- At least two uncounted terminals, in thousandths, from the two rank inequalities
and the image count: the marks are paid by the ranks and `2004a` plus, for `q ≥ 2`,
`621(q-1)+65(2q-j-2a)`, up to the residuals of `large_failures`. -/
theorem many_exits_arith (m a j q rB rS h : ℤ) (hm : 0 ≤ m) (ha : 0 ≤ a) (hj : 0 ≤ j)
    (hq : 1 ≤ q) (hh : 1 ≤ h) (hw : 0 ≤ rB+rS-2*(m+q)+j)
    (hr : 2*(m+q)-a-j ≤ 3*rS+2*(rB+rS-2*(m+q)+j))
    (count : 3*h ≤ m+q+a+j+2*(rB+rS-2*(m+q)+j)) :
    1250*(m+a+2*q-j) ≤ 832*rB + 1154*rS +
      (2004*a + (if q = 1 then 0 else 621*(q-1)+65*(2*q-j-2*a)) +
        (if m = 0 ∧ a = 0 ∧ q = 1 ∧ j = 0 then 4 else 0) +
        (if m = 0 ∧ a = 0 ∧ 2 ≤ q ∧ q+j = 3 then 369*(q-1) else 0)) := by
  have lb := large_bound (m := m) (a := a) (j := j) (q := q) (rB := rB) (rS := rS) rfl hr
  by_cases hl : 0 ≤ largeMargin m a j q (rB+rS-2*(m+q)+j)
  · split_ifs at lb ⊢ <;> omega
  · have hf := large_failures hm ha hj hq hw hh (by omega) (by omega)
    obtain ⟨rfl,rfl,hc⟩ := hf
    rcases hc with ⟨rfl,rfl,hw1,hv⟩|⟨rfl,rfl,hw0,hv⟩|⟨hq2,hqj,hw0,rfl,hv⟩
    · unfold largeMargin at hv lb
      split_ifs at hv lb ⊢ <;> omega
    · have h4 := four (rB := rB) (rS := rS) (by omega) (by omega)
      split_ifs <;> omega
    · unfold largeMargin at hv lb
      split_ifs at hv lb ⊢ <;> omega

end Reservations.Paths.Rank

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S : Labels q.final.card} {J : Finset (Piece n)}

/-- With no uncounted terminal every terminal is a mark of degree three and every
ordinary vertex has degree two, so the block has an even number of terminals. -/
theorem terminals_even (hj : J ∈ q.cyclic) {t : ℝ} (hu : q.uncounted J t = ∅) :
    Even (q.terminals J).card := by
  have hb := (mem_filter.mp hj).1
  have hev := directed_card_even (core R.graph J) J
  rw [directed_count,← sum_filter_add_sum_filter_not J (· ∈ q.ordinary)] at hev
  have h₂ : ∀ v ∈ J.filter (· ∈ q.ordinary), (J.filter ((core R.graph J).Adj v)).card = 2 := by
    intro v hv
    obtain ⟨hvJ,hvo⟩ := mem_filter.mp hv
    rw [core_neighbors]
    exact q.ordinary_degree hb hvJ hvo
  have h₃ : ∀ v ∈ J.filter (· ∉ q.ordinary), (J.filter ((core R.graph J).Adj v)).card = 3 := by
    intro v hv
    obtain ⟨hvJ,hvo⟩ := mem_filter.mp hv
    have hterm : v ∈ q.terminals J := mem_sdiff.mpr ⟨hvJ,hvo⟩
    have hc : v ∈ q.counted J t := by
      by_contra hn
      have hm : v ∈ q.uncounted J t := mem_sdiff.mpr ⟨hterm,hn⟩
      rw [hu] at hm
      exact notMem_empty _ hm
    rw [core_neighbors]
    exact (mem_filter.mp (mem_filter.mp hc).1).2.2.2.1
  rw [sum_congr rfl h₂,sum_congr rfl h₃,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hev
  have ht : q.terminals J = J.filter (· ∉ q.ordinary) := by
    ext v
    rw [terminals,mem_sdiff,mem_filter]
  rw [ht]
  rw [Nat.even_iff] at hev ⊢
  omega

/-- A counted isolate has three distinct terminal neighbours, so the block has at
least four terminals. -/
theorem isolate_four {t : ℝ} {X : Piece n} (hX : X ∈ q.countedIsolates J t) :
    4 ≤ (q.terminals J).card := by
  obtain ⟨hi,hc⟩ := mem_inter.mp hX
  obtain ⟨hxT,hiso⟩ := mem_filter.mp hi
  have h3 : (usable R.graph J X).card = 3 := (mem_filter.mp (mem_filter.mp hc).1).2.2.2.1
  have hsub : insert X (usable R.graph J X) ⊆ q.terminals J := by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact hxT
    · obtain ⟨hvJ,hadj,_⟩ := mem_usable.mp hv
      exact mem_sdiff.mpr ⟨hvJ,fun ho => disjoint_left.mp hiso hv ho⟩
  have hn : X ∉ usable R.graph J X := fun h => (mem_usable.mp h).2.1.ne rfl
  have := card_le_card hsub
  rw [card_insert_of_notMem hn,h3] at this
  exact this

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include a in
/-- The two direct ranks at a height with at most one uncounted terminal
(draft line 2727: `r_B = n+u-j-1` and `r_S ≥ n-1`); the star rank exceeds `n-1`
by the uncounted isolates the stars leave unabsorbed. -/
theorem ranks_one (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {t : ℝ}
    (hu : (q.uncounted J t).card ≤ 1) :
    o.rB t = ((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card
      - (q.uncountedHeavy J t).card + (q.uncounted J t).card - 1 ∧
    o.rS S t = ((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card - 1 +
      (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card ∧
    1 ≤ (q.countedIsolates J t).card + (q.heavyClasses H J).card := by
  obtain ⟨h1,h2,h3⟩ := (a.layer hj hh o t).one_exit hu
  have hs := q.selected_count hj hh t
  have ho := q.split_ordinary hj hh t
  unfold rB rS
  rw [hs] at h1 h2 h3
  push_cast at h1 h2
  exact ⟨by omega,by omega,h3⟩

theorem second_ge : (1.154:ℝ) ≤ Paths.Direct.second := by
  have h : ((1154/1000:ℚ):ℝ) ≤ ((Paths.Direct.second:ℚ):ℝ) := by
    apply Rat.cast_le.mpr
    unfold Paths.Direct.second Column.xiF
    norm_num
  have e : ((1154/1000:ℚ):ℝ) = 1.154 := by norm_num
  rw [e] at h
  exact h

theorem second_eq : (Paths.Direct.second:ℝ) = 115400023/100000000 := by
  have h : (Paths.Direct.second:ℚ) = 115400023/100000000 := by
    have h' := Paths.Rank.scale.2
    unfold Paths.Direct.second
    linarith
  rw [h]
  push_cast
  ring

include a in
/-- The scaled rank margin at a height with at most one uncounted terminal. Here
`m,a,q,j,u` count the counted isolates, spare terminals, nontrivial heavy classes,
uncounted heavy terminals and uncounted terminals, and the last term counts the
uncounted isolates left unabsorbed by the stars. -/
theorem margin_one (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {t : ℝ}
    (hu : (q.uncounted J t).card ≤ 1) :
    1.25*count (q.marked J) (q.height J) t ≤
      0.832*rank H (o.edges t) + (Paths.Direct.second:ℝ)*rank (H ∪ S) (o.edges t) +
      ((1250*(((q.countedIsolates J t).card:ℤ) + q.spare H J + 2*(q.heavyClasses H J).card
          - (q.uncountedHeavy J t).card)
        - 832*(((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card
          - (q.uncountedHeavy J t).card + (q.uncounted J t).card - 1)
        - 1154*(((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card - 1 +
          (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card) : ℤ):ℝ)/1000 := by
  obtain ⟨h1,h2,h3⟩ := o.ranks_one a hj hh hu
  rw [o.rB_eq hj hh t,o.rS_eq a hj hh t,q.counted_total hj hh t,h1,h2]
  have hZ : (0:ℤ) ≤ ((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card - 1 +
      (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card := by omega
  have hX : (0:ℝ) ≤ ((((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card - 1 +
      (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card : ℤ) : ℝ) := Int.cast_nonneg hZ
  have key := mul_le_mul_of_nonneg_right second_ge hX
  push_cast at key ⊢
  linarith

include a in
/-- One nontrivial heavy class, at most one uncounted terminal (draft lines 2756–2760):
the marks at this height are paid by the two ranks, `2.004a`, and the positive part of
`lossOne`, which `Rank.one_failure` confines to the rows of the integration table.
`bridge` is the bridge exclusion of line 2728, needed only with at most five terminals. -/
theorem single_class (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {t : ℝ}
    (hu : (q.uncounted J t).card ≤ 1) (hq1 : (q.heavyClasses H J).card = 1)
    (ht : 2 ≤ (q.terminals J).card)
    (bridge : (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 → ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card) :
    1.25*count (q.marked J) (q.height J) t ≤
      0.832*rank H (o.edges t) + (Paths.Direct.second:ℝ)*rank (H ∪ S) (o.edges t) +
      2.004*(q.spare H J:ℝ) + ((max 0 (Paths.Rank.lossOne (q.countedIsolates J t).card
        (q.spare H J) (q.uncountedHeavy J t).card (q.uncounted J t).card) : ℤ) : ℝ)/100000000 := by
  obtain ⟨h1,h2,h3⟩ := o.ranks_one a hj hh hu
  have hut := q.uncounted_total hj hh t
  have ha := q.spare_nn hj hh ht
  have hT : ((q.terminals J).card:ℤ) =
      (q.isolates J).card + 2*(q.heavyClasses H J).card + q.spare H J := by
    unfold spare; ring
  rw [hq1] at hT
  push_cast at hT
  have key := Paths.Rank.one_exit_single (q.countedIsolates J t).card (q.spare H J)
    (q.uncountedHeavy J t).card (q.uncounted J t).card
    (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card (q.terminals J).card ha
    (by positivity) (by omega)
    (fun e1 e2 e3 e4 => by
      have := bridge (by exact_mod_cast e1) (by exact_mod_cast e2) (by exact_mod_cast e3)
        (by exact_mod_cast e4)
      exact_mod_cast this)
  have keyR := (Int.cast_le (R := ℝ)).mpr key
  rw [o.rB_eq hj hh t,o.rS_eq a hj hh t,q.counted_total hj hh t,h1,h2,second_eq,hq1]
  push_cast at keyR ⊢
  linarith

include a in
/-- Several nontrivial heavy classes, at most one uncounted terminal (draft lines
2733–2754): the marks at this height are paid by the two ranks and the deductions
`2.004a+(2-λ)(q-1)+0.038(2q-j-2a)+0.152·stops` in thousandths, except for the
shortfall `1.212` at `(u,q,m,a,j) = (0,2,0,0,0)` (unaffected) and `0.436` at
`(1,3,0,0,0)` (affected). `size` is the terminal bound in affected blocks
(line 2741) and `bridge` the bridge exclusion (line 2728). -/
theorem several_classes (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {t : ℝ}
    (hu : (q.uncounted J t).card ≤ 1) (hq2 : 2 ≤ (q.heavyClasses H J).card)
    (ht : 2 ≤ (q.terminals J).card) (b : Bool)
    (size : b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 → 1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card) :
    let m : ℤ := (q.countedIsolates J t).card
    let a := q.spare H J
    let k : ℤ := (q.heavyClasses H J).card
    let j : ℤ := (q.uncountedHeavy J t).card
    let u : ℤ := (q.uncounted J t).card
    1.25*count (q.marked J) (q.height J) t ≤
      0.832*rank H (o.edges t) + (Paths.Direct.second:ℝ)*rank (H ∪ S) (o.edges t) +
      ((2004*a + (2000-Paths.Rank.price (m+u-j) b)*(k-1) + 38*(2*k-j-2*a) +
        152*Paths.Rank.stops (m+u-j) k u a +
        (if b = false ∧ u = 0 ∧ k = 2 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 1212 else 0) +
        (if b = true ∧ u = 1 ∧ k = 3 ∧ m = 0 ∧ a = 0 ∧ j = 0 then 436 else 0) : ℤ):ℝ)/1000 := by
  dsimp only
  obtain ⟨h1,h2,h3⟩ := o.ranks_one a hj hh hu
  have hut := q.uncounted_total hj hh t
  have ha := q.spare_nn hj hh ht
  have hT : ((q.terminals J).card:ℤ) =
      (q.isolates J).card + 2*(q.heavyClasses H J).card + q.spare H J := by
    unfold spare; ring
  have hjle : (q.uncountedHeavy J t).card ≤ (q.uncounted J t).card := card_le_card sdiff_subset
  have par : ((q.uncounted J t).card:ℤ) = 0 →
      (((q.countedIsolates J t).card:ℤ) + q.spare H J) % 2 = 0 := by
    intro hu0
    have he : q.uncounted J t = ∅ := card_eq_zero.mp (by exact_mod_cast hu0)
    have hev := q.terminals_even hj he
    rw [Nat.even_iff] at hev
    omega
  have key := Paths.Rank.one_exit_several (q.countedIsolates J t).card (q.spare H J)
    (q.uncountedHeavy J t).card (q.uncounted J t).card
    (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card (q.heavyClasses H J).card b
    (by positivity) ha (by positivity) (by omega) (by omega) (by positivity) (by omega) par
    (fun hb => by have := size hb; omega)
    (fun e1 e2 e3 _ => by
      have := bridge (by exact_mod_cast e1) (by exact_mod_cast e2) (by omega)
      exact_mod_cast this)
  have hZ : (0:ℤ) ≤ ((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card - 1 +
      (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card := by omega
  have hX : (0:ℝ) ≤ ((((q.countedIsolates J t).card:ℤ) + (q.heavyClasses H J).card - 1 +
      (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card : ℤ):ℝ) := Int.cast_nonneg hZ
  have keyR := (Int.cast_le (R := ℝ)).mpr key
  have sec := mul_le_mul_of_nonneg_right second_ge hX
  rw [o.rB_eq hj hh t,o.rS_eq a hj hh t,q.counted_total hj hh t,h1,h2]
  push_cast at keyR sec ⊢
  linarith

include a in
/-- At least two uncounted terminals (draft lines 2685–2711), given the small-image
exclusion `ImageOK`: the marks at this height are paid by the two ranks and the
deductions `2.004a` and, for `q ≥ 2`, `0.621(q-1)+0.065(2q-j-2a)` (the largest `λ_q`
and `ω_2`), in thousandths. The residual is `0.004` at `(m,a,q,j) = (0,0,1,0)`,
covered by the omitted `0.076` deduction, and `0.369(q-1)` when `m = a = 0` and
`q+j = 3`, which the unaffected price `λ_q ≤ 1.010` covers; at `q = 4` the second rank
rounds up. In an affected block the last case is the affected-block exception. -/
theorem many_exits (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {t : ℝ}
    (hu : 2 ≤ (q.uncounted J t).card) (hq : 1 ≤ (q.heavyClasses H J).card)
    (ho : o.ImageOK S t) :
    let m : ℤ := (q.countedIsolates J t).card
    let a := q.spare H J
    let k : ℤ := (q.heavyClasses H J).card
    let j : ℤ := (q.uncountedHeavy J t).card
    1.25*count (q.marked J) (q.height J) t ≤
      0.832*rank H (o.edges t) + (Paths.Direct.second:ℝ)*rank (H ∪ S) (o.edges t) +
      ((2004*a + (if k = 1 then 0 else 621*(k-1)+65*(2*k-j-2*a)) +
        (if m = 0 ∧ a = 0 ∧ k = 1 ∧ j = 0 then 4 else 0) +
        (if m = 0 ∧ a = 0 ∧ 2 ≤ k ∧ k+j = 3 then 369*(k-1) else 0) : ℤ):ℝ)/1000 := by
  dsimp only
  have ht : 2 ≤ (q.terminals J).card := hu.trans (card_le_card sdiff_subset)
  have hs : H ⊆ H ∪ S ∪ o.edges t := subset_union_left.trans subset_union_left
  have hn : ∀ K ∈ Residual.selected (q.indexed (H ∪ S ∪ o.edges t)) J (q.uncounted J t),
      0 ≤ q.extraAt H J K := fun K _ => q.extraAt_nn hj hh ht K
  have g := a.layer hj hh o t
  have him := g.image_bound hu (q.extraAt H J) hn ho
  have hr := g.ranks hu (q.extraAt H J) hn ho
  dsimp only at him hr
  rw [q.selected_count hj hh t,q.split_ordinary hj hh t,q.sum_extraAt hj hh hs t,
    Nat.cast_add] at him hr
  have himg : 1 ≤ (Residual.selected (q.indexed (H ∪ S ∪ o.edges t)) J
      (q.uncounted J t)).card := by
    obtain ⟨C,hC⟩ := card_pos.mp (show 0 < (q.heavyClasses H J).card by omega)
    obtain ⟨hc,v,hv⟩ := mem_selected.mp hC
    have hvJ : v ∈ J := component_sub hc (mem_sdiff.mp hv).1
    have hvU : v ∉ q.uncounted J t := fun h => (mem_sdiff.mp hv).2 (sdiff_subset h)
    rw [selected_image]
    exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_sdiff.mpr ⟨hvJ,hvU⟩)⟩
  have e1 : componentRank (q.indexed H) (q.indexed (H ∪ o.edges t)) J = o.rB t := rfl
  have e2 : componentRank (q.indexed (H ∪ S)) (q.indexed (H ∪ S ∪ o.edges t)) J = o.rS S t := rfl
  rw [e1,e2] at him hr
  have key := Paths.Rank.many_exits_arith ((q.countedIsolates J t).card:ℤ) (q.spare H J)
    ((q.uncountedHeavy J t).card:ℤ) ((q.heavyClasses H J).card:ℤ) (o.rB t) (o.rS S t)
    ((Residual.selected (q.indexed (H ∪ S ∪ o.edges t)) J (q.uncounted J t)).card:ℤ)
    (by positivity) (q.spare_nn hj hh ht) (by positivity) (by exact_mod_cast hq)
    (by exact_mod_cast himg) (by linarith [hr.1]) (by linarith [hr.2]) (by linarith [him])
  have hrS : 0 ≤ o.rS S t := componentRank_nonneg (q.indexed_mono subset_union_left) J
  have hX : (0:ℝ) ≤ ((o.rS S t : ℤ):ℝ) := Int.cast_nonneg hrS
  have sec := mul_le_mul_of_nonneg_right second_ge hX
  have keyR := (Int.cast_le (R := ℝ)).mpr key
  rw [o.rB_eq hj hh t,o.rS_eq a hj hh t,q.counted_total hj hh t]
  push_cast at keyR sec ⊢
  linarith

end Orientation
end Reservations.Bands.Region.Schedule
