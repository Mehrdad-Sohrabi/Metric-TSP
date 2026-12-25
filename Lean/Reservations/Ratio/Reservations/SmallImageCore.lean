import Reservations.PathRankLayer

/-!
# Toward the small-image exclusion (draft lines 2651–2683)

`Orientation.ImageOK` is the only hypothesis of `Orientation.R1`. Its proof in the draft
deletes an unabsorbed-looking isolate `X` together with the ordinary owner `u` of its
star chord. The chord property makes `{u, X}` separate the block in `F_J`. This file
proves the two graph facts used at that point.

* `directed_even`: inside a set every edge gives two directed incidences.
* `far_three`: on the side of a separating pair `{u, w}` away from a third vertex, where
  `u` has exactly one neighbour, the degree-three vertices number at least two, provided
  every vertex there has degree two or three and the degree-two ones do not see `w`.
  This is "on its side away from `Y` there are at least two counted terminals" in the
  draft, proved by a parity count instead of string suppression.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1600000

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {J F : Finset V} {u w y : V}

omit [DecidableEq V] in
/-- Every edge inside a set gives two directed incidences. -/
theorem directed_even (G : SimpleGraph V) (A : Finset V) : Even (directed G A A).card := by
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

/-- The directed incidences from `F` to a two-element set. -/
theorem directed_pair (huw : u ≠ w) (F : Finset V) :
    (directed G F {u,w}).card = (F.filter (G.Adj · u)).card + (F.filter (G.Adj · w)).card := by
  rw [directed_count,card_filter,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [filter_insert,filter_singleton]
  by_cases h₁ : G.Adj v u <;> by_cases h₂ : G.Adj v w <;> simp [h₁,h₂,huw]

/-- The far side of a separating pair has at least two vertices of degree three. -/
theorem far_three (hb : Biconnected G J) (hu : u ∈ J) (hw : w ∈ J) (huw : u ≠ w)
    {v₀ : V} (hv₀ : v₀ ∈ (J.erase u).erase w)
    (hy : y ∈ (J.erase u).erase w) (hyF : y ∉ cluster G ((J.erase u).erase w) v₀)
    (one : ((cluster G ((J.erase u).erase w) v₀).filter (G.Adj · u)).card = 1)
    (deg : ∀ v ∈ cluster G ((J.erase u).erase w) v₀,
      ((J.filter (G.Adj v)).card = 2 ∧ ¬ G.Adj v w) ∨ (J.filter (G.Adj v)).card = 3) :
    2 ≤ ((cluster G ((J.erase u).erase w) v₀).filter
      fun v => (J.filter (G.Adj v)).card = 3).card := by
  set L := (J.erase u).erase w with hL
  set F := cluster G L v₀ with hF
  have hLJ : L ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have hFL : F ⊆ L := filter_subset _ _
  have hFJ : F ⊆ J := hFL.trans hLJ
  -- every neighbour of `F` in `J` lies in `F` or is `u` or `w`
  have nb : ∀ v ∈ F, ∀ z ∈ J, G.Adj v z → z ∉ F → z = u ∨ z = w := by
    intro v hv z hz he hn
    by_contra h
    push Not at h
    have hzL : z ∈ L := mem_erase.mpr ⟨h.2,mem_erase.mpr ⟨h.1,hz⟩⟩
    exact hn (mem_cluster.mpr ⟨hzL,(mem_cluster.mp hv).2.trans
      (show (remaining G L).Adj v z from ⟨he,hFL hv,hzL⟩).reachable⟩)
  have hwF : w ∉ F := fun h => (mem_erase.mp (hFL h)).1 rfl
  have huF : u ∉ F := fun h => (mem_erase.mp (mem_erase.mp (hFL h)).2).1 rfl
  -- `F` sees `w`, since `u` alone does not separate `J`
  have hx : 1 ≤ (F.filter (G.Adj · w)).card := by
    have hc := hb.erase u hu
    have hsub : F ⊂ J.erase u :=
      ⟨fun z hz => (mem_erase.mp (hFL hz)).2,fun h => hyF (h (mem_erase.mp hy).2)⟩
    obtain ⟨z,hz,t,ht,he,ht'⟩ := cross_of_connected hc hsub ⟨v₀,cluster_self G hv₀⟩
    rcases nb z hz t (mem_erase.mp ht).2 he ht' with h|h
    · exact absurd h (mem_erase.mp ht).1
    · rw [h] at he
      exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
  -- only degree-three vertices see `w`
  have hle : (F.filter (G.Adj · w)).card ≤
      (F.filter fun v => (J.filter (G.Adj v)).card = 3).card := by
    apply card_le_card
    intro v hv
    obtain ⟨hvF,hvw⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hvF,?_⟩
    rcases deg v hvF with ⟨_,h⟩|h
    · exact absurd hvw h
    · exact h
  -- count the directed incidences leaving `F`
  have hsplit := directed_split G hFJ
  have hout : directed G F (J \ F) = directed G F {u,w} := by
    ext ⟨a,b⟩
    simp only [directed_mem,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ha,⟨hbJ,hbF⟩,he⟩
      exact ⟨ha,nb a ha b hbJ he hbF,he⟩
    · rintro ⟨ha,hb',he⟩
      refine ⟨ha,?_,he⟩
      rcases hb' with h|h
      · rw [h]; exact ⟨hu,huF⟩
      · rw [h]; exact ⟨hw,hwF⟩
  rw [hout,directed_pair huw,directed_count G F J] at hsplit
  have two : ∀ v ∈ F.filter (fun v => ¬ (J.filter (G.Adj v)).card = 3),
      (J.filter (G.Adj v)).card = 2 := by
    intro v hv
    obtain ⟨hvF,hn⟩ := mem_filter.mp hv
    rcases deg v hvF with ⟨h,_⟩|h
    · exact h
    · exact absurd h hn
  have three : ∀ v ∈ F.filter (fun v => (J.filter (G.Adj v)).card = 3),
      (J.filter (G.Adj v)).card = 3 := fun v hv => (mem_filter.mp hv).2
  have hsum : ∑ v ∈ F, (J.filter (G.Adj v)).card =
      3*(F.filter fun v => (J.filter (G.Adj v)).card = 3).card +
      2*(F.filter fun v => ¬ (J.filter (G.Adj v)).card = 3).card := by
    rw [← sum_filter_add_sum_filter_not F (fun v => (J.filter (G.Adj v)).card = 3),
      sum_congr rfl three,sum_congr rfl two,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      mul_comm _ 3,mul_comm _ 2]
  obtain ⟨r,hr⟩ := directed_even G F
  omega

/-- If a vertex `u` of degree two and a vertex `w` not adjacent to it separate a biconnected
set, the two neighbours of `u` lie in different components of `J - u - w`, and every vertex
of `J - u - w` lies in one of these two components. -/
theorem split_two (hb : Biconnected G J) (hu : u ∈ J) (hw : w ∈ J) (huw : u ≠ w)
    (hd : (J.filter (G.Adj u)).card = 2) (hnw : ¬ G.Adj u w)
    (hs : ¬ connectedOn G ((J.erase u).erase w)) :
    ∃ a b, J.filter (G.Adj u) = {a,b} ∧ a ∈ (J.erase u).erase w ∧ b ∈ (J.erase u).erase w ∧
      b ∉ cluster G ((J.erase u).erase w) a ∧
      ∀ z ∈ (J.erase u).erase w,
        z ∈ cluster G ((J.erase u).erase w) a ∨ z ∈ cluster G ((J.erase u).erase w) b := by
  obtain ⟨a,b,-,he⟩ := card_eq_two.mp hd
  set L := (J.erase u).erase w with hL
  have memL : ∀ z ∈ J.filter (G.Adj u), z ∈ L := by
    intro z hz
    obtain ⟨hzJ,hadj⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun h => hnw (h ▸ hadj),mem_erase.mpr ⟨hadj.ne.symm,hzJ⟩⟩
  have ha : a ∈ L := memL a (by rw [he]; exact mem_insert_self _ _)
  have hb' : b ∈ L := memL b (by rw [he]; exact mem_insert_of_mem (mem_singleton_self _))
  have cover : ∀ z ∈ L, z ∈ cluster G L a ∨ z ∈ cluster G L b := by
    intro z hz
    have hzw : z ∈ J.erase w := mem_erase.mpr ⟨(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).2⟩
    have huw' : u ∈ J.erase w := mem_erase.mpr ⟨huw,hu⟩
    have hz' : z ∈ (J.erase w).erase u := by rw [erase_right_comm]; exact hz
    obtain ⟨t,ht,hadj,hr⟩ := neighbor_of_reachable G (J.erase w) hz' (hb.erase w hw z hzw u huw')
    rw [erase_right_comm] at ht hr
    have htJ : t ∈ J.filter (G.Adj u) :=
      mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).2,hadj⟩
    rw [he] at htJ
    rcases mem_insert.mp htJ with h|h
    · rw [h] at hr
      exact .inl (mem_cluster.mpr ⟨hz,hr.symm⟩)
    · rw [mem_singleton.mp h] at hr
      exact .inr (mem_cluster.mpr ⟨hz,hr.symm⟩)
  refine ⟨a,b,he,ha,hb',fun h => hs ?_,cover⟩
  have reach : ∀ z ∈ L, (remaining G L).Reachable a z := by
    intro z hz
    rcases cover z hz with h'|h'
    · exact (mem_cluster.mp h').2
    · exact (mem_cluster.mp h).2.trans (mem_cluster.mp h').2
  exact fun x hx y hy => (reach x hx).symm.trans (reach y hy)

/-- The parity count of `far_three` for any region `P` whose outside neighbours are `s` and
`w`: if `s` has exactly one neighbour in `P` and some vertex lies outside `P` and `s`, the
degree-three vertices of `P` number at least two. -/
theorem region_three (hb : Biconnected G J) {s : V} {P : Finset V}
    (hs : s ∈ J) (hw : w ∈ J) (hsw : s ≠ w) (hP : P ⊆ J) (hsP : s ∉ P) (hwP : w ∉ P)
    (hy : y ∈ J) (hyP : y ∉ P) (hys : y ≠ s) (hne : P.Nonempty)
    (nb : ∀ v ∈ P, ∀ z ∈ J, G.Adj v z → z ∈ P ∨ z = s ∨ z = w)
    (one : (P.filter (G.Adj · s)).card = 1)
    (deg : ∀ v ∈ P,
      ((J.filter (G.Adj v)).card = 2 ∧ ¬ G.Adj v w) ∨ (J.filter (G.Adj v)).card = 3) :
    2 ≤ (P.filter fun v => (J.filter (G.Adj v)).card = 3).card := by
  have hx : 1 ≤ (P.filter (G.Adj · w)).card := by
    have hc := hb.erase s hs
    have hsub : P ⊂ J.erase s :=
      ⟨fun z hz => mem_erase.mpr ⟨fun h => hsP (h ▸ hz),hP hz⟩,
        fun h => hyP (h (mem_erase.mpr ⟨hys,hy⟩))⟩
    obtain ⟨z,hz,t,ht,he,ht'⟩ := cross_of_connected hc hsub hne
    rcases nb z hz t (mem_erase.mp ht).2 he with h|h|h
    · exact absurd h ht'
    · exact absurd h (mem_erase.mp ht).1
    · rw [h] at he
      exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
  have hle : (P.filter (G.Adj · w)).card ≤
      (P.filter fun v => (J.filter (G.Adj v)).card = 3).card := by
    apply card_le_card
    intro v hv
    obtain ⟨hvP,hvw⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hvP,?_⟩
    rcases deg v hvP with ⟨_,h⟩|h
    · exact absurd hvw h
    · exact h
  have hsplit := directed_split G hP
  have hout : directed G P (J \ P) = directed G P {s,w} := by
    ext ⟨a,b⟩
    simp only [directed_mem,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨ha,⟨hbJ,hbP⟩,he⟩
      rcases nb a ha b hbJ he with h|h|h
      · exact absurd h hbP
      · exact ⟨ha,.inl h,he⟩
      · exact ⟨ha,.inr h,he⟩
    · rintro ⟨ha,hb',he⟩
      refine ⟨ha,?_,he⟩
      rcases hb' with h|h
      · rw [h]; exact ⟨hs,hsP⟩
      · rw [h]; exact ⟨hw,hwP⟩
  rw [hout,directed_pair hsw,directed_count G P J] at hsplit
  have two : ∀ v ∈ P.filter (fun v => ¬ (J.filter (G.Adj v)).card = 3),
      (J.filter (G.Adj v)).card = 2 := by
    intro v hv
    obtain ⟨hvP,hn⟩ := mem_filter.mp hv
    rcases deg v hvP with ⟨h,_⟩|h
    · exact h
    · exact absurd h hn
  have three : ∀ v ∈ P.filter (fun v => (J.filter (G.Adj v)).card = 3),
      (J.filter (G.Adj v)).card = 3 := fun v hv => (mem_filter.mp hv).2
  have hsum : ∑ v ∈ P, (J.filter (G.Adj v)).card =
      3*(P.filter fun v => (J.filter (G.Adj v)).card = 3).card +
      2*(P.filter fun v => ¬ (J.filter (G.Adj v)).card = 3).card := by
    rw [← sum_filter_add_sum_filter_not P (fun v => (J.filter (G.Adj v)).card = 3),
      sum_congr rfl three,sum_congr rfl two,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      mul_comm _ 3,mul_comm _ 2]
  obtain ⟨r,hr⟩ := directed_even G P
  omega

/-- Half of a heavy class. Let every edge of `J` at a degree-two vertex of `O` lie in `Hg`.
If the `Hg`-component `D` of `b` in `J - u` has exactly one neighbour of `u`, then `D`
contains a vertex outside `O`. -/
theorem class_half {O : Finset V} {Hg : SimpleGraph V} (hHg : ∀ v ∈ J, v ∈ O → ∀ z ∈ J,
      G.Adj v z → Hg.Adj v z)
    (deg2 : ∀ v ∈ J, v ∈ O → (J.filter (G.Adj v)).card = 2) (hu : u ∈ J)
    {b : V} (one : ((cluster Hg (J.erase u) b).filter (G.Adj · u)).card = 1) :
    ∃ t ∈ cluster Hg (J.erase u) b, t ∉ O := by
  set D := cluster Hg (J.erase u) b with hD
  by_contra hall
  push Not at hall
  have hDJ : D ⊆ J := fun z hz => (mem_erase.mp (mem_cluster.mp hz).1).2
  have huD : u ∉ D := fun h => (mem_erase.mp (mem_cluster.mp h).1).1 rfl
  have nb : ∀ v ∈ D, ∀ z ∈ J, G.Adj v z → z ∉ D → z = u := by
    intro v hv z hz he hn
    by_contra hzu
    have hzL : z ∈ J.erase u := mem_erase.mpr ⟨hzu,hz⟩
    exact hn (mem_cluster.mpr ⟨hzL,(mem_cluster.mp hv).2.trans
      (show (remaining Hg (J.erase u)).Adj v z from
        ⟨hHg v (hDJ hv) (hall v hv) z hz he,(mem_cluster.mp hv).1,hzL⟩).reachable⟩)
  have hsplit := directed_split G hDJ
  have hout : directed G D (J \ D) = directed G D {u} := by
    ext ⟨a,c⟩
    simp only [directed_mem,mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨ha,⟨hcJ,hcD⟩,he⟩
      exact ⟨ha,nb a ha c hcJ he hcD,he⟩
    · rintro ⟨ha,hc,he⟩
      rw [hc] at he ⊢
      exact ⟨ha,⟨hu,huD⟩,he⟩
  have hcount : (directed G D {u}).card = (D.filter (G.Adj · u)).card := by
    rw [directed_count,card_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_singleton]
    by_cases h : G.Adj v u <;> simp [h]
  rw [hout,hcount,one,directed_count G D J,
    sum_congr rfl (fun v hv => deg2 v (hDJ hv) (hall v hv)),sum_const,smul_eq_mul] at hsplit
  obtain ⟨r,hr⟩ := directed_even G D
  omega

/-- Neighbours of a component of `J - u - w` inside `J`. -/
theorem cluster_nb {v₀ : V} :
    ∀ v ∈ cluster G ((J.erase u).erase w) v₀, ∀ z ∈ J, G.Adj v z →
      z ∈ cluster G ((J.erase u).erase w) v₀ ∨ z = u ∨ z = w := by
  intro v hv z hz he
  by_cases h₁ : z = u
  · exact .inr (.inl h₁)
  by_cases h₂ : z = w
  · exact .inr (.inr h₂)
  have hzL : z ∈ (J.erase u).erase w := mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hz⟩⟩
  exact .inl (mem_cluster.mpr ⟨hzL,(mem_cluster.mp hv).2.trans
    (show (remaining G ((J.erase u).erase w)).Adj v z from
      ⟨he,(mem_cluster.mp hv).1,hzL⟩).reachable⟩)

/-- A component of `J - u - w` avoiding `y`, started in a set `C` closed at every vertex other
than `w` and `y`, stays in `C`. -/
theorem cluster_closed {C : Finset V} {v₀ : V} (hv₀ : v₀ ∈ C)
    (closed : ∀ v ∈ C, v ≠ w → v ≠ y → ∀ z ∈ J, G.Adj v z → z ∈ C)
    (hy : y ∉ cluster G ((J.erase u).erase w) v₀) :
    cluster G ((J.erase u).erase w) v₀ ⊆ C := by
  intro z hz
  have h := propagate_reachable (mem_cluster.mp hz).2
    (fun z => z ∈ C ∧ (remaining G ((J.erase u).erase w)).Reachable v₀ z)
    ⟨hv₀,SimpleGraph.Reachable.refl _⟩ ?_
  · exact h.1
  rintro a b ⟨ha,hr⟩ ⟨he,haL,hbL⟩
  refine ⟨closed a ha (mem_erase.mp haL).1 ?_ b
    ((mem_erase.mp (mem_erase.mp hbL).2).2) he,hr.trans (show
      (remaining G ((J.erase u).erase w)).Adj a b from ⟨he,haL,hbL⟩).reachable⟩
  rintro rfl
  exact hy (mem_cluster.mpr ⟨haL,hr⟩)

/-- A heavy component in `J - u` lies in the component of `J - u - w` of its start when `w`
has no heavy edge. -/
theorem heavy_inside {Hg : SimpleGraph V} (hle : ∀ a b, Hg.Adj a b → G.Adj a b)
    (hw : ∀ z, ¬ Hg.Adj w z) {v₀ : V} (hv₀ : v₀ ≠ w) :
    cluster Hg (J.erase u) v₀ ⊆ cluster G ((J.erase u).erase w) v₀ := by
  intro z hz
  obtain ⟨hzL,hr⟩ := mem_cluster.mp hz
  have h := propagate_reachable hr
    (fun z => z ∈ (J.erase u).erase w ∧ (remaining G ((J.erase u).erase w)).Reachable v₀ z)
    ⟨mem_erase.mpr ⟨hv₀,?_⟩,SimpleGraph.Reachable.refl _⟩ ?_
  · exact mem_cluster.mpr h
  · by_contra hn
    -- `v₀` lies in `J - u`, because `z` is reachable from it there
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact hn hzL
    | cons he _ => exact hn he.2.1
  rintro a b ⟨haL,hr'⟩ ⟨he,-,hbL⟩
  have hbw : b ≠ w := by
    rintro rfl
    exact hw a he.symm
  have hbL' : b ∈ (J.erase u).erase w := mem_erase.mpr ⟨hbw,hbL⟩
  exact ⟨hbL',hr'.trans (show (remaining G ((J.erase u).erase w)).Adj a b from
    ⟨hle a b he,haL,hbL'⟩).reachable⟩

/-- A region whose outside neighbours are `s` and `w` sees `w`, when `s` alone does not
separate `J` and some vertex lies outside the region and `s`. -/
theorem region_exit (hb : Biconnected G J) {s : V} {P : Finset V}
    (hs : s ∈ J) (hP : P ⊆ J) (hsP : s ∉ P)
    (hy : y ∈ J) (hyP : y ∉ P) (hys : y ≠ s) (hne : P.Nonempty)
    (nb : ∀ v ∈ P, ∀ z ∈ J, G.Adj v z → z ∈ P ∨ z = s ∨ z = w) :
    ∃ v ∈ P, G.Adj v w := by
  have hsub : P ⊂ J.erase s :=
    ⟨fun z hz => mem_erase.mpr ⟨fun h => hsP (h ▸ hz),hP hz⟩,
      fun h => hyP (h (mem_erase.mpr ⟨hys,hy⟩))⟩
  obtain ⟨z,hz,t,ht,he,ht'⟩ := cross_of_connected (hb.erase s hs) hsub hne
  rcases nb z hz t (mem_erase.mp ht).2 he with h|h|h
  · exact absurd h ht'
  · exact absurd h (mem_erase.mp ht).1
  · exact ⟨z,hz,h ▸ he⟩

omit [DecidableEq V] in
/-- A vertex without edges is not reached from any other vertex. -/
theorem not_mem_cluster_of_isolated {Hg : SimpleGraph V} {L : Finset V} {v₀ : V}
    (hw : ∀ z, ¬ Hg.Adj w z) (hv₀ : v₀ ≠ w) : w ∉ cluster Hg L v₀ := by
  intro h
  exact propagate_reachable (mem_cluster.mp h).2 (fun z => z ≠ w) hv₀
    (fun a b _ he hb => hw a (hb ▸ he.1).symm) rfl

/-- A component of `L'` lying inside `L` lies inside the component of `L` of its start. -/
theorem cluster_sub_cluster {L L' : Finset V} {v₀ : V} (h : cluster G L' v₀ ⊆ L) :
    cluster G L' v₀ ⊆ cluster G L v₀ := by
  intro z hz
  have hv₀ : v₀ ∈ L' := by
    obtain ⟨p⟩ := (mem_cluster.mp hz).2
    cases p with
    | nil => exact (mem_cluster.mp hz).1
    | cons he _ => exact he.2.1
  have r := propagate_reachable (mem_cluster.mp hz).2
    (fun z => z ∈ cluster G L' v₀ ∧ z ∈ cluster G L v₀)
    ⟨cluster_self G hv₀,cluster_self G (h (cluster_self G hv₀))⟩ ?_
  · exact r.2
  rintro a b ⟨ha,ha'⟩ hab
  have hb : b ∈ cluster G L' v₀ := mem_cluster.mpr ⟨hab.2.2,(mem_cluster.mp ha).2.trans hab.reachable⟩
  exact ⟨hb,mem_cluster.mpr ⟨h hb,(mem_cluster.mp ha').2.trans
    (show (remaining G L).Adj a b from ⟨hab.1,(mem_cluster.mp ha').1,h hb⟩).reachable⟩⟩

/-- A heavy class avoiding `u`, when `w` has no heavy edge, lies in one component of
`J - u - w`. -/
theorem heavy_same_side {Hg : SimpleGraph V} (hle : ∀ a b, Hg.Adj a b → G.Adj a b ∧ a ∈ J ∧ b ∈ J)
    (hw : ∀ z, ¬ Hg.Adj w z) {v : V} (hvL : v ∈ (J.erase u).erase w)
    (hu : u ∉ cluster Hg J v) : cluster Hg J v ⊆ cluster G ((J.erase u).erase w) v := by
  intro z hz
  have r := propagate_reachable (mem_cluster.mp hz).2
    (fun z => z ∈ cluster Hg J v ∧ z ∈ cluster G ((J.erase u).erase w) v)
    ⟨cluster_self Hg (mem_erase.mp (mem_erase.mp hvL).2).2,cluster_self G hvL⟩ ?_
  · exact r.2
  rintro a b ⟨ha,ha'⟩ hab
  have hb : b ∈ cluster Hg J v := mem_cluster.mpr ⟨hab.2.2,(mem_cluster.mp ha).2.trans hab.reachable⟩
  have hbu : b ≠ u := fun h => hu (h ▸ hb)
  have hbw : b ≠ w := by
    rintro rfl
    exact hw a hab.1.symm
  have hbL : b ∈ (J.erase u).erase w := mem_erase.mpr ⟨hbw,mem_erase.mpr ⟨hbu,hab.2.2⟩⟩
  exact ⟨hb,mem_cluster.mpr ⟨hbL,(mem_cluster.mp ha').2.trans
    (show (remaining G ((J.erase u).erase w)).Adj a b from
      ⟨(hle a b hab.1).1,(mem_cluster.mp ha').1,hbL⟩).reachable⟩⟩

/-- The heavy graph of a block: the edges of `G` inside `J` with an end in `O`. -/
def heavyGraph (G : SimpleGraph V) (J O : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ J ∧ b ∈ J ∧ (a ∈ O ∨ b ∈ O)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Splitting the selected clusters inside `K` by whether they meet the complement of `W`:
those inside `W` are single vertices. -/
theorem inside_terms {Hi : SimpleGraph V} {U W K : Finset V} (hUW : U ⊆ W)
    (simple : SimpleOutside Hi J W) :
    (∑ Q ∈ inside Hi J U K, ((Q ∩ W).card : ℤ)) =
      (∑ Q ∈ inside Hi J W K, (((Q ∩ W).card : ℤ) - 2)) +
        (inside Hi J U K).card + (inside Hi J W K).card := by
  have hsub : inside Hi J W K ⊆ inside Hi J U K := by
    intro Q hQ
    obtain ⟨hs,hk⟩ := mem_filter.mp hQ
    obtain ⟨hc,hn⟩ := mem_selected.mp hs
    exact mem_filter.mpr ⟨mem_selected.mpr ⟨hc,hn.mono (sdiff_subset_sdiff Subset.rfl hUW)⟩,hk⟩
  have hone : ∀ Q ∈ inside Hi J U K \ inside Hi J W K, ((Q ∩ W).card : ℤ) = 1 := by
    intro Q hQ
    obtain ⟨hQU,hQW⟩ := mem_sdiff.mp hQ
    obtain ⟨hs,hk⟩ := mem_filter.mp hQU
    obtain ⟨hc,-⟩ := mem_selected.mp hs
    have hQsub : Q ⊆ W := by
      by_contra h
      obtain ⟨z,hz,hzW⟩ := not_subset.mp h
      exact hQW (mem_filter.mpr ⟨mem_selected.mpr ⟨hc,⟨z,mem_sdiff.mpr ⟨hz,hzW⟩⟩⟩,hk⟩)
    rw [inter_eq_left.mpr hQsub,simple Q hc hQsub]
    rfl
  have h1 : (∑ Q ∈ inside Hi J U K \ inside Hi J W K, ((Q ∩ W).card : ℤ)) =
      ((inside Hi J U K).card : ℤ) - (inside Hi J W K).card := by
    rw [sum_congr rfl hone,sum_const,card_sdiff_of_subset hsub,nsmul_eq_mul,mul_one,
      Nat.cast_sub (card_le_card hsub)]
  have h2 : (∑ Q ∈ inside Hi J W K, (((Q ∩ W).card : ℤ) - 2)) =
      (∑ Q ∈ inside Hi J W K, ((Q ∩ W).card : ℤ)) - 2 * (inside Hi J W K).card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [← sum_sdiff hsub]
  linarith

/-- The vertices of `C ∩ W` absorbed in selected clusters lie in the clusters inside `K`. -/
theorem absorbed_card {Hi T : SimpleGraph V} {U W K C : Finset V} (hHT : Hi ≤ T)
    (hK : K ∈ clusters T J) (hCK : C ⊆ K) :
    ((C ∩ W).filter fun c => ¬ cluster Hi J c ⊆ U).card ≤
      ∑ Q ∈ inside Hi J U K, (Q ∩ W).card := by
  refine (card_le_card ?_).trans card_biUnion_le
  intro c hc
  obtain ⟨hcCW,hcU⟩ := mem_filter.mp hc
  obtain ⟨hcC,hcW⟩ := mem_inter.mp hcCW
  have hcJ : c ∈ J := component_sub hK (hCK hcC)
  refine mem_biUnion.mpr ⟨cluster Hi J c,mem_filter.mpr ⟨mem_selected.mpr
    ⟨mem_image_of_mem _ hcJ,?_⟩,?_⟩,mem_inter.mpr ⟨cluster_self Hi hcJ,hcW⟩⟩
  · obtain ⟨z,hz,hzU⟩ := not_subset.mp hcU
    exact ⟨z,mem_sdiff.mpr ⟨hz,hzU⟩⟩
  · exact contains_component hHT (mem_image_of_mem _ hcJ) (cluster_self Hi hcJ) hK (hCK hcC)

/-- The far-side count without any assumption on `Y`: if the isolate `X` and its ordinary
owner `u` separate `J`, then `C` holds at least two vertices of `K`. -/
theorem far_count (hb : Biconnected G J) {O K C : Finset V} {X Y : V}
    (hC : C ⊆ J) (hXC : X ∈ C) (hYC : Y ∈ C) (hXY : X ≠ Y)
    (types : ∀ v ∈ C, v ∈ O ∨ v ∈ K ∨ v = X ∨ v = Y)
    (deg2 : ∀ v ∈ J, v ∈ O → (J.filter (G.Adj v)).card = 2)
    (deg3 : ∀ v ∈ J, v ∈ K → (J.filter (G.Adj v)).card = 3)
    (closed : ∀ v ∈ C, v ≠ X → v ≠ Y → ∀ z ∈ J, G.Adj v z → z ∈ C)
    (isoX : ∀ z ∈ J, G.Adj X z → z ∉ O) (XO : X ∉ O) (YO : Y ∉ O)
    (hu : u ∈ C) (huO : u ∈ O) (sep : ¬connectedOn G ((J.erase u).erase X)) :
    2 ≤ (C.filter (· ∈ K)).card := by
  have huJ := hC hu
  have hXJ := hC hXC
  have hYJ := hC hYC
  have huX : u ≠ X := fun h => XO (h ▸ huO)
  have huY : u ≠ Y := fun h => YO (h ▸ huO)
  have hnX : ¬ G.Adj u X := fun h => isoX u huJ h.symm huO
  set L := (J.erase u).erase X with hL
  have hYL : Y ∈ L := mem_erase.mpr ⟨hXY.symm,mem_erase.mpr ⟨huY.symm,hYJ⟩⟩
  obtain ⟨a,b,hab,ha,hb',hba,cov⟩ := split_two hb huJ hXJ huX (deg2 u huJ huO) hnX sep
  -- the neighbour whose component avoids `Y`
  obtain ⟨f,e,hfe,hf,hYf,hef⟩ : ∃ f e, J.filter (G.Adj u) = {f,e} ∧ f ∈ L ∧
      Y ∉ cluster G L f ∧ e ∉ cluster G L f := by
    have hab' : a ∉ cluster G L b :=
      fun h => hba (mem_cluster.mpr ⟨hb',(mem_cluster.mp h).2.symm⟩)
    rcases cov Y hYL with h|h
    · refine ⟨b,a,by rw [hab,pair_comm],hb',fun h' => hba ?_,hab'⟩
      exact mem_cluster.mpr ⟨hb',(mem_cluster.mp h).2.trans (mem_cluster.mp h').2.symm⟩
    · refine ⟨a,b,hab,ha,fun h' => hba ?_,hba⟩
      exact mem_cluster.mpr ⟨hb',(mem_cluster.mp h').2.trans (mem_cluster.mp h).2.symm⟩
  have hfJ : f ∈ J := (mem_erase.mp (mem_erase.mp hf).2).2
  have hfu : G.Adj u f := (mem_filter.mp (show f ∈ J.filter (G.Adj u) by
    rw [hfe]; exact mem_insert_self _ _)).2
  have hfC : f ∈ C := closed u hu huX huY f hfJ hfu
  have hAC : cluster G L f ⊆ C := cluster_closed hfC closed hYf
  have hAL : cluster G L f ⊆ L := filter_subset _ _
  have hAJ : cluster G L f ⊆ J := hAL.trans ((erase_subset _ _).trans (erase_subset _ _))
  have huA : u ∉ cluster G L f := fun h => (mem_erase.mp (mem_erase.mp (hAL h)).2).1 rfl
  have hXA : X ∉ cluster G L f := fun h => (mem_erase.mp (hAL h)).1 rfl
  have hone : ((cluster G L f).filter (G.Adj · u)).card = 1 := by
    rw [card_eq_one]
    refine ⟨f,?_⟩
    ext z
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,hzu⟩
      have : z ∈ J.filter (G.Adj u) := mem_filter.mpr ⟨hAJ hz,hzu.symm⟩
      rw [hfe] at this
      rcases mem_insert.mp this with h|h
      · exact h
      · exact absurd (mem_singleton.mp h ▸ hz) hef
    · rintro rfl
      exact ⟨cluster_self G hf,hfu.symm⟩
  have hdeg : ∀ v ∈ cluster G L f,
      ((J.filter (G.Adj v)).card = 2 ∧ ¬ G.Adj v X) ∨ (J.filter (G.Adj v)).card = 3 := by
    intro v hv
    rcases types v (hAC hv) with h|h|h|h
    · exact .inl ⟨deg2 v (hAJ hv) h,fun h' => isoX v (hAJ hv) h'.symm h⟩
    · exact .inr (deg3 v (hAJ hv) h)
    · exact absurd (h ▸ hv) hXA
    · exact absurd (h ▸ hv) hYf
  have h3 := region_three hb huJ hXJ huX hAJ huA hXA hYJ hYf huY.symm ⟨f,cluster_self G hf⟩
    cluster_nb hone hdeg
  refine h3.trans (card_le_card fun v hv => ?_)
  obtain ⟨hvA,hv3⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hAC hvA,?_⟩
  rcases types v (hAC hvA) with h|h|h|h
  · rw [deg2 v (hAJ hvA) h] at hv3
    omega
  · exact h
  · exact absurd (h ▸ hvA) hXA
  · exact absurd (h ▸ hvA) hYf

/-- The configuration at a small image with two uncounted isolates `X` and `Y`: `C` is the
selected component, `O` the ordinary and `K` the counted vertices, `Hg` the heavy edges. -/
structure Small (G Hg : SimpleGraph V) (J O K C : Finset V) (X Y : V) : Prop where
  bic : Biconnected G J
  sub : C ⊆ J
  memX : X ∈ C
  memY : Y ∈ C
  ne : X ≠ Y
  types : ∀ v ∈ C, v ∈ O ∨ v ∈ K ∨ v = X ∨ v = Y
  XO : X ∉ O
  YO : Y ∉ O
  XK : X ∉ K
  YK : Y ∉ K
  OK : ∀ v ∈ O, v ∉ K
  deg2 : ∀ v ∈ J, v ∈ O → (J.filter (G.Adj v)).card = 2
  deg3 : ∀ v ∈ J, v ∈ K → (J.filter (G.Adj v)).card = 3
  closed : ∀ v ∈ C, v ≠ X → v ≠ Y → ∀ z ∈ J, G.Adj v z → z ∈ C
  isoX : ∀ z ∈ J, G.Adj X z → z ∉ O
  isoY : ∀ z ∈ J, G.Adj Y z → z ∉ O
  hle : ∀ a b, Hg.Adj a b → G.Adj a b ∧ a ∈ J ∧ b ∈ J ∧ (a ∈ O ∨ b ∈ O)
  hge : ∀ v ∈ J, v ∈ O → ∀ z ∈ J, G.Adj v z → Hg.Adj v z

namespace Small
variable {Hg : SimpleGraph V} {O K C : Finset V} {X Y : V}

theorem swap (s : Small G Hg J O K C X Y) : Small G Hg J O K C Y X where
  bic := s.bic
  sub := s.sub
  memX := s.memY
  memY := s.memX
  ne := s.ne.symm
  types v hv := by rcases s.types v hv with h|h|h|h <;> tauto
  XO := s.YO
  YO := s.XO
  XK := s.YK
  YK := s.XK
  OK := s.OK
  deg2 := s.deg2
  deg3 := s.deg3
  closed v hv h₁ h₂ := s.closed v hv h₂ h₁
  isoX := s.isoY
  isoY := s.isoX
  hle := s.hle
  hge := s.hge

theorem noX (s : Small G Hg J O K C X Y) (z : V) : ¬ Hg.Adj X z := by
  intro h
  obtain ⟨he,-,hz,ho⟩ := s.hle X z h
  rcases ho with h'|h'
  · exact s.XO h'
  · exact s.isoX z hz he h'

theorem heavy_closed (s : Small G Hg J O K C X Y) {L : Finset V} {v₀ : V} (hv₀ : v₀ ∈ C) :
    cluster Hg L v₀ ⊆ C := by
  intro z hz
  refine propagate_reachable (mem_cluster.mp hz).2 (fun z => z ∈ C) hv₀ ?_
  rintro a b ha ⟨he,-,-⟩
  obtain ⟨hg,haJ,hbJ,ho⟩ := s.hle a b he
  by_cases hX : a = X
  · subst hX
    exact absurd he (s.noX b)
  by_cases hY : a = Y
  · subst hY
    exact absurd he (s.swap.noX b)
  exact s.closed a ha hX hY b hbJ hg

/-- A vertex of `C` other than `X` and `Y` is counted exactly when it has degree three. -/
theorem three_iff (s : Small G Hg J O K C X Y) {v : V} (hv : v ∈ C) (hX : v ≠ X) (hY : v ≠ Y) :
    (J.filter (G.Adj v)).card = 3 ↔ v ∈ K := by
  constructor
  · intro h
    rcases s.types v hv with h'|h'|h'|h'
    · rw [s.deg2 v (s.sub hv) h'] at h
      omega
    · exact h'
    · exact absurd h' hX
    · exact absurd h' hY
  · exact s.deg3 v (s.sub hv)

/-- The two sides of the separation by the isolate `X` and its owner `u`. The far side (the
component of `J - u - X` avoiding `Y`) lies in `C`, has at least two counted vertices, sees
`X`, and contains a counted vertex of the heavy class of `u`; so does the near side. -/
theorem side (s : Small G Hg J O K C X Y) {u : V} (hu : u ∈ C) (huO : u ∈ O)
    (sep : ¬connectedOn G ((J.erase u).erase X)) :
    ∃ f e, J.filter (G.Adj u) = {f,e} ∧
      f ∈ (J.erase u).erase X ∧ e ∈ (J.erase u).erase X ∧
      Y ∉ cluster G ((J.erase u).erase X) f ∧ Y ∈ cluster G ((J.erase u).erase X) e ∧
      e ∉ cluster G ((J.erase u).erase X) f ∧
      (∀ z ∈ (J.erase u).erase X,
        z ∈ cluster G ((J.erase u).erase X) f ∨ z ∈ cluster G ((J.erase u).erase X) e) ∧
      cluster G ((J.erase u).erase X) f ⊆ C ∧
      2 ≤ ((cluster G ((J.erase u).erase X) f).filter (· ∈ K)).card ∧
      (∃ v ∈ cluster G ((J.erase u).erase X) f, G.Adj v X) ∧
      (∃ t ∈ cluster G ((J.erase u).erase X) f, t ∈ K ∧ t ∈ cluster Hg J u) ∧
      (∃ t ∈ cluster G ((J.erase u).erase X) e, t ∈ K ∧ t ∈ C ∧ t ∈ cluster Hg J u) := by
  have huJ := s.sub hu
  have hXJ := s.sub s.memX
  have hYJ := s.sub s.memY
  have huX : u ≠ X := fun h => s.XO (h ▸ huO)
  have huY : u ≠ Y := fun h => s.YO (h ▸ huO)
  have hnX : ¬ G.Adj u X := fun h => s.isoX u huJ h.symm huO
  set L := (J.erase u).erase X with hL
  have hYL : Y ∈ L := mem_erase.mpr ⟨s.ne.symm,mem_erase.mpr ⟨huY.symm,hYJ⟩⟩
  obtain ⟨f,e,hfe,hf,he,hYf,hYe,hef,cover⟩ : ∃ f e, J.filter (G.Adj u) = {f,e} ∧ f ∈ L ∧
      e ∈ L ∧ Y ∉ cluster G L f ∧ Y ∈ cluster G L e ∧ e ∉ cluster G L f ∧
      ∀ z ∈ L, z ∈ cluster G L f ∨ z ∈ cluster G L e := by
    obtain ⟨a,b,hab,ha,hb,hba,cov⟩ := split_two s.bic huJ hXJ huX (s.deg2 u huJ huO) hnX sep
    have hab' : a ∉ cluster G L b :=
      fun h => hba (mem_cluster.mpr ⟨hb,(mem_cluster.mp h).2.symm⟩)
    rcases cov Y hYL with h|h
    · refine ⟨b,a,by rw [hab,pair_comm],hb,ha,fun h' => hba ?_,h,hab',
        fun z hz => (cov z hz).symm⟩
      exact mem_cluster.mpr ⟨hb,(mem_cluster.mp h).2.trans (mem_cluster.mp h').2.symm⟩
    · refine ⟨a,b,hab,ha,hb,fun h' => hba ?_,h,hba,cov⟩
      exact mem_cluster.mpr ⟨hb,(mem_cluster.mp h').2.trans (mem_cluster.mp h).2.symm⟩
  have hfJ : f ∈ J := (mem_erase.mp (mem_erase.mp hf).2).2
  have heJ : e ∈ J := (mem_erase.mp (mem_erase.mp he).2).2
  have hfu : G.Adj u f := (mem_filter.mp (show f ∈ J.filter (G.Adj u) by
    rw [hfe]; exact mem_insert_self _ _)).2
  have heu : G.Adj u e := (mem_filter.mp (show e ∈ J.filter (G.Adj u) by
    rw [hfe]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hfC : f ∈ C := s.closed u hu huX huY f hfJ hfu
  have heC : e ∈ C := s.closed u hu huX huY e heJ heu
  have hAC : cluster G L f ⊆ C := cluster_closed hfC s.closed hYf
  have hAL : cluster G L f ⊆ L := filter_subset _ _
  have hAJ : cluster G L f ⊆ J := hAL.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hNJ : cluster G L e ⊆ J :=
    (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have huA : u ∉ cluster G L f := fun h => (mem_erase.mp (mem_erase.mp (hAL h)).2).1 rfl
  have hXA : X ∉ cluster G L f := fun h => (mem_erase.mp (hAL h)).1 rfl
  have hfN : f ∉ cluster G L e := fun h => hef (mem_cluster.mpr ⟨he,(mem_cluster.mp h).2.symm⟩)
  have single : ∀ (S : Finset V) (g g' : V), J.filter (G.Adj u) = {g,g'} → g ∈ S → g' ∉ S →
      S ⊆ J → (S.filter (G.Adj · u)).card = 1 := by
    intro S g g' hgg hgS hgS' hSJ
    rw [card_eq_one]
    refine ⟨g,?_⟩
    ext z
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,hzu⟩
      have : z ∈ J.filter (G.Adj u) := mem_filter.mpr ⟨hSJ hz,hzu.symm⟩
      rw [hgg] at this
      rcases mem_insert.mp this with h|h
      · exact h
      · exact absurd (mem_singleton.mp h ▸ hz) hgS'
    · rintro rfl
      have : z ∈ J.filter (G.Adj u) := by rw [hgg]; exact mem_insert_self _ _
      exact ⟨hgS,(mem_filter.mp this).2.symm⟩
  have hfe' : J.filter (G.Adj u) = {e,f} := by rw [hfe,pair_comm]
  have hone : ((cluster G L f).filter (G.Adj · u)).card = 1 :=
    single _ f e hfe (cluster_self G hf) hef hAJ
  have hdeg : ∀ v ∈ cluster G L f,
      ((J.filter (G.Adj v)).card = 2 ∧ ¬ G.Adj v X) ∨ (J.filter (G.Adj v)).card = 3 := by
    intro v hv
    rcases s.types v (hAC hv) with h|h|h|h
    · exact .inl ⟨s.deg2 v (hAJ hv) h,fun h' => s.isoX v (hAJ hv) h'.symm h⟩
    · exact .inr (s.deg3 v (hAJ hv) h)
    · exact absurd (h ▸ hv) hXA
    · exact absurd (h ▸ hv) hYf
  have hne : (cluster G L f).Nonempty := ⟨f,cluster_self G hf⟩
  have hthree := region_three s.bic huJ hXJ huX hAJ huA hXA hYJ hYf huY.symm hne
    cluster_nb hone hdeg
  have hfilt : (cluster G L f).filter (fun v => (J.filter (G.Adj v)).card = 3) =
      (cluster G L f).filter (· ∈ K) :=
    filter_congr fun v hv => s.three_iff (hAC hv) (fun h => hXA (h ▸ hv)) (fun h => hYf (h ▸ hv))
  rw [hfilt] at hthree
  have hexit := region_exit (w := X) s.bic huJ hAJ huA hYJ hYf huY.symm hne cluster_nb
  have hHgG : ∀ a b, Hg.Adj a b → G.Adj a b := fun a b h => (s.hle a b h).1
  have toClass : ∀ g, g ∈ J → G.Adj u g → ∀ z, z ∈ cluster Hg (J.erase u) g →
      z ∈ cluster Hg J u := by
    intro g hgJ hgu z hz
    obtain ⟨hzL,hr⟩ := mem_cluster.mp hz
    refine mem_cluster.mpr ⟨(mem_erase.mp hzL).2,?_⟩
    have h1 : (remaining Hg J).Adj u g := ⟨s.hge u huJ huO g hgJ hgu,huJ,hgJ⟩
    exact h1.reachable.trans (hr.mono (remaining_mono Hg (erase_subset u J)))
  -- the far half of the class of `u`
  have hDf : cluster Hg (J.erase u) f ⊆ cluster G L f :=
    heavy_inside hHgG s.noX (mem_erase.mp hf).1
  have hDfone : ((cluster Hg (J.erase u) f).filter (G.Adj · u)).card = 1 :=
    single _ f e hfe (cluster_self Hg (mem_erase.mpr ⟨hfu.ne.symm,hfJ⟩))
      (fun h => hef (hDf h)) (hDf.trans hAJ)
  obtain ⟨t,htD,htO⟩ := class_half s.hge s.deg2 huJ hDfone
  have htA := hDf htD
  have htK : t ∈ K := by
    rcases s.types t (hAC htA) with h|h|h|h
    · exact absurd h htO
    · exact h
    · exact absurd (h ▸ htA) hXA
    · exact absurd (h ▸ htA) hYf
  -- the near half of the class of `u`
  have hDe : cluster Hg (J.erase u) e ⊆ cluster G L e :=
    heavy_inside hHgG s.noX (mem_erase.mp he).1
  have hDeone : ((cluster Hg (J.erase u) e).filter (G.Adj · u)).card = 1 :=
    single _ e f hfe' (cluster_self Hg (mem_erase.mpr ⟨heu.ne.symm,heJ⟩))
      (fun h => hfN (hDe h)) (hDe.trans hNJ)
  obtain ⟨t',htD',htO'⟩ := class_half s.hge s.deg2 huJ hDeone
  have htC' : t' ∈ C := s.heavy_closed heC htD'
  have htN' := hDe htD'
  have heY : e ≠ Y := fun h => s.isoY u huJ (h ▸ heu).symm huO
  have htK' : t' ∈ K := by
    rcases s.types t' htC' with h|h|h|h
    · exact absurd h htO'
    · exact h
    · exact absurd h (mem_erase.mp (mem_cluster.mp htN').1).1
    · exact absurd (h ▸ htD') (not_mem_cluster_of_isolated s.swap.noX heY)
  exact ⟨f,e,hfe,hf,he,hYf,hYe,hef,cover,hAC,hthree,hexit,
    ⟨t,htA,htK,toClass f hfJ hfu t htD⟩,⟨t',htN',htK',htC',toClass e heJ heu t' htD'⟩⟩

/-- With the counted vertices of `C` among `t₀, t₁, p, q`, where `t₀, t₁` lie in the class of
`u` on the two sides of `J - u - X`, and `p, q` are other counted vertices on the two sides,
the class of `p` would join both sides without passing `u`. -/
theorem four_split (s : Small G Hg J O K C X Y)
    (cls : ∀ v ∈ C, v ∈ O → ((cluster Hg J v).filter (· ∈ K)).card = 2)
    (cover : ∀ t ∈ C, t ∈ K → ∃ v ∈ C, v ∈ O ∧ t ∈ cluster Hg J v)
    {u f e : V} (hu : u ∈ C) (huO : u ∈ O)
    (he : e ∈ (J.erase u).erase X) (hef : e ∉ cluster G ((J.erase u).erase X) f)
    {t₀ t₁ p q : V}
    (h₁ : t₁ ∈ cluster G ((J.erase u).erase X) f) (h₁Q : t₁ ∈ cluster Hg J u) (h₁K : t₁ ∈ K)
    (h₀ : t₀ ∈ cluster G ((J.erase u).erase X) e) (h₀Q : t₀ ∈ cluster Hg J u) (h₀K : t₀ ∈ K)
    (hp : p ∈ cluster G ((J.erase u).erase X) f) (hpC : p ∈ C) (hpK : p ∈ K) (hpt : p ≠ t₁)
    (hq : q ∈ cluster G ((J.erase u).erase X) e)
    (hall : ∀ z ∈ C, z ∈ K → z = t₀ ∨ z = t₁ ∨ z = p ∨ z = q) : False := by
  set L := (J.erase u).erase X with hL
  have dis : ∀ z, z ∈ cluster G L f → z ∈ cluster G L e → False := fun z h1 h2 =>
    hef (mem_cluster.mpr ⟨he,(mem_cluster.mp h1).2.trans (mem_cluster.mp h2).2.symm⟩)
  have h01 : t₀ ≠ t₁ := fun h => dis t₁ h₁ (h ▸ h₀)
  have hQ : (cluster Hg J u).filter (· ∈ K) = {t₀,t₁} := by
    refine (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨h₀Q,h₀K⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨h₁Q,h₁K⟩))) ?_).symm
    rw [cls u hu huO,card_pair h01]
  have same : ∀ {v z : V}, z ∈ cluster Hg J v → z ∈ cluster Hg J u → u ∈ cluster Hg J v :=
    fun {v z} h1 h2 => mem_cluster.mpr ⟨s.sub hu,(mem_cluster.mp h1).2.trans (mem_cluster.mp h2).2.symm⟩
  have hpQ : p ∉ cluster Hg J u := by
    intro h
    have : p ∈ (cluster Hg J u).filter (· ∈ K) := mem_filter.mpr ⟨h,hpK⟩
    rw [hQ] at this
    rcases mem_insert.mp this with h'|h'
    · exact dis p hp (h' ▸ h₀)
    · exact hpt (mem_singleton.mp h')
  obtain ⟨v,hvC,hvO,hpv⟩ := cover p hpC hpK
  have huv : u ∉ cluster Hg J v := by
    intro h
    exact hpQ (mem_cluster.mpr ⟨(mem_cluster.mp hpv).1,
      (mem_cluster.mp h).2.symm.trans (mem_cluster.mp hpv).2⟩)
  obtain ⟨p',hp',hpp'⟩ := exists_mem_ne (show 1 < ((cluster Hg J v).filter (· ∈ K)).card by
    rw [cls v hvC hvO]; norm_num) p
  obtain ⟨hp'v,hp'K⟩ := mem_filter.mp hp'
  have hp'C : p' ∈ C := s.heavy_closed hvC hp'v
  have hp'q : p' = q := by
    rcases hall p' hp'C hp'K with h|h|h|h
    · exact absurd (same hp'v (h ▸ h₀Q)) huv
    · exact absurd (same hp'v (h ▸ h₁Q)) huv
    · exact absurd h hpp'
    · exact h
  have hvL : v ∈ L := by
    refine mem_erase.mpr ⟨fun h => s.XO (h ▸ hvO),mem_erase.mpr ⟨?_,s.sub hvC⟩⟩
    rintro rfl
    exact huv (cluster_self Hg (s.sub hu))
  have hside := heavy_same_side (fun a b h => ⟨(s.hle a b h).1,(s.hle a b h).2.1,
    (s.hle a b h).2.2.1⟩) s.noX hvL huv
  have hpL := hside hpv
  have hqL := hside (hp'q ▸ hp'v)
  exact dis q (mem_cluster.mpr ⟨(mem_cluster.mp hqL).1,
    ((mem_cluster.mp hp).2.trans (mem_cluster.mp hpL).2.symm).trans (mem_cluster.mp hqL).2⟩) hq

/-- If the owner `u` of `X` is outside the far side `B` of `Y`, the configuration is impossible:
`B` lies on one side of `J - u - X`; on the far side of `X` it cannot see `Y`, and on the near
side the four counted vertices contradict `four_split`. -/
theorem case_out (s : Small G Hg J O K C X Y)
    (cnt4 : (C.filter (· ∈ K)).card ≤ 4)
    (cls : (C.filter (· ∈ K)).card = 4 →
      ∀ v ∈ C, v ∈ O → ((cluster Hg J v).filter (· ∈ K)).card = 2)
    (cover : (C.filter (· ∈ K)).card = 4 →
      ∀ t ∈ C, t ∈ K → ∃ v ∈ C, v ∈ O ∧ t ∈ cluster Hg J v)
    {u u' f' : V} (hu : u ∈ C) (huO : u ∈ O) (sepX : ¬connectedOn G ((J.erase u).erase X))
    (hf' : f' ∈ (J.erase u').erase Y) (hXB : X ∉ cluster G ((J.erase u').erase Y) f')
    (hBC : cluster G ((J.erase u').erase Y) f' ⊆ C)
    (hB2 : 2 ≤ ((cluster G ((J.erase u').erase Y) f').filter (· ∈ K)).card)
    (hBY : ∃ v ∈ cluster G ((J.erase u').erase Y) f', G.Adj v Y)
    (huB : u ∉ cluster G ((J.erase u').erase Y) f') : False := by
  obtain ⟨f,e,-,hf,he,hYf,-,hef,covX,hAC,hA2,-,⟨t₁,h₁,h₁K,h₁Q⟩,⟨t₀,h₀,h₀K,h₀C,h₀Q⟩⟩ :=
    s.side hu huO sepX
  set L := (J.erase u).erase X with hL
  set B := cluster G ((J.erase u').erase Y) f' with hB
  have hBL : B ⊆ L := by
    intro z hz
    have hzL' := (mem_cluster.mp hz).1
    exact mem_erase.mpr ⟨fun h => hXB (h ▸ hz),
      mem_erase.mpr ⟨fun h => huB (h ▸ hz),(mem_erase.mp (mem_erase.mp hzL').2).2⟩⟩
  have hBsub : B ⊆ cluster G L f' := cluster_sub_cluster hBL
  have hf'L : f' ∈ L := hBL (cluster_self G hf')
  have dis : ∀ z, z ∈ cluster G L f → z ∈ cluster G L e → False := fun z h1 h2 =>
    hef (mem_cluster.mpr ⟨he,(mem_cluster.mp h1).2.trans (mem_cluster.mp h2).2.symm⟩)
  have into : ∀ g, f' ∈ cluster G L g → B ⊆ cluster G L g := fun g hg z hz =>
    mem_cluster.mpr ⟨(mem_cluster.mp (hBsub hz)).1,
      (mem_cluster.mp hg).2.trans (mem_cluster.mp (hBsub hz)).2⟩
  rcases covX f' hf'L with hA|hN
  · obtain ⟨v,hv,hvY⟩ := hBY
    rcases cluster_nb v (into f hA hv) Y (s.sub s.memY) hvY with h|h|h
    · exact hYf h
    · exact s.YO (h ▸ huO)
    · exact s.ne h.symm
  · have hBN := into e hN
    have hdisj : Disjoint ((cluster G L f).filter (· ∈ K)) (B.filter (· ∈ K)) :=
      disjoint_left.mpr fun z h1 h2 => dis z (mem_filter.mp h1).1 (hBN (mem_filter.mp h2).1)
    have hsub : (cluster G L f).filter (· ∈ K) ∪ B.filter (· ∈ K) ⊆ C.filter (· ∈ K) := by
      intro z hz
      rcases mem_union.mp hz with h|h
      · exact mem_filter.mpr ⟨hAC (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨hBC (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at hcard
    have h4 : (C.filter (· ∈ K)).card = 4 := by omega
    have heq : (cluster G L f).filter (· ∈ K) ∪ B.filter (· ∈ K) = C.filter (· ∈ K) :=
      eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)
    have h₀B : t₀ ∈ B := by
      have : t₀ ∈ C.filter (· ∈ K) := mem_filter.mpr ⟨h₀C,h₀K⟩
      rw [← heq] at this
      rcases mem_union.mp this with h|h
      · exact absurd h₀ (fun h' => dis t₀ (mem_filter.mp h).1 h')
      · exact (mem_filter.mp h).1
    obtain ⟨p,hpA,hpt⟩ := exists_mem_ne
      (show 1 < ((cluster G L f).filter (· ∈ K)).card by omega) t₁
    obtain ⟨q,hqB,hqt⟩ := exists_mem_ne (show 1 < (B.filter (· ∈ K)).card by omega) t₀
    have cA : ((cluster G L f).filter (· ∈ K)).card = 2 := by omega
    have cB : (B.filter (· ∈ K)).card = 2 := by omega
    have hA' : (cluster G L f).filter (· ∈ K) = {t₁,p} := by
      refine (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨h₁,h₁K⟩)
        (singleton_subset_iff.mpr hpA)) ?_).symm
      rw [card_pair hpt.symm]
      exact cA.le
    have hB' : B.filter (· ∈ K) = {t₀,q} := by
      refine (eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨h₀B,h₀K⟩)
        (singleton_subset_iff.mpr hqB)) ?_).symm
      rw [card_pair hqt.symm]
      exact cB.le
    refine s.four_split (cls h4) (cover h4) hu huO he hef h₁ h₁Q h₁K h₀ h₀Q h₀K
      (mem_filter.mp hpA).1 (hAC (mem_filter.mp hpA).1) (mem_filter.mp hpA).2 hpt
      (hBN (mem_filter.mp hqB).1) ?_
    intro z hzC hzK
    have : z ∈ C.filter (· ∈ K) := mem_filter.mpr ⟨hzC,hzK⟩
    rw [← heq,hA',hB'] at this
    simp only [mem_union,mem_insert,mem_singleton] at this
    tauto

/-- The cross position: `u` in the far side `B` of `Y` and `u'` in the far side `A` of `X`.
The part of `A` on the near side of `Y` has at least two counted vertices. -/
theorem cross_count (s : Small G Hg J O K C X Y) {u u' f f' e' : V}
    (huO : u ∈ O) (hu'O : u' ∈ O) (hu'J : u' ∈ J)
    (hYf : Y ∉ cluster G ((J.erase u).erase X) f)
    (hAC : cluster G ((J.erase u).erase X) f ⊆ C)
    (hfe' : J.filter (G.Adj u') = {f',e'}) (he' : e' ∈ (J.erase u').erase Y)
    (hef' : e' ∉ cluster G ((J.erase u').erase Y) f')
    (huB : u ∈ cluster G ((J.erase u').erase Y) f')
    (hu'A : u' ∈ cluster G ((J.erase u).erase X) f) :
    2 ≤ ((cluster G ((J.erase u).erase X) f ∩ cluster G ((J.erase u').erase Y) e').filter
      (· ∈ K)).card := by
  set A := cluster G ((J.erase u).erase X) f with hA
  set N' := cluster G ((J.erase u').erase Y) e' with hN'
  have hXJ := s.sub s.memX
  have hYJ := s.sub s.memY
  have hAL : A ⊆ (J.erase u).erase X := filter_subset _ _
  have hAJ : A ⊆ J := hAL.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hXA : X ∉ A := fun h => (mem_erase.mp (hAL h)).1 rfl
  have huA : u ∉ A := fun h => (mem_erase.mp (mem_erase.mp (hAL h)).2).1 rfl
  have hN'L : N' ⊆ (J.erase u').erase Y := filter_subset _ _
  have hu'N : u' ∉ N' := fun h => (mem_erase.mp (mem_erase.mp (hN'L h)).2).1 rfl
  have disB : ∀ z, z ∈ cluster G ((J.erase u').erase Y) f' → z ∈ N' → False := fun z h1 h2 =>
    hef' (mem_cluster.mpr ⟨he',(mem_cluster.mp h1).2.trans (mem_cluster.mp h2).2.symm⟩)
  have hu'X : u' ≠ X := fun h => s.XO (h ▸ hu'O)
  have hu'Y : u' ≠ Y := fun h => s.YO (h ▸ hu'O)
  have he'u' : G.Adj u' e' := (mem_filter.mp (show e' ∈ J.filter (G.Adj u') by
    rw [hfe']; exact mem_insert_of_mem (mem_singleton_self _))).2
  have he'J : e' ∈ J := (mem_erase.mp (mem_erase.mp he').2).2
  have he'A : e' ∈ A := by
    rcases cluster_nb u' hu'A e' he'J he'u' with h|h|h
    · exact h
    · exact absurd (h ▸ cluster_self G he') (fun h' => disB u huB h')
    · exact absurd hu'O (s.isoX u' hu'J (h ▸ he'u').symm)
  have hne : (A ∩ N').Nonempty := ⟨e',mem_inter.mpr ⟨he'A,cluster_self G he'⟩⟩
  have nb : ∀ v ∈ A ∩ N', ∀ z ∈ J, G.Adj v z → z ∈ A ∩ N' ∨ z = u' ∨ z = X := by
    intro v hv z hz hvz
    obtain ⟨hvA,hvN⟩ := mem_inter.mp hv
    rcases cluster_nb v hvA z hz hvz with h₁|h₁|h₁
    · rcases cluster_nb v hvN z hz hvz with h₂|h₂|h₂
      · exact .inl (mem_inter.mpr ⟨h₁,h₂⟩)
      · exact .inr (.inl h₂)
      · exact absurd (h₂ ▸ h₁) (fun h => (show Y ∉ A from hYf) h)
    · rcases cluster_nb v hvN z hz hvz with h₂|h₂|h₂
      · exact absurd (h₁ ▸ h₂) (fun h => disB u huB h)
      · exact .inr (.inl h₂)
      · exact absurd (h₁.symm.trans h₂) (fun h => s.YO (h ▸ huO))
    · exact .inr (.inr h₁)
  have one : ((A ∩ N').filter (G.Adj · u')).card = 1 := by
    rw [card_eq_one]
    refine ⟨e',?_⟩
    ext z
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hz,hzu⟩
      have : z ∈ J.filter (G.Adj u') := mem_filter.mpr ⟨hAJ (mem_inter.mp hz).1,hzu.symm⟩
      rw [hfe'] at this
      rcases mem_insert.mp this with h|h
      · have hfN : f' ∈ N' := h ▸ (mem_inter.mp hz).2
        exact absurd hfN (fun h' => disB f' (cluster_self G (hN'L h')) h')
      · exact mem_singleton.mp h
    · rintro rfl
      exact ⟨mem_inter.mpr ⟨he'A,cluster_self G he'⟩,he'u'.symm⟩
  have deg : ∀ v ∈ A ∩ N',
      ((J.filter (G.Adj v)).card = 2 ∧ ¬ G.Adj v X) ∨ (J.filter (G.Adj v)).card = 3 := by
    intro v hv
    have hvA := (mem_inter.mp hv).1
    rcases s.types v (hAC hvA) with h|h|h|h
    · exact .inl ⟨s.deg2 v (hAJ hvA) h,fun h' => s.isoX v (hAJ hvA) h'.symm h⟩
    · exact .inr (s.deg3 v (hAJ hvA) h)
    · exact absurd (h ▸ hvA) hXA
    · exact absurd (h ▸ hvA) hYf
  have h3 := region_three s.bic hu'J hXJ hu'X ((inter_subset_left).trans hAJ)
    (fun h => hu'N (mem_inter.mp h).2) (fun h => hXA (mem_inter.mp h).1) hYJ
    (fun h => hYf (mem_inter.mp h).1) hu'Y.symm hne nb one deg
  have hfilt : (A ∩ N').filter (fun v => (J.filter (G.Adj v)).card = 3) =
      (A ∩ N').filter (· ∈ K) :=
    filter_congr fun v hv => s.three_iff (hAC (mem_inter.mp hv).1)
      (fun h => hXA (h ▸ (mem_inter.mp hv).1)) (fun h => hYf (h ▸ (mem_inter.mp hv).1))
  rw [hfilt] at h3
  exact h3

/-- The abstract small-image exclusion. Two uncounted isolates `X, Y` of the selected
component `C` cannot both be star leaves, separated from the rest by their ordinary owners
`u, u'`, when `C` holds at most four counted vertices and, if four, every heavy class of `C`
holds exactly two counted vertices and every counted vertex of `C` lies in a heavy class. -/
theorem no_small (s : Small G Hg J O K C X Y)
    (cnt4 : (C.filter (· ∈ K)).card ≤ 4)
    (cls : (C.filter (· ∈ K)).card = 4 →
      ∀ v ∈ C, v ∈ O → ((cluster Hg J v).filter (· ∈ K)).card = 2)
    (cover : (C.filter (· ∈ K)).card = 4 →
      ∀ t ∈ C, t ∈ K → ∃ v ∈ C, v ∈ O ∧ t ∈ cluster Hg J v)
    {u u' : V} (hu : u ∈ C) (huO : u ∈ O) (sepX : ¬connectedOn G ((J.erase u).erase X))
    (hu' : u' ∈ C) (hu'O : u' ∈ O) (sepY : ¬connectedOn G ((J.erase u').erase Y)) : False := by
  obtain ⟨f,e,hfe,hf,he,hYf,-,hef,-,hAC,hA2,hAX,⟨t₁,h₁,h₁K,h₁Q⟩,⟨t₀,h₀,h₀K,h₀C,h₀Q⟩⟩ :=
    s.side hu huO sepX
  obtain ⟨f',e',hfe',hf',he',hXf',-,hef',-,hBC,hB2,hBY,-,-⟩ := s.swap.side hu' hu'O sepY
  by_cases huB : u ∈ cluster G ((J.erase u').erase Y) f'
  swap
  · exact s.case_out cnt4 cls cover hu huO sepX hf' hXf' hBC hB2 hBY huB
  by_cases hu'A : u' ∈ cluster G ((J.erase u).erase X) f
  swap
  · exact s.swap.case_out cnt4 cls cover hu' hu'O sepY hf hYf hAC hA2 hAX hu'A
  have hP := s.cross_count huO hu'O (s.sub hu') hYf hAC hfe' he' hef' huB hu'A
  have hP' := s.swap.cross_count hu'O huO (s.sub hu) hXf' hBC hfe he hef hu'A huB
  set L := (J.erase u).erase X with hL
  set L' := (J.erase u').erase Y with hL'
  set P := cluster G L f ∩ cluster G L' e' with hPdef
  set P' := cluster G L' f' ∩ cluster G L e with hP'def
  have dis : ∀ z, z ∈ cluster G L f → z ∈ cluster G L e → False := fun z h1 h2 =>
    hef (mem_cluster.mpr ⟨he,(mem_cluster.mp h1).2.trans (mem_cluster.mp h2).2.symm⟩)
  have hdisj : Disjoint (P.filter (· ∈ K)) (P'.filter (· ∈ K)) :=
    disjoint_left.mpr fun z h1 h2 =>
      dis z (mem_inter.mp (mem_filter.mp h1).1).1 (mem_inter.mp (mem_filter.mp h2).1).2
  have hsub : P.filter (· ∈ K) ∪ P'.filter (· ∈ K) ⊆ C.filter (· ∈ K) := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact mem_filter.mpr ⟨hAC (mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    · exact mem_filter.mpr ⟨hBC (mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hcard
  have h4 : (C.filter (· ∈ K)).card = 4 := by omega
  have heq : P.filter (· ∈ K) ∪ P'.filter (· ∈ K) = C.filter (· ∈ K) :=
    eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj]; omega)
  have cP : (P.filter (· ∈ K)).card = 2 := by omega
  have cP' : (P'.filter (· ∈ K)).card = 2 := by omega
  have h₁P : t₁ ∈ P.filter (· ∈ K) := by
    have : t₁ ∈ C.filter (· ∈ K) := mem_filter.mpr ⟨hAC h₁,h₁K⟩
    rw [← heq] at this
    rcases mem_union.mp this with h|h
    · exact h
    · exact absurd (mem_inter.mp (mem_filter.mp h).1).2 (fun h' => dis t₁ h₁ h')
  have h₀P' : t₀ ∈ P'.filter (· ∈ K) := by
    have : t₀ ∈ C.filter (· ∈ K) := mem_filter.mpr ⟨h₀C,h₀K⟩
    rw [← heq] at this
    rcases mem_union.mp this with h|h
    · exact absurd (mem_inter.mp (mem_filter.mp h).1).1 (fun h' => dis t₀ h' h₀)
    · exact h
  obtain ⟨p,hpP,hpt⟩ := exists_mem_ne (show 1 < (P.filter (· ∈ K)).card by omega) t₁
  obtain ⟨q,hqP,hqt⟩ := exists_mem_ne (show 1 < (P'.filter (· ∈ K)).card by omega) t₀
  have hPe : P.filter (· ∈ K) = {t₁,p} := by
    refine (eq_of_subset_of_card_le (insert_subset h₁P (singleton_subset_iff.mpr hpP)) ?_).symm
    rw [card_pair hpt.symm]
    exact cP.le
  have hP'e : P'.filter (· ∈ K) = {t₀,q} := by
    refine (eq_of_subset_of_card_le (insert_subset h₀P' (singleton_subset_iff.mpr hqP)) ?_).symm
    rw [card_pair hqt.symm]
    exact cP'.le
  have hpA := (mem_inter.mp (mem_filter.mp hpP).1).1
  refine s.four_split (cls h4) (cover h4) hu huO he hef h₁ h₁Q h₁K h₀ h₀Q h₀K hpA (hAC hpA)
    (mem_filter.mp hpP).2 hpt (mem_inter.mp (mem_filter.mp hqP).1).2 ?_
  intro z hzC hzK
  have : z ∈ C.filter (· ∈ K) := mem_filter.mpr ⟨hzC,hzK⟩
  rw [← heq,hPe,hP'e] at this
  simp only [mem_union,mem_insert,mem_singleton] at this
  tauto

end Small

end Reservations.Bands.Residual

namespace Reservations.Bands.Region.Schedule.Assignments
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic
set_option maxHeartbeats 1600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {S : Labels q.final.card} {J : Finset (Piece n)}
  (a : q.Assignments J S) {X V : Piece n}

/-- The chord property at a star leaf: the leaf and its ordinary owner separate the block in
`F_J`, since otherwise the chord would be an edge of `F_J` and the leaf no isolate. -/
theorem leaf_separates (he : (q.indexed S).Adj X V) (hX : X ∈ a.leaves) :
    a.owner X = V ∧ V ∈ q.ordinary ∧ X ∈ J ∧ V ∈ J ∧
      ¬ connectedOn (core R.graph J) ((J.erase V).erase X) := by
  have hown : a.owner X = V := by
    rcases a.only X V he with ⟨_,h⟩|⟨hV,h⟩
    · exact h
    · exact absurd (h ▸ a.host V hV) (a.not_ordinary hX)
  obtain ⟨i,j,hi,hj,hij⟩ := he
  obtain ⟨hs,-⟩ := edgeGraph_adj.mp hij
  obtain ⟨hF,hin⟩ := mem_filter.mp (a.sub hs)
  have hXJ : X ∈ J := hi ▸ hin i (Sym2.mem_mk_left i j)
  have hVJ : V ∈ J := hj ▸ hin j (Sym2.mem_mk_right i j)
  have hR : R.graph.Adj X V := hi ▸ hj ▸ q.mem_F.mp hF
  have hVo : V ∈ q.ordinary := hown ▸ a.host X hX
  refine ⟨hown,hVo,hXJ,hVJ,fun hc => ?_⟩
  have hc' : connectedOn R.graph ((J.erase V).erase X) := connected_mono core_le hc
  have hu : X ∈ usable R.graph J V := mem_usable.mpr ⟨hXJ,hR.symm,hc'⟩
  exact disjoint_left.mp (a.isolated X hX) (usable_symm hVJ hu) hVo

end Reservations.Bands.Region.Schedule.Assignments

namespace Reservations.Bands.Region.Schedule.Orientation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Graphic
set_option maxHeartbeats 1600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H : Labels q.final.card} {J : Finset (Piece n)}
  (o : q.Orientation H J)

/-- The abstract configuration `Small` at a selected component `C` of the direct-edge graph
whose two uncounted vertices `X, Y` are isolates. -/
theorem small_of_layer (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ)
    {C : Finset (Piece n)} {X Y : Piece n}
    (hC : C ∈ clusters (q.indexed (H ∪ o.edges t)) J)
    (hCU : C ∩ q.uncounted J t = {X,Y}) (hXY : X ≠ Y)
    (isoX : q.isolate J X) (isoY : q.isolate J Y) :
    Small (core R.graph J) (heavyGraph (core R.graph J) J q.ordinary) J q.ordinary
      (q.counted J t) C X Y := by
  have hXC : X ∈ C ∩ q.uncounted J t := by rw [hCU]; exact mem_insert_self _ _
  have hYC : Y ∈ C ∩ q.uncounted J t := by
    rw [hCU]; exact mem_insert_of_mem (mem_singleton_self _)
  have hXU := (mem_inter.mp hXC).2
  have hYU := (mem_inter.mp hYC).2
  have hCJ : C ⊆ J := component_sub hC
  have inU : ∀ v ∈ C, v ∈ q.uncounted J t → v = X ∨ v = Y := by
    intro v hv hvU
    have : v ∈ C ∩ q.uncounted J t := mem_inter.mpr ⟨hv,hvU⟩
    rw [hCU] at this
    rcases mem_insert.mp this with h|h
    · exact .inl h
    · exact .inr (mem_singleton.mp h)
  have iso : ∀ {w}, q.isolate J w → ∀ z ∈ J, (core R.graph J).Adj w z → z ∉ q.ordinary :=
    fun {w} hw z hz he ho => disjoint_left.mp hw (mem_usable.mpr ⟨hz,he.1,he.2⟩) ho
  exact {
    bic := (mem_filter.mp hj).2.core_biconnected
    sub := hCJ
    memX := (mem_inter.mp hXC).1
    memY := (mem_inter.mp hYC).1
    ne := hXY
    types := by
      intro v hv
      by_cases ho : v ∈ q.ordinary
      · exact .inl ho
      by_cases hk : v ∈ q.counted J t
      · exact .inr (.inl hk)
      have hvU : v ∈ q.uncounted J t := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hCJ hv,ho⟩,hk⟩
      exact .inr (.inr (inU v hv hvU))
    XO := (mem_sdiff.mp (mem_sdiff.mp hXU).1).2
    YO := (mem_sdiff.mp (mem_sdiff.mp hYU).1).2
    XK := (mem_sdiff.mp hXU).2
    YK := (mem_sdiff.mp hYU).2
    OK := fun v ho hk => (mem_sdiff.mp (q.counted_sub J t hk)).2 ho
    deg2 := fun v hv ho => by
      rw [core_neighbors]; exact q.ordinary_degree (mem_filter.mp hj).1 hv ho
    deg3 := fun v _ hk => by
      rw [core_neighbors]
      exact (mem_filter.mp (mem_filter.mp hk).1).2.2.2.1
    closed := by
      intro v hv hX hY z hz he
      have hvU : v ∉ q.uncounted J t := fun h => (inU v hv h).elim hX hY
      exact no_exit (o.retained hh hj t) hC hv hvU hz he
    isoX := iso isoX
    isoY := iso isoY
    hle := fun _ _ h => h
    hge := fun v hv ho z hz he => ⟨he,hv,hz,.inl ho⟩ }

/-- Heavy classes: the components of the heavy graph in `J` are those of the heavy forest. -/
theorem heavy_cluster_eq (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {v : Piece n} :
    cluster (heavyGraph (core R.graph J) J q.ordinary) J v = cluster (q.indexed H) J v := by
  have kept := q.ordinary_kept hj hh
  ext z
  simp only [mem_cluster]
  refine and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · refine propagate_reachable h (fun z => (Exposure.remaining (q.indexed H) J).Reachable v z)
      (SimpleGraph.Reachable.refl _) ?_
    rintro a b ha ⟨⟨he,haJ,hbJ,ho⟩,-,-⟩
    rcases ho with ho|ho
    · exact ha.trans (kept a haJ (fun h => (mem_sdiff.mp h).2 ho) b hbJ he)
    · exact ha.trans (kept b hbJ (fun h => (mem_sdiff.mp h).2 ho) a haJ he.symm).symm
  · refine propagate_reachable h
      (fun z => (Exposure.remaining (heavyGraph (core R.graph J) J q.ordinary) J).Reachable v z)
      (SimpleGraph.Reachable.refl _) ?_
    rintro a b ha ⟨he,haJ,hbJ⟩
    have hu := q.basis_core hj hh he
    exact ha.trans (show (Exposure.remaining (heavyGraph (core R.graph J) J q.ordinary) J).Adj a b from
      ⟨⟨⟨(mem_usable.mp hu).2.1,(mem_usable.mp hu).2.2⟩,haJ,hbJ,q.basis_touches hh he⟩,
        haJ,hbJ⟩).reachable

/-- The geometric small-image exclusion of draft lines 2651–2683: `ImageOK` holds for every
star assignment and height, so `Orientation.R1` needs no further hypothesis. -/
theorem imageOK (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) {S : Labels q.final.card}
    (a : q.Assignments J S) (t : ℝ) : o.ImageOK S t := by
  dsimp only [ImageOK]
  intro K hK hsm
  obtain ⟨hsurv,C,hC,hCU⟩ := hsm
  have g := a.layer hj hh o t
  set U := q.uncounted J t with hU
  set Tm := q.terminals J with hTm
  have hUT : U ⊆ Tm := sdiff_subset
  have hKcl : K ∈ clusters (q.indexed (H ∪ S ∪ o.edges t)) J := (mem_selected.mp hK).1
  have hKU : ¬ K ⊆ U := by
    intro h
    obtain ⟨z,hz⟩ := (mem_selected.mp hK).2
    exact (mem_sdiff.mp hz).2 (h (mem_sdiff.mp hz).1)
  have hCmem : C ∈ inside (q.indexed (H ∪ o.edges t)) J U K := by
    rw [hC]; exact mem_singleton_self C
  obtain ⟨hCsel,hCK⟩ := mem_filter.mp hCmem
  have hCcl := (mem_selected.mp hCsel).1
  have hKJ : K ⊆ J := component_sub hKcl
  have hCJ : C ⊆ J := component_sub hCcl
  obtain ⟨X,Y,hXY,hXYC⟩ := card_eq_two.mp hCU
  have inC : ∀ v ∈ K, v ∉ U → v ∈ C := by
    intro v hv hvU
    have hvJ := hKJ hv
    have hcl : cluster (q.indexed (H ∪ o.edges t)) J v ∈
        clusters (q.indexed (H ∪ o.edges t)) J := mem_image_of_mem _ hvJ
    have hin : cluster (q.indexed (H ∪ o.edges t)) J v ∈
        inside (q.indexed (H ∪ o.edges t)) J U K :=
      mem_filter.mpr ⟨mem_selected.mpr ⟨hcl,⟨v,mem_sdiff.mpr ⟨cluster_self _ hvJ,hvU⟩⟩⟩,
        contains_component g.direct hcl (cluster_self _ hvJ) hKcl hv⟩
    rw [hC] at hin
    exact (mem_singleton.mp hin) ▸ cluster_self _ hvJ
  have hXCU : X ∈ C ∩ U := by rw [hXYC]; exact mem_insert_self _ _
  have hYCU : Y ∈ C ∩ U := by rw [hXYC]; exact mem_insert_of_mem (mem_singleton_self _)
  have inU : ∀ v ∈ C, v ∈ U → v = X ∨ v = Y := by
    intro v hv hvU
    have : v ∈ C ∩ U := mem_inter.mpr ⟨hv,hvU⟩
    rw [hXYC] at this
    rcases mem_insert.mp this with h|h
    · exact .inl h
    · exact .inr (mem_singleton.mp h)
  have hXC := (mem_inter.mp hXCU).1
  have hYC := (mem_inter.mp hYCU).1
  have hXU := (mem_inter.mp hXCU).2
  have hYU := (mem_inter.mp hYCU).2
  have hXO : X ∉ q.ordinary := (mem_sdiff.mp (hUT hXU)).2
  have hYO : Y ∉ q.ordinary := (mem_sdiff.mp (hUT hYU)).2
  -- star leaves
  have leaf : ∀ w ∈ K, w ∈ U → q.isolate J w → a.owner w ∈ C ∧ a.owner w ∈ q.ordinary ∧
      ¬ connectedOn (core R.graph J) ((J.erase (a.owner w)).erase w) := by
    intro w hwK hwU hiso
    have hwJ := hKJ hwK
    have hwO : w ∉ q.ordinary := (mem_sdiff.mp (hUT hwU)).2
    have hns : w ∉ unabsorbed (q.indexed (H ∪ S)) J U := by
      intro h
      have hsv : w ∈ surviving (q.indexed (H ∪ S)) (q.indexed (H ∪ S ∪ o.edges t)) J U := by
        refine mem_sdiff.mpr ⟨h,fun h' => hKU ?_⟩
        have := (mem_filter.mp h').2
        rwa [← component_eq hKcl hwK] at this
      have : w ∈ K ∩ surviving (q.indexed (H ∪ S)) (q.indexed (H ∪ S ∪ o.edges t)) J U :=
        mem_inter.mpr ⟨hwK,hsv⟩
      rw [card_eq_zero.mp hsurv] at this
      exact absurd this (notMem_empty _)
    obtain ⟨b,hbJ',hwb⟩ : ∃ b ∈ J, (q.indexed (H ∪ S)).Adj w b := by
      by_contra hno
      push Not at hno
      apply hns
      refine mem_filter.mpr ⟨hwU,fun z hz => ?_⟩
      have hzw : z = w := propagate_reachable (mem_cluster.mp hz).2 (fun z => z = w) rfl
        (fun x y hx hxy => (hno y hxy.2.2 (by rw [← hx]; exact hxy.1)).elim)
      exact hzw ▸ hwU
    rcases q.indexed_union hwb with hHb|hSb
    · exfalso
      have hbu := q.basis_core hj hh hHb
      rcases q.basis_touches hh hHb with ho|ho
      · exact hwO ho
      · exact disjoint_left.mp hiso hbu ho
    · have hlf : w ∈ a.leaves := by
        rcases a.only w b hSb with ⟨h,_⟩|⟨hb',hown⟩
        · exact h
        · exact absurd (hown ▸ a.host b hb') hwO
      obtain ⟨hown,hbO,-,hbJ,hsep⟩ := a.leaf_separates hSb hlf
      have hbK : b ∈ K := by
        rw [component_eq hKcl hwK]
        exact mem_cluster.mpr ⟨hbJ,(show (Exposure.remaining (q.indexed (H ∪ S ∪ o.edges t))
          J).Adj w b from ⟨g.star hwb,hwJ,hbJ⟩).reachable⟩
      have hbU : b ∉ U := fun h => (mem_sdiff.mp (hUT h)).2 hbO
      rw [hown]
      exact ⟨inC b hbK hbU,hbO,hsep⟩
  -- counting
  have hXT := hUT hXU
  have hYT := hUT hYU
  have ht2 : 2 ≤ Tm.card := by
    have := card_le_card (insert_subset hXT (singleton_subset_iff.mpr hYT))
    rwa [card_pair hXY] at this
  have haK : 0 ≤ q.extraAt H J K := q.extraAt_nn hj hh ht2 K
  have hterm2 : ∀ Q ∈ inside (q.indexed H) J Tm K, 2 ≤ (Q ∩ Tm).card := by
    intro Q hQ
    obtain ⟨hs,_⟩ := mem_filter.mp hQ
    exact selected_exits (mem_filter.mp hj).2.core_biconnected (q.ordinary_kept hj hh)
      (mem_selected.mp hs).1 (q.terminal_sub J) ht2 (mem_selected.mp hs).2
  have hsplit := inside_terms (Hi := q.indexed H) (J := J) (K := K) hUT (q.terminals_simple hh)
  have habs := absorbed_card (Hi := q.indexed H) (W := Tm) (U := U) (g.base.trans g.direct)
    hKcl hCK
  have hkey : (((C ∩ Tm).filter fun c => ¬ cluster (q.indexed H) J c ⊆ U).card : ℤ) ≤
      q.extraAt H J K + (inside (q.indexed H) J U K).card +
        (inside (q.indexed H) J Tm K).card := by
    have := (Nat.cast_le (α := ℤ)).mpr habs
    push_cast at this
    unfold extraAt
    linarith [hsplit]
  have hQsub : inside (q.indexed H) J Tm K ⊆ inside (q.indexed H) J U K := by
    intro Q hQ
    obtain ⟨hs,hk⟩ := mem_filter.mp hQ
    obtain ⟨hc,hn⟩ := mem_selected.mp hs
    exact mem_filter.mpr ⟨mem_selected.mpr ⟨hc,hn.mono (sdiff_subset_sdiff Subset.rfl hUT)⟩,hk⟩
  have hQn := card_le_card hQsub
  have absorb : ∀ w ∈ J, ¬ q.isolate J w → ¬ cluster (q.indexed H) J w ⊆ U := by
    intro w hw hni hsub
    obtain ⟨b,hbu,hbO⟩ := not_disjoint_iff.mp hni
    have hbJ := (mem_usable.mp hbu).1
    have hwb : w ∈ usable R.graph J b := usable_symm hw hbu
    have hr := q.ordinary_kept hj hh b hbJ (fun h => (mem_sdiff.mp h).2 hbO) w hw
      ⟨(mem_usable.mp hwb).2.1,(mem_usable.mp hwb).2.2⟩
    exact (mem_sdiff.mp (hUT (hsub (mem_cluster.mpr ⟨hbJ,hr.symm⟩)))).2 hbO
  have selIn : ∀ w ∈ K, ¬ cluster (q.indexed H) J w ⊆ U →
      cluster (q.indexed H) J w ∈ inside (q.indexed H) J U K := by
    intro w hwK hw
    have hwJ := hKJ hwK
    obtain ⟨z,hz,hzU⟩ := not_subset.mp hw
    exact mem_filter.mpr ⟨mem_selected.mpr ⟨mem_image_of_mem _ hwJ,⟨z,mem_sdiff.mpr ⟨hz,hzU⟩⟩⟩,
      contains_component (g.base.trans g.direct) (mem_image_of_mem _ hwJ)
        (cluster_self _ hwJ) hKcl hwK⟩
  have takenIn : ∀ w ∈ K, w ∈ U → ¬ cluster (q.indexed H) J w ⊆ U →
      w ∈ K ∩ taken (q.indexed H) J U := fun w hwK hwU hw =>
    mem_inter.mpr ⟨hwK,mem_sdiff.mpr ⟨hwU,fun h => hw (mem_filter.mp h).2⟩⟩
  have countedIn : C.filter (· ∈ q.counted J t) ⊆
      (C ∩ Tm).filter fun c => ¬ cluster (q.indexed H) J c ⊆ U := by
    intro c hc
    obtain ⟨hcC,hck⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨hcC,q.counted_sub J t hck⟩,fun h => ?_⟩
    exact (mem_sdiff.mp (h (cluster_self _ (hCJ hcC)))).2 hck
  have hcW := card_le_card countedIn
  have hQcl : ∀ v ∈ C, cluster (q.indexed H) J v ⊆ C := fun v hv =>
    contains_component g.base (mem_image_of_mem _ (hCJ hv)) (cluster_self _ (hCJ hv)) hCcl hv
  have notIso : ∀ w ∈ J, q.isolate J w → w ∉ q.ordinary → ∀ z, ¬ (q.indexed H).Adj w z := by
    intro w _ hiso hwO z hz
    have hbu := q.basis_core hj hh hz
    rcases q.basis_touches hh hz with ho|ho
    · exact hwO ho
    · exact disjoint_left.mp hiso hbu ho
  by_contra hlt
  push Not at hlt
  -- an isolate and an absorbed vertex
  have mixed : ∀ P P', P ∈ C → P' ∈ C → P ∈ U → P' ∈ U → P ≠ P' → q.isolate J P →
      ¬ q.isolate J P' → (∀ v ∈ C, v ∈ U → v = P ∨ v = P') → False := by
    intro P P' hPC hP'C hPU hP'U hPP' iP niP' inPP'
    have hP'abs := absorb P' (hCJ hP'C) niP'
    have hj1 : 1 ≤ (K ∩ taken (q.indexed H) J U).card :=
      card_pos.mpr ⟨P',takenIn P' (hCK hP'C) hP'U hP'abs⟩
    have hn1 : 1 ≤ (inside (q.indexed H) J U K).card :=
      card_pos.mpr ⟨_,selIn P' (hCK hP'C) hP'abs⟩
    have hP'W : P' ∈ (C ∩ Tm).filter fun c => ¬ cluster (q.indexed H) J c ⊆ U :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨hP'C,hUT hP'U⟩,hP'abs⟩
    have hP'n : P' ∉ C.filter (· ∈ q.counted J t) := fun h => (mem_sdiff.mp hP'U).2 (mem_filter.mp h).2
    have hins := card_le_card (insert_subset hP'W countedIn)
    rw [card_insert_of_notMem hP'n] at hins
    obtain ⟨huC,huO,hsep⟩ := leaf P (hCK hPC) hPU iP
    have h2 := far_count (mem_filter.mp hj).2.core_biconnected hCJ hPC hP'C hPP'
      (O := q.ordinary) (K := q.counted J t)
      (fun v hv => by
        by_cases ho : v ∈ q.ordinary
        · exact .inl ho
        by_cases hk : v ∈ q.counted J t
        · exact .inr (.inl hk)
        exact .inr (.inr (inPP' v hv (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hCJ hv,ho⟩,hk⟩))))
      (fun v hv ho => by rw [core_neighbors]; exact q.ordinary_degree (mem_filter.mp hj).1 hv ho)
      (fun v _ hk => by rw [core_neighbors]; exact (mem_filter.mp (mem_filter.mp hk).1).2.2.2.1)
      (fun v hv h1 h2 z hz he => no_exit (o.retained hh hj t) hCcl hv
        (fun h => (inPP' v hv h).elim h1 h2) hz he)
      (fun z hz he ho => disjoint_left.mp iP (mem_usable.mpr ⟨hz,he.1,he.2⟩) ho)
      (mem_sdiff.mp (hUT hPU)).2 (mem_sdiff.mp (hUT hP'U)).2 huC huO hsep
    omega
  by_cases iX : q.isolate J X
  · by_cases iY : q.isolate J Y
    · -- both are isolates: the abstract exclusion
      have sm := small_of_layer o hj hh t hCcl hXYC hXY iX iY
      obtain ⟨huC,huO,hsepX⟩ := leaf X (hCK hXC) hXU iX
      obtain ⟨hu'C,hu'O,hsepY⟩ := leaf Y (hCK hYC) hYU iY
      have hX4 : (C.filter (· ∈ q.counted J t)).card ≤ 4 := by omega
      have tight : (C.filter (· ∈ q.counted J t)).card = 4 →
          q.extraAt H J K = 0 ∧ (inside (q.indexed H) J Tm K).card = 2 ∧
            (inside (q.indexed H) J U K).card = 2 := by
        intro h4
        refine ⟨by omega,by omega,by omega⟩
      refine sm.no_small hX4 ?_ ?_ huC huO hsepX hu'C hu'O hsepY
      · intro h4 v hvC hvO
        obtain ⟨ha0,-,-⟩ := tight h4
        rw [heavy_cluster_eq hj hh]
        have hvJ := hCJ hvC
        have hvT : v ∉ Tm := fun h => (mem_sdiff.mp h).2 hvO
        have hQ : cluster (q.indexed H) J v ∈ inside (q.indexed H) J Tm K :=
          mem_filter.mpr ⟨mem_selected.mpr ⟨mem_image_of_mem _ hvJ,
            ⟨v,mem_sdiff.mpr ⟨cluster_self _ hvJ,hvT⟩⟩⟩,(hQcl v hvC).trans hCK⟩
        have hzero := (sum_eq_zero_iff_of_nonneg (fun Q hQ' => by
          have := hterm2 Q hQ'
          rw [hTm] at this
          omega)).mp ha0 _ hQ
        have hTm2 : (cluster (q.indexed H) J v ∩ Tm).card = 2 := by
          rw [hTm]
          omega
        rw [← hTm2]
        congr 1
        ext z
        simp only [mem_filter,mem_inter]
        constructor
        · rintro ⟨hz,hzk⟩
          exact ⟨hz,q.counted_sub J t hzk⟩
        · rintro ⟨hz,hzT⟩
          refine ⟨hz,?_⟩
          by_contra hzk
          have hzU : z ∈ U := mem_sdiff.mpr ⟨hzT,hzk⟩
          rcases inU z (hQcl v hvC hz) hzU with h|h
          · rw [h] at hz
            exact not_mem_cluster_of_isolated (notIso X (hCJ hXC) iX hXO)
              (fun h' => hXO (h' ▸ hvO)) hz
          · rw [h] at hz
            exact not_mem_cluster_of_isolated (notIso Y (hCJ hYC) iY hYO)
              (fun h' => hYO (h' ▸ hvO)) hz
      · intro h4 c hcC hck
        obtain ⟨-,hq2,hn2⟩ := tight h4
        have hcJ := hCJ hcC
        have hcU : c ∉ U := fun h => (mem_sdiff.mp h).2 hck
        have hsel := selIn c (hCK hcC) (fun h => hcU (h (cluster_self _ hcJ)))
        have heq : inside (q.indexed H) J Tm K = inside (q.indexed H) J U K :=
          eq_of_subset_of_card_le hQsub (by omega)
        rw [← heq] at hsel
        obtain ⟨v,hv⟩ := (mem_selected.mp (mem_filter.mp hsel).1).2
        obtain ⟨hvQ,hvT⟩ := mem_sdiff.mp hv
        have hvJ : v ∈ J := (mem_cluster.mp hvQ).1
        have hvO : v ∈ q.ordinary := by
          by_contra h
          exact hvT (mem_sdiff.mpr ⟨hvJ,h⟩)
        refine ⟨v,hQcl c hcC hvQ,hvO,?_⟩
        rw [heavy_cluster_eq hj hh]
        exact mem_cluster.mpr ⟨hcJ,(mem_cluster.mp hvQ).2.symm⟩
    · exact mixed X Y hXC hYC hXU hYU hXY iX iY inU
  · by_cases iY : q.isolate J Y
    · exact mixed Y X hYC hXC hYU hXU hXY.symm iY iX (fun v hv h => (inU v hv h).symm)
    · -- both are absorbed
      have hXa := absorb X (hCJ hXC) iX
      have hYa := absorb Y (hCJ hYC) iY
      have hj2 : 2 ≤ (K ∩ taken (q.indexed H) J U).card := by
        have := card_le_card (insert_subset (takenIn X (hCK hXC) hXU hXa)
          (singleton_subset_iff.mpr (takenIn Y (hCK hYC) hYU hYa)))
        rwa [card_pair hXY] at this
      have hn1 : 1 ≤ (inside (q.indexed H) J U K).card :=
        card_pos.mpr ⟨_,selIn X (hCK hXC) hXa⟩
      omega

/-- The second rank inequality (R1) of the draft, now without the geometric hypothesis. -/
theorem R1_unconditional (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    {S : Labels q.final.card} (a : q.Assignments J S) {t : ℝ}
    (hu : 2 ≤ (q.uncounted J t).card) :
    let N := ((q.countedIsolates J t).card:ℤ)+(q.heavyClasses H J).card
    let j := ((q.uncountedHeavy J t).card:ℤ)
    let a' := q.spare H J
    0 ≤ o.surplus S t ∧ 2*N-a'-j ≤ 3*o.rS S t+2*o.surplus S t :=
  o.R1 a hj hh hu (o.imageOK hj hh a t)

end Reservations.Bands.Region.Schedule.Orientation
