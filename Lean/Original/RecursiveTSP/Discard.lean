import RecursiveTSP.CandidateCharges

/-!
# Discarding candidate pairs

We test each candidate against the two endpoint bounds and the union
bound. Lost assigned edges are grouped by their owner, so even when
both edges are lost at a degree-two owner, the missing incidence is
charged only once. The root exclusion is applied last.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid.Region.Schedule.Candidates
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  {q : Schedule R R.children} {Y : Finset (Shore n)} (a : Candidates q Y)
  {T : Finset (Shore n × Shore n)} {V : Shore n} {p : Shore n × Shore n}

def dropped := a.pairs.filter fun p => Lost (cutSum x p.1 - 2) (cutSum x p.2 - 2) (mass x p)

theorem assigned_endpoint (h : p ∈ a.assigned) :
    endpoint x p = alpha (cutSum x p.1 - 2) + alpha (cutSum x p.2 - 2) :=
  ite_eq_left (a.ordinary _ h).2.2.1

theorem assigned_once (hx : x ∈ subtourLP n) (hp : p ∈ a.dropped ∩ a.assigned) :
    1 ≤ endpoint x p + 404.8 * q.loss p.1 := by
  obtain ⟨h,h'⟩ := mem_inter.mp hp
  obtain ⟨h₁,h₂⟩ := a.excess_nn hx (a.sub h')
  rw [a.assigned_endpoint h']
  exact discard_edge h₁ h₂ (q.loss_nn hx (a.live _ (a.sub h')).1)
    (a.ordinary _ h').2.2.2 (mem_filter.mp h).2

theorem assigned_twice (hx : x ∈ subtourLP n) {U V W : Shore n}
    (hp : (U,V) ∈ a.dropped ∩ a.assigned) (ht : (U,W) ∈ a.dropped ∩ a.assigned)
    (hne : V ≠ W) :
    2 ≤ endpoint x (U,V) + endpoint x (U,W) + 404.8 * q.loss U := by
  obtain ⟨hp,hp'⟩ := mem_inter.mp hp
  obtain ⟨ht,ht'⟩ := mem_inter.mp ht
  have hs := a.double U V W hp' ht' hne
  have hdeg : pairSum x U V + pairSum x U W + q.loss U = 2 + (cutSum x U - 2) := by
    change _ + (cutSum x U - ∑ X ∈ q.neighbors U, pairSum x U X) = _
    rw [hs,sum_pair hne]; ring
  obtain ⟨h₁,h₂⟩ := a.excess_nn hx (a.sub hp')
  have hh := discard_both h₁ h₂ (a.excess_nn hx (a.sub ht')).2
    (q.loss_nn hx (a.live _ (a.sub hp')).1) hdeg (a.ordinary _ hp').2.2.2
    (a.ordinary _ ht').2.2.2 (mem_filter.mp hp).2 (mem_filter.mp ht).2
  rw [a.assigned_endpoint hp',a.assigned_endpoint ht']
  dsimp only at hh ⊢
  linarith only [hh]

theorem owner (hx : x ∈ subtourLP n) (hs : T ⊆ a.dropped ∩ a.assigned)
    (hu : V ∈ q.survive) (hf : ∀ p ∈ T, p.1 = V) :
    (∑ _ ∈ T, (1 : ℝ)) ≤ (∑ p ∈ T, endpoint x p) + 404.8 * q.loss V := by
  rcases T.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,sum_empty,sum_empty,zero_add]
    exact mul_nonneg (by norm_num) (q.loss_nn hx hu)
  by_cases hk : T.card ≤ 1
  · have he : T = {p} := by
      exact Subset.antisymm (fun t ht => mem_singleton.mpr (card_le_one.mp hk _ ht _ hp))
        (singleton_subset_iff.mpr hp)
    rw [he,sum_singleton,sum_singleton,← hf p hp]
    exact a.assigned_once hx (hs hp)
  obtain ⟨⟨U,B⟩,hb,⟨W,C⟩,hc,hn⟩ := one_lt_card.mp (not_le.mp hk)
  have h₁ : U = V := hf _ hb
  have h₂ : W = V := hf _ hc
  subst U W
  have hne : B ≠ C := fun h => hn (by rw [h])
  have hdeg := a.double V B C (mem_inter.mp (hs hb)).2 (mem_inter.mp (hs hc)).2 hne
  have he : T = {(V,B),(V,C)} := by
    refine Subset.antisymm ?_ (insert_subset hb (singleton_subset_iff.mpr hc))
    rintro ⟨A,D⟩ hd
    have h : A = V := hf _ hd
    subst A
    obtain ⟨_,hl,ha⟩ := a.live _ (a.sub (mem_inter.mp (hs hd)).2)
    have hm : D ∈ q.neighbors V := mem_filter.mpr ⟨hl,ha⟩
    rw [hdeg,mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp
  rw [he,sum_pair hn,sum_pair hn,one_add_one_eq_two]
  exact a.assigned_twice hx (hs hb) (hs hc) hne

theorem assigned_total (hx : x ∈ subtourLP n) (safe : ∀ V ∈ Y, q.Safe V) :
    (∑ _ ∈ a.dropped ∩ a.assigned, (1 : ℝ)) ≤
      (∑ p ∈ a.dropped ∩ a.assigned, endpoint x p) + 404.8 * q.QO Y := by
  let S := Y.filter fun V => q.loss V ≤ 0.013
  have hmap (p) (hp : p ∈ a.dropped ∩ a.assigned) : p.1 ∈ S :=
    mem_filter.mpr ⟨(a.ordinary p (mem_inter.mp hp).2).1,
      (a.ordinary p (mem_inter.mp hp).2).2.1⟩
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hmap,
    ← sum_fiberwise_of_maps_to (g := Prod.fst) hmap (endpoint x),
    QO,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun V hv => ?_
  rw [min_eq_left (mem_filter.mp hv).2]
  exact a.owner hx (filter_subset _ _) (safe _ (mem_filter.mp hv).1).1
    (fun _ h => (mem_filter.mp h).2)

theorem unassigned_total (hx : x ∈ subtourLP n) :
    (∑ _ ∈ a.dropped \ a.assigned, (1 : ℝ)) ≤
      (∑ p ∈ a.dropped \ a.assigned, endpoint x p) + (2000/17) * q.bridge := by
  have hs : a.dropped \ a.assigned ⊆ a.pairs \ a.assigned :=
    sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left (a.bridge_total hs)
    (by norm_num : (0:ℝ) ≤ 2000/17)) _)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h,hL⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have he : 0 ≤ cutSum x p.1 - 2 ∧ 0 ≤ cutSum x p.2 - 2 := by
    exact a.excess_nn hx h
  have hh := discard_bridge he.1 he.2 hL
  unfold endpoint
  linarith only [hh]

theorem drop_bound (hx : x ∈ subtourLP n) (safe : ∀ V ∈ Y, q.Safe V) :
    (a.dropped.card : ℝ) ≤ (2000/17)*q.bridge + (2000/3)*q.E₀ + 14*q.E₁ + 404.8*q.QO Y := by
  have h := a.assigned_total hx safe
  have ht := a.unassigned_total hx
  have he := a.endpoint_total hx (show a.dropped ⊆ a.pairs from filter_subset _ _)
  have hp := sum_inter_add_sum_sdiff a.dropped a.assigned (endpoint x)
  have hu := sum_inter_add_sum_sdiff a.dropped a.assigned (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hu h ht
  linarith only [h,ht,he,hp,hu]

def certified := a.pairs \ a.dropped

def rooted (r : Fin n) := a.certified.filter (fun p => r ∈ p.1 ∨ r ∈ p.2)

def keep (r : Fin n) :=
  (a.certified \ a.rooted r).image (fun p => betweenEdges p.1 p.2)

theorem passes (hp : p ∈ a.certified) :
    cutSum x p.1 ≤ 2.003 ∧ cutSum x p.2 ≤ 2.003 ∧ cutSum x (p.1 ∪ p.2) ≤ 2.017 := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hp
  have h : ¬Lost (cutSum x p.1 - 2) (cutSum x p.2 - 2) (mass x p) :=
    fun h => hn (mem_filter.mpr ⟨ha,h⟩)
  unfold Lost mass at h
  push Not at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  exact ⟨by linarith only [h₁],by linarith only [h₂],
    by linarith only [h₃,cutSum_add_cutSum_of_disjoint x (a.sep ha)]⟩

theorem certified_heavy (hx : x ∈ subtourLP n) (hp : p ∈ a.certified) : 0.8 ≤ mass x p := by
  obtain ⟨h₁,h₂⟩ := a.excess_nn hx (mem_sdiff.mp hp).1
  unfold mass
  linarith only [h₁,h₂,(a.passes hp).2.2,cutSum_add_cutSum_of_disjoint x (a.sep (mem_sdiff.mp hp).1)]

theorem chosen (r : Fin n) : ∀ h ∈ a.keep r, ∃ U V, U ∈ R.children ∧ V ∈ R.children ∧
    Geometry.Marked x r U V ∧ h = betweenEdges U V := by
  intro h hh
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
  have ha := (mem_sdiff.mp h₁).1
  have hu := q.survive_sub (a.live _ ha).1
  have hv := q.survive_sub (a.live _ ha).2.1
  obtain ⟨hU,hV,hUV⟩ := a.passes h₁
  refine ⟨p.1,p.2,hu,hv,⟨(R.mem_children.mp hu).1.nonempty,
    (R.mem_children.mp hv).1.nonempty,a.sep ha,?_,?_,hU,hV,hUV⟩,rfl⟩
  · exact fun h => h₂ (mem_filter.mpr ⟨h₁,.inl h⟩)
  · exact fun h => h₂ (mem_filter.mpr ⟨h₁,.inr h⟩)

theorem label_unique {t : Shore n × Shore n} (hp : p ∈ a.pairs) (ht : t ∈ a.pairs)
    (he : betweenEdges p.1 p.2 = betweenEdges t.1 t.2) : p = t := by
  obtain ⟨hu,hv,_⟩ := a.live _ hp
  obtain ⟨hw,hz,_⟩ := a.live _ ht
  obtain ⟨u,hu'⟩ := (R.mem_children.mp (q.survive_sub hu)).1.nonempty
  obtain ⟨v,hv'⟩ := (R.mem_children.mp (q.survive_sub hv)).1.nonempty
  have h : s(u,v) ∈ betweenEdges t.1 t.2 := by
    rw [← he]
    exact mem_betweenEdges_pair.mpr (.inl ⟨hu',hv'⟩)
  have same {A B : Shore n} {w : Fin n} (hA : A ∈ q.survive) (hB : B ∈ q.survive)
      (ha : w ∈ A) (hb : w ∈ B) : A = B :=
    by_contra fun hn => disjoint_left.mp (R.children_disjoint
      (q.survive_sub hA) (q.survive_sub hB) hn) ha hb
  apply a.unique hp ht
  rcases mem_betweenEdges_pair.mp h with h | h
  · exact Sym2.eq_iff.mpr (.inl ⟨same hu hw hu' h.1,same hv hz hv' h.2⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨same hu hz hu' h.2,same hv hw hv' h.1⟩)

theorem keep_card (r : Fin n) :
    (a.keep r).card + (a.rooted r).card + a.dropped.card = a.pairs.card := by
  have hinj : Set.InjOn (fun p : Shore n × Shore n => betweenEdges p.1 p.2)
      (a.certified \ a.rooted r : Finset _) :=
    fun _ hp _ ht => a.label_unique (mem_sdiff.mp (mem_sdiff.mp hp).1).1
      (mem_sdiff.mp (mem_sdiff.mp ht).1).1
  rw [keep,card_image_of_injOn hinj,card_sdiff_add_card_eq_card (show a.rooted r ⊆ a.certified from
    filter_subset _ _),certified,card_sdiff_add_card_eq_card
      (show a.dropped ⊆ a.pairs from filter_subset _ _)]

theorem root_bound (hx : x ∈ subtourLP n) (r : Fin n) :
    ((a.rooted r).card : ℝ) ≤ 2 * R.rootFlag r := by
  rcases (a.rooted r).eq_empty_or_nonempty with he | ⟨p,hp⟩
  · unfold rootFlag
    rw [he,card_empty,Nat.cast_zero]
    split <;> norm_num
  have hroot {t} (ht : t ∈ a.rooted r) :
      ∃ U ∈ q.survive, r ∈ U ∧ (U = t.1 ∨ U = t.2) ∧ cutSum x U - 2 ≤ 0.2 := by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    obtain ⟨hu,hv,_⟩ := a.live _ (mem_sdiff.mp h).1
    obtain ⟨h₁,h₂,_⟩ := a.passes h
    rcases h' with h' | h'
    · exact ⟨_,hu,h',.inl rfl,by linarith only [h₁]⟩
    · exact ⟨_,hv,h',.inr rfl,by linarith only [h₂]⟩
  obtain ⟨U,hu,hr,_,he⟩ := hroot hp
  have hsub : a.rooted r ⊆ incident a.certified U := by
    intro t ht
    obtain ⟨V,hv,hr',hV,_⟩ := hroot ht
    have hh : U = V := by_contra fun hn => disjoint_left.mp
      (R.children_disjoint (q.survive_sub hu) (q.survive_sub hv) hn) hr hr'
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,hh.symm ▸ hV⟩
  have hdeg := heavy_degree (a.inc_bound hx (show a.certified ⊆ a.pairs from sdiff_subset)
    (fun _ h => a.certified_heavy hx h) hu) he
  rw [rootFlag,ite_eq_left ((R.mem_children.mp (q.survive_sub hu)).2 hr),mul_one]
  exact_mod_cast (card_le_card hsub).trans hdeg

theorem rank_count (hx : x ∈ subtourLP n) (r : Fin n) (safe : ∀ V ∈ Y, q.Safe V)
    {tr : ℕ} {h : ℝ} (hcount : (q.survive.card : ℝ) - q.pieces.card ≤ a.pairs.card + 2*tr + h) :
    ((R.children.card - 1 : ℕ) : ℝ) - (a.keep r).card ≤ q.removed + 2*R.rootFlag r +
      2*tr + h + max ((q.pieces.card : ℝ) - 1) 0 + (2000/17)*q.bridge +
      (2000/3)*q.E₀ + 14*q.E₁ + 404.8*q.QO Y := by
  have hk : ((a.keep r).card : ℝ) + (a.rooted r).card + a.dropped.card = a.pairs.card :=
    by exact_mod_cast a.keep_card r
  have hre := q.deleted_bound hx
  rw [card_sdiff_of_subset q.survive_sub,Nat.cast_sub (card_le_card q.survive_sub)] at hre
  rw [Nat.cast_sub (show 1 ≤ R.children.card from le_trans (by decide : 1 ≤ 2) R.two_children),
    Nat.cast_one]
  linarith only [hk,hre,hcount,a.root_bound hx r,a.drop_bound hx safe,
    le_max_left ((q.pieces.card : ℝ) - 1) 0]

end RecursiveTSP.Price.Grid.Region.Schedule.Candidates
