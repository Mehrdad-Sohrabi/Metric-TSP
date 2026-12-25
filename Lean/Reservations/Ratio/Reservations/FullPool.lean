import Reservations.FullCommon

/-!
# The surviving pools of the full threshold diagram

For each direction `(i,b)` the pool carries the common portion of every allowed label
`s(u,v)` of link `i` with `u` in the designated head of side `b` and `v` in the opposite
side, provided neither end is the root. This is the pool of `cov:common`, restricted to the
designated heads and cleared at the root. It satisfies the conditions of `PrimaryFlow`:
- each label is used in at most one orientation of a direction, so the volume is at most the
  portion total `m_i ≤ 1`;
- at an ordered pair the portions of all links together use at most the LP mass, and only one
  direction of a link can use it;
- every label in a pool is offered as a primary of its direction.

The completion label of each direction is the cheapest label of its link, oriented from the
designated head, and costs at most `μ s_i`, so `p` times it is at most `J s_i`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

section Generic
variable {n : ℕ} {L : Family n} {count : ℕ} (root : Fin n) (heads : Fin count → Heads L)

/-- A label can carry the pool of direction `d`: head end in the designated head, tail end in
the opposite side, and neither end the root. -/
def PoolPair (d : Dir (Fin count)) (u v : Fin n) : Prop :=
  u ∈ ((heads d.1).head d.2).val ∧ v ∈ (heads d.1).side (!d.2) ∧ u ≠ root ∧ v ≠ root

/-- The pool of direction `d` built from portions `por`. -/
def poolFlow (por : Fin count → Label n → ℝ) (d : Dir (Fin count)) : Flow n :=
  fun h t => Fin.lastCases (motive := fun _ => ℝ) 0 (fun u => Fin.lastCases (motive := fun _ => ℝ) 0
    (fun v => if PoolPair root heads d u v then por d.1 s(u,v) else 0) t) h

variable {root heads}

theorem pool_cs (por : Fin count → Label n → ℝ) (d : Dir (Fin count)) (u v : Fin n) :
    poolFlow root heads por d u.castSucc v.castSucc =
      if PoolPair root heads d u v then por d.1 s(u,v) else 0 := by
  simp only [poolFlow,Fin.lastCases_castSucc]

theorem pool_last_left (por : Fin count → Label n → ℝ) (d : Dir (Fin count)) (t : Fin (n+1)) :
    poolFlow root heads por d (Fin.last n) t = 0 := by
  simp only [poolFlow,Fin.lastCases_last]

theorem pool_last_right (por : Fin count → Label n → ℝ) (d : Dir (Fin count)) (u : Fin n) :
    poolFlow root heads por d u.castSucc (Fin.last n) = 0 := by
  simp only [poolFlow,Fin.lastCases_castSucc,Fin.lastCases_last]

theorem PoolPair.sides {d : Dir (Fin count)} {u v : Fin n} (h : PoolPair root heads d u v) :
    u ∈ (heads d.1).side d.2 ∧ v ∈ (heads d.1).side (!d.2) :=
  ⟨(heads d.1).inside d.2 h.1,h.2.1⟩

theorem side_apart (i : Fin count) (b : Bool) : Disjoint ((heads i).side b) ((heads i).side (!b)) := by
  cases b
  · exact (heads i).apart
  · exact (heads i).apart.symm

theorem PoolPair.ne {d : Dir (Fin count)} {u v : Fin n} (h : PoolPair root heads d u v) : u ≠ v := by
  intro e
  subst e
  exact disjoint_left.mp (side_apart d.1 d.2) h.sides.1 h.sides.2

/-- Pairs from one set to a disjoint set carry each label at most once. -/
theorem sum_pairs_le {A B : Finset (Fin n)} (hAB : Disjoint A B) (f : Label n → ℝ)
    (hf : ∀ e, 0 ≤ f e) (Q : Fin n → Fin n → Prop) (hQ : ∀ u v, Q u v → u ∈ A ∧ v ∈ B) :
    (∑ u, ∑ v, if Q u v then f s(u,v) else 0) ≤ ∑ e, f e := by
  rw [← Finset.sum_product' (f := fun u v => if Q u v then f s(u,v) else 0),
    Finset.univ_product_univ]
  rw [← Finset.sum_filter (p := fun q : Fin n × Fin n => Q q.1 q.2)
    (f := fun q : Fin n × Fin n => f s(q.1,q.2))]
  have inj : ∀ q ∈ univ.filter (fun q : Fin n × Fin n => Q q.1 q.2),
      ∀ q' ∈ univ.filter (fun q : Fin n × Fin n => Q q.1 q.2),
      (fun q : Fin n × Fin n => s(q.1,q.2)) q = (fun q : Fin n × Fin n => s(q.1,q.2)) q' →
        q = q' := by
    intro q hq q' hq' e
    have h1 := hQ _ _ (mem_filter.mp hq).2
    have h2 := hQ _ _ (mem_filter.mp hq').2
    rcases Sym2.eq_iff.mp e with ⟨e1,e2⟩|⟨e1,_⟩
    · exact Prod.ext e1 e2
    · exfalso
      rw [e1] at h1
      exact disjoint_left.mp hAB h1.1 h2.2
  rw [← Finset.sum_image (f := f) inj]
  exact sum_le_univ_sum_of_nonneg hf

/-- The volume of a pool is at most the total portion of its link. -/
theorem pool_volume (por : Fin count → Label n → ℝ) (pnn : ∀ i e, 0 ≤ por i e)
    (d : Dir (Fin count)) : volume (poolFlow root heads por d) ≤ ∑ e, por d.1 e := by
  unfold volume
  rw [Fin.sum_univ_castSucc]
  simp only [pool_last_left,sum_const_zero,add_zero]
  have inner : ∀ u : Fin n, (∑ t, poolFlow root heads por d u.castSucc t) =
      ∑ v, if PoolPair root heads d u v then por d.1 s(u,v) else 0 := by
    intro u
    rw [Fin.sum_univ_castSucc]
    simp only [pool_last_right,add_zero,pool_cs]
  simp only [inner]
  exact sum_pairs_le (side_apart d.1 d.2) (por d.1) (pnn d.1) _ fun u v h => h.sides

/-- At most one direction of a link carries a given ordered pair. -/
theorem pool_link (por : Fin count → Label n → ℝ) (pnn : ∀ i e, 0 ≤ por i e) (i : Fin count)
    (u v : Fin n) :
    (∑ b : Bool, if PoolPair root heads (i,b) u v then por i s(u,v) else 0) ≤ por i s(u,v) := by
  rw [Fintype.sum_bool]
  by_cases h1 : PoolPair root heads (i,true) u v
  · have h2 : ¬PoolPair root heads (i,false) u v := fun h2 =>
      disjoint_left.mp (heads i).apart h2.sides.1 h1.sides.1
    rw [ite_eq_left h1,ite_eq_right h2,add_zero]
  · rw [ite_eq_right h1,zero_add]
    split_ifs
    · exact le_rfl
    · exact pnn i _

theorem cleared_nonneg {x : Twins.Labels n} (hx0 : ∀ e, 0 ≤ x e) (h t : Fin (n+1)) :
    0 ≤ cleared x root h t := by
  unfold cleared
  split
  · exact le_rfl
  · exact hx0 _

/-- All pools together use at most the cleared mass at each ordered pair. -/
theorem pool_split {x : Twins.Labels n} (hx0 : ∀ e, 0 ≤ x e) (por : Fin count → Label n → ℝ)
    (pnn : ∀ i e, 0 ≤ por i e) (pused : ∀ e, ∑ i, por i e ≤ x e) (h t : Fin (n+1)) :
    ∑ d, poolFlow root heads por d h t ≤ cleared x root h t := by
  rcases Fin.eq_castSucc_or_eq_last h with ⟨u,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨v,rfl⟩|rfl
    · simp only [pool_cs]
      by_cases hc : u ≠ root ∧ v ≠ root ∧ u ≠ v
      · have eq : cleared x root u.castSucc v.castSucc = x s(u,v) := by
          unfold cleared
          rw [mergeMap_castSucc,mergeMap_castSucc]
          refine ite_eq_right ?_
          rintro (h|h|h)
          · exact hc.1 h
          · exact hc.2.1 h
          · exact hc.2.2 (Fin.castSucc_inj.mp h)
        rw [eq,Fintype.sum_prod_type]
        exact (sum_le_sum fun i _ => pool_link por pnn i u v).trans (pused _)
      · refine (sum_eq_zero fun d _ => ?_).trans_le (cleared_nonneg hx0 _ _)
        refine ite_eq_right fun hp => ?_
        exact hc ⟨hp.2.2.1,hp.2.2.2,hp.ne⟩
    · simp only [pool_last_right,sum_const_zero]
      exact cleared_nonneg hx0 _ _
  · simp only [pool_last_left,sum_const_zero]
    exact cleared_nonneg hx0 _ _

variable (labels : Fin count → Finset (Label n))

/-- Every label of a pool is offered as a primary of its direction. -/
theorem pool_prim (por : Fin count → Label n → ℝ) (pnn : ∀ i e, 0 ≤ por i e)
    (plab : ∀ i e, 0 < por i e → e ∈ labels i) (d : Dir (Fin count)) :
    (offer root heads labels).accepts (.primary d) (poolFlow root heads por d) := by
  intro h t ne
  rcases Fin.eq_castSucc_or_eq_last h with ⟨u,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨v,rfl⟩|rfl
    · rw [pool_cs] at ne
      by_cases hp : PoolPair root heads d u v
      · rw [ite_eq_left hp] at ne
        have hl := plab _ _ (lt_of_le_of_ne (pnn _ _) (Ne.symm ne))
        obtain ⟨j,e,hb,he⟩ := offer_supply root heads labels hl hp.1 hp.2.1
        refine ⟨j,?_,he⟩
        simp only [Offer.scope,hb]
      · rw [ite_eq_right hp] at ne
        exact absurd rfl ne
    · exact absurd (pool_last_right por d u) ne
  · exact absurd (pool_last_left por d t) ne

variable {c : Twins.Labels n} {x : Twins.Labels n} {s : Fin count → ℝ}

/-- The pools as a `PrimaryFlow` of the threshold offer, given portions and a completion label
for every direction. -/
def poolOf (por : Fin count → Label n → ℝ) (pnn : ∀ i e, 0 ≤ por i e)
    (pone : ∀ i, ∑ e, por i e ≤ 1) (pused : ∀ e, ∑ i, por i e ≤ x e)
    (plab : ∀ i e, 0 < por i e → e ∈ labels i) (hx0 : ∀ e, 0 ≤ x e)
    (pk : ∀ d : Dir (Fin count), ∃ uv : Fin n × Fin n, s(uv.1,uv.2) ∈ labels d.1 ∧
      uv.1 ∈ ((heads d.1).head d.2).val ∧ uv.2 ∈ (heads d.1).side (!d.2) ∧
      Cover.p * twinCost c root s(uv.1.castSucc,uv.2.castSucc) ≤ (Column.J:ℝ) * s d.1) :
    PrimaryFlow (offer root heads labels) x c s where
  a := poolFlow root heads por
  u d := (pk d).choose.1.castSucc
  v d := (pk d).choose.2.castSucc
  nn d h t := by
    rcases Fin.eq_castSucc_or_eq_last h with ⟨u,rfl⟩|rfl
    · rcases Fin.eq_castSucc_or_eq_last t with ⟨v,rfl⟩|rfl
      · rw [pool_cs]
        split_ifs
        · exact pnn _ _
        · exact le_rfl
      · rw [pool_last_right]
    · rw [pool_last_left]
  vol d := (pool_volume por pnn d).trans (pone d.1)
  split := pool_split hx0 por pnn pused
  prim := pool_prim labels por pnn plab
  pick d := by
    obtain ⟨hl,hh,ht,_⟩ := (pk d).choose_spec
    obtain ⟨j,e,hb,he⟩ := offer_supply root heads labels hl hh ht
    refine ⟨j,?_,he⟩
    simp only [Offer.scope,hb]
  price d := (pk d).choose_spec.2.2.2
  extras h t _ _ := by
    obtain ⟨j,e,hb,he⟩ := offer_extras root heads labels h t
    refine ⟨j,?_,he⟩
    simp only [Offer.scope,hb]

theorem poolOf_a (por : Fin count → Label n → ℝ) (pnn pone pused plab hx0 pk) :
    (poolOf (root := root) (heads := heads) (c := c) (x := x) (s := s) labels por pnn pone pused
      plab hx0 pk).a = poolFlow root heads por := rfl

end Generic

/-- The cost of an old label in the split metric. -/
theorem twinCost_castSucc {n : ℕ} (c : Twins.Labels n) (r : Fin n) {u v : Fin n} (h : u ≠ v) :
    twinCost c r s(u.castSucc,v.castSucc) = c s(u,v) := by
  unfold twinCost splitCost
  rw [Sym2.map_mk,mergeMap_castSucc,mergeMap_castSucc]
  exact normalized_off c (fun hd => h (Sym2.mk_isDiag_iff.mp hd))

theorem J_eq : (Column.J:ℝ) = Cover.p * (Column.mu:ℝ) := by
  norm_num [Column.J,Column.p,Column.mu,Column.rho,Cover.p]

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The price of a paid link of the full prescription. -/
theorem full_s_paid (j : Fin (Fintype.card C.Edge)) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd (zeroEdges c T).card j) =
      (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2).parent.price := by
  have h : ∀ j' : Fin C.prescription.count,
      ((C.fullPrescription T).links L hc hK).s (Fin.castAdd (zeroEdges c T).card j') =
        (C.prescription.link j').price := by
    intro j'
    change ((C.fullPrescription T).link (Fin.castAdd (zeroEdges c T).card j')).price = _
    unfold ChildTrees.fullPrescription Prescription.withFree
    dsimp only
    rw [Fin.addCases_left]
  exact h j

/-- A free link of the full prescription has price zero. -/
theorem full_s_free (k : Fin (zeroEdges c T).card) :
    ((C.fullPrescription T).links L hc hK).s (Fin.natAdd (Fintype.card C.Edge) k) = 0 := by
  have h : ∀ k' : Fin (zeroEdges c T).card,
      ((C.fullPrescription T).links L hc hK).s (Fin.natAdd C.prescription.count k') = 0 := by
    intro k'
    change ((C.fullPrescription T).link (Fin.natAdd C.prescription.count k')).price = _
    unfold ChildTrees.fullPrescription Prescription.withFree
    dsimp only
    rw [Fin.addCases_right]
    rfl
  exact h k

set_option maxHeartbeats 1000000 in
/-- The bundle of each link of the full prescription lies in its allowed labels. -/
theorem full_bundle (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) :
    ((C.fullPrescription T).links L hc hK).bundle i ⊆ fullLabels d C (T := T) i := by
  induction i using Fin.addCases with
  | left j =>
    have h : ∀ j' : Fin C.prescription.count, ∀ e,
        e ∈ ((C.fullPrescription T).links L hc hK).bundle (Fin.castAdd (zeroEdges c T).card j') →
          e ∈ (C.adj ((Fintype.equivFin C.Edge).symm j').1
            ((Fintype.equivFin C.Edge).symm j').2).bundle L := by
      intro j' e he
      change e ∈ ((C.fullPrescription T).link (Fin.castAdd (zeroEdges c T).card j')).bundle L at he
      unfold ChildTrees.fullPrescription Prescription.withFree at he
      dsimp only at he
      rw [Fin.addCases_left] at he
      exact he
    unfold fullLabels
    rw [Fin.addCases_left]
    intro e he
    exact (Adjacency.selected L _ (h j e he)).2
  | right k =>
    have h : ∀ k' : Fin (zeroEdges c T).card, ∀ e,
        e ∉ ((C.fullPrescription T).links L hc hK).bundle (Fin.natAdd C.prescription.count k') := by
      intro k' e he
      change e ∈ ((C.fullPrescription T).link (Fin.natAdd C.prescription.count k')).bundle L at he
      unfold ChildTrees.fullPrescription Prescription.withFree at he
      dsimp only at he
      rw [Fin.addCases_right] at he
      exact Finset.notMem_empty e he
    intro e he
    exact absurd he (h k e)

set_option maxHeartbeats 1000000 in
/-- A completion label for every direction of the full threshold offer: the cheapest label of
its link, from its designated head, costing at most `μ s_i`. -/
theorem full_pick (hT : IsKruskal (-c) T) (root : Fin n)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
    ∃ uv : Fin n × Fin n, s(uv.1,uv.2) ∈ fullLabels d C (T := T) dd.1 ∧
      uv.1 ∈ ((fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
        dd.1).head dd.2).val ∧
      uv.2 ∈ (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT dd.1).side
        (!dd.2) ∧
      Cover.p * twinCost c root s(uv.1.castSucc,uv.2.castSucc) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s dd.1 := by
  obtain ⟨i,b⟩ := dd
  induction i using Fin.addCases with
  | left j =>
    have hs := full_s_paid C L hc hK (T := T) j
    have eqH : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
        (Fin.castAdd _ j) = paidHeads d hn (C.adj ((Fintype.equivFin C.Edge).symm j).1
          ((Fintype.equivFin C.Edge).symm j).2) := by
      unfold fullHeads
      rw [Fin.addCases_left]
    have eqL : fullLabels d C (T := T) (Fin.castAdd _ j) = (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2).labels := by
      unfold fullLabels
      rw [Fin.addCases_left]
    simp only
    rw [eqH,eqL]
    generalize C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 = A
      at hs ⊢
    have spec := (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) A
      (least_ends d A).choose_spec.1 (least_ends d A).choose_spec.2.1).choose_spec
    have hu0 := (least_ends d A).choose_spec.1
    have hv0 := (least_ends d A).choose_spec.2.1
    have hl : A.least = s((least_ends d A).choose.1,(least_ends d A).choose.2) :=
      (least_ends d A).choose_spec.2.2
    have hne : (least_ends d A).choose.1 ≠ (least_ends d A).choose.2 := fun e =>
      disjoint_left.mp A.sep hu0 (e ▸ hv0)
    have cost : Cover.p * c A.least ≤ (Column.J:ℝ) * A.parent.price := by
      rw [J_eq,mul_assoc]
      exact mul_le_mul_of_nonneg_left A.range.2.le (by norm_num [Cover.p])
    have cost' := cost.trans (le_of_eq (congrArg (fun t => (Column.J:ℝ) * t) hs.symm))
    cases b
    · refine ⟨((least_ends d A).choose.1,(least_ends d A).choose.2),?_,spec.2.2.1,
        (paidHeads d hn A).inside true spec.2.2.2.1,?_⟩
      · rw [← hl]
        exact A.cheapest.1
      · rw [twinCost_castSucc c root hne,← hl]
        exact cost'
    · refine ⟨((least_ends d A).choose.2,(least_ends d A).choose.1),?_,spec.2.2.2.1,
        (paidHeads d hn A).inside false spec.2.2.1,?_⟩
      · rw [Sym2.eq_swap,← hl]
        exact A.cheapest.1
      · rw [twinCost_castSucc c root (Ne.symm hne),Sym2.eq_swap,← hl]
        exact cost'
  | right k =>
    have hs := full_s_free C L hc hK (T := T) k
    have eqH : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
        (Fin.natAdd _ k) = freeHeads d hn hT k := by
      unfold fullHeads
      rw [Fin.addCases_right]
    have eqL : fullLabels d C (T := T) (Fin.natAdd _ k) =
        {((zeroEdges c T).equivFin.symm k).val} := by
      unfold fullLabels
      rw [Fin.addCases_right]
    obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    obtain ⟨hne,hz⟩ := zero_edge hT k
    have out : s(((zeroEdges c T).equivFin.symm k).val.out.1,
        ((zeroEdges c T).equivFin.symm k).val.out.2) = ((zeroEdges c T).equivFin.symm k).val :=
      Quot.out_eq _
    have inHead : ∀ bb : Bool, ∀ w, (freeHeads d hn (keep := keep) (htop := htop)
        (hsingle := hsingle) hT k).side bb = {w} →
        w ∈ ((freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).head bb).val := by
      intro bb w hw
      obtain ⟨y,hy⟩ := (Ret d hn keep htop hsingle).ne _
        ((freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).head bb).2
      have := (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).inside bb hy
      rw [hw,mem_singleton] at this
      rw [this] at hy
      exact hy
    have cost0 : twinCost c root s((((zeroEdges c T).equivFin.symm k).val.out.1).castSucc,
        (((zeroEdges c T).equivFin.symm k).val.out.2).castSucc) = 0 := by
      rw [twinCost_castSucc c root hne]
      exact hz
    simp only
    rw [eqH,eqL]
    have zero : (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s
        (Fin.natAdd (Fintype.card C.Edge) k) = 0 := by
      rw [hs,mul_zero]
    cases b
    · refine ⟨(((zeroEdges c T).equivFin.symm k).val.out.1,
        ((zeroEdges c T).equivFin.symm k).val.out.2),?_,inHead false _ s0,?_,?_⟩
      · rw [out]
        exact mem_singleton_self _
      · simp only [Bool.not_false]
        rw [s1]
        exact mem_singleton_self _
      · rw [cost0,mul_zero]
        exact zero.symm.le
    · refine ⟨(((zeroEdges c T).equivFin.symm k).val.out.2,
        ((zeroEdges c T).equivFin.symm k).val.out.1),?_,inHead true _ s1,?_,?_⟩
      · rw [Sym2.eq_swap,out]
        exact mem_singleton_self _
      · simp only [Bool.not_true]
        rw [s0]
        exact mem_singleton_self _
      · rw [Sym2.eq_swap,twinCost_castSucc c root hne,hz,mul_zero]
        exact zero.symm.le

theorem mass_le_self (hx : x ∈ subtourLP n) (e : Label n) : Grid.mass x e ≤ x e := by
  unfold Grid.mass
  split
  · exact le_rfl
  · exact hx.1 e

/-- The surviving pools of the full threshold diagram, from the common portions of the full
prescription. -/
def fullPool (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))) x c ((C.fullPrescription T).links L hc hK).s :=
  poolOf (fullLabels d C (T := T)) ((C.fullPrescription T).links L hc hK).portion
    (fun i e => ((C.fullPrescription T).links L hc hK).nn i e)
    (fun i => (((C.fullPrescription T).links L hc hK).total i).trans_le (min_le_left _ _))
    (fun e => (((C.fullPrescription T).links L hc hK).used e).trans (mass_le_self hx e))
    (fun i _ h => full_bundle C L hc hK i (((C.fullPrescription T).links L hc hK).supported i h))
    hx.1 (full_pick hn C L hc hK hT root)

theorem fullPool_a (hT : IsKruskal (-c) T) (root : Fin n) :
    (fullPool hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle) hT root).a =
      poolFlow root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
        ((C.fullPrescription T).links L hc hK).portion := rfl

end Reservations.Laminar
