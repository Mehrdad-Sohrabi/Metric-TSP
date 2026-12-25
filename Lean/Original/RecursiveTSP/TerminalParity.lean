import RecursiveTSP.Link
import RecursiveTSP.Charges
import RecursiveTSP.Clean
import TSPGap.CountEstimates

/-!
# Parity inside an accepted extremal shore

The interior count has a Bernoulli rank law. Acceptance chooses exactly
one label on each side of the exterior cut. Hence any test confined to
one side adds just one independent Bernoulli to the interior count.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Exterior

private theorem rank_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : Finset ι → ℝ} {F : Finset ι} {m : ℕ} {q : Fin m → ℝ}
    (hlaw : ∀ k, weightMass w (fun S => (S ∩ F).card = k) = Bernoulli.probCount q k) :
    ∑ T, w T * (-1 : ℝ) ^ (T ∩ F).card = ∏ i, (1 - 2 * q i) := by
  classical
  let M := max F.card m + 1
  have hsum (k : ℕ) (hk : k < M) :
      ∑ j ∈ range M, (if k = j then (-1:ℝ)^j else 0) = (-1:ℝ)^k := by
    simp [hk]
  have h₁ : ∑ T, w T * (-1:ℝ) ^ (T ∩ F).card =
      ∑ k ∈ range M, (-1:ℝ)^k * weightMass w (fun S => (S ∩ F).card = k) := by
    simp only [weightMass,mul_sum]
    rw [sum_comm (s := range M)]
    refine sum_congr rfl fun T _ => ?_
    have ht : (T ∩ F).card < M := Nat.lt_succ_of_le
      ((card_le_card inter_subset_right).trans (le_max_left _ _))
    rw [← hsum _ ht,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases he : (T ∩ F).card = k <;> simp [he,mul_comm]
  rw [h₁, ← Bernoulli.sum_signed_atomProb]
  have h₂ (k : ℕ) :
      Bernoulli.probCount q k = ∑ T ∈ univ.powerset,
        if T.card = k then Bernoulli.atomProb q T else 0 := by
    rw [← sum_filter,Bernoulli.probCount_def]
    congr 1
    ext t
    simp
  simp_rw [hlaw,h₂,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have ht : T.card < M := Nat.lt_succ_of_le
    ((card_le_univ T).trans (by rw [Fintype.card_fin]; exact le_max_right _ _))
  rw [← hsum _ ht,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  by_cases he : T.card = k <;> simp [he]

namespace Exterior.BoundaryLaw

variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {r : Fin n} {W : Shore n} {L R D A B F : Labels n}
  {h : Geometry.ExteriorData x r W L R D} (K : BoundaryLaw μ h)

include K in
theorem inside_mean (hx : x ∈ subtourLP n) (ha : A ⊆ internalEdges W) :
    (∑ e ∈ A, x e) ≤ expCard (connLaw μ W) A ∧
      expCard (connLaw μ W) A ≤ (∑ e ∈ A, x e) + 0.01 := by
  have hsup : ∀ T, μ.prob T ≠ 0 → (T ∩ internalEdges W).card ≤ W.card-1 := by
    intro T hT
    rw [inter_comm]
    have := card_internal_inter_add_one_le (μ.support_spanningTree T hT) h.nonempty
    omega
  have hw : expCard μ.prob A = ∑ e ∈ A, x e := by
    rw [expCard_prob_eq_sum μ (ha.trans (internalEdges_subset_edgeFinset W))]
    exact sum_congr rfl fun e he => K.inside e (ha he)
  have hr : FixedRankWeight (n-1) μ.prob := fun T hT => (μ.support_spanningTree T hT).2.1
  have hu := expCard_face_inside_upper K.entropy.treeRealStable hr
    μ.prob_nonneg μ.total hsup ha
  have hl := expCard_face_inside_lower K.entropy.treeRealStable hr
    μ.prob_nonneg μ.total hsup ha
  rw [← hw,connLaw,expCard_faceDist]
  have hp := K.toMatched.positive hx
  refine ⟨(le_div_iff₀ hp).mpr hl, (div_le_iff₀ hp).mpr (hu.trans ?_)⟩
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [K.toMatched.deficit hx]
  linarith only [h.cut]

def hitMean (hx : x ∈ subtourLP n) (F : Labels n) :=
  μ.expect (fun T => ((T ∩ F).card : ℝ) * (K.plan hx).chance hx T) / 0.115

private theorem hit_sum (hx : x ∈ subtourLP n) (F : Labels n) :
    K.hitMean hx F = ∑ e ∈ F,
      μ.expect (fun T => if e ∈ T then (K.plan hx).chance hx T else 0) / 0.115 := by
  unfold hitMean
  rw [← sum_div, ← Retention.avg_sum μ F
    (fun e T => if e ∈ T then (K.plan hx).chance hx T else 0)]
  congr 2
  funext T
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul]

private theorem hit_count (hx : x ∈ subtourLP n) (hf : F = L ∨ F = R) (T : Labels n)
    (hT : (K.plan hx).chance hx T ≠ 0) :
    (T ∩ F).card = 1 := by
  obtain ⟨i,j,hij⟩ := (K.plan hx).supported hx hT
  have hi : i.val ∈ L := (mem_sdiff.mp i.property).1
  have hj : j.val ∈ R := (mem_sdiff.mp j.property).1
  have hF : F ⊆ cutEdges W := by
    rw [← h.partition]
    rcases hf with rfl|rfl
    · exact subset_union_left
    · exact subset_union_right
  have he : T ∩ cutEdges W = {i.val,j.val} := hij.2
  rw [← inter_eq_right.mpr hF, ← inter_assoc,he]
  rcases hf with rfl|rfl
  · have hj' : j.val ∉ F := fun he' => disjoint_left.mp h.disjoint he' hj
    simp [insert_inter_of_mem hi, singleton_inter_of_notMem hj']
  · have hi' : i.val ∉ F := fun he' => disjoint_left.mp h.disjoint hi he'
    simp [insert_inter_of_notMem hi', singleton_inter_of_mem hj]

theorem hit_bound (hx : x ∈ subtourLP n) (hf : F = L ∨ F = R) (hb : B ⊆ F) :
    K.hitMean hx B ≤ 1.23 * (∑ e ∈ B, x e) := by
  rw [hit_sum,mul_sum]
  refine sum_le_sum fun e he => ?_
  by_cases hd : e ∈ D
  · have hz : (fun T => if e ∈ T then (K.plan hx).chance hx T else 0) = fun _ => 0 := by
      funext T
      split
      · rename_i het
        by_contra hT
        obtain ⟨i,j,hij⟩ := (K.plan hx).supported hx hT
        have he' : e ∈ T ∩ cutEdges W := mem_inter.mpr ⟨het,h.subset hd⟩
        rw [show T ∩ cutEdges W = {i.val,j.val} from hij.2] at he'
        simp only [mem_insert,mem_singleton] at he'
        rcases he' with rfl|rfl
        · exact (mem_sdiff.mp i.property).2 hd
        · exact (mem_sdiff.mp j.property).2 hd
      · rfl
    rw [hz]
    simp only [TreeDist.expect,mul_zero,sum_const_zero,zero_div]
    exact mul_nonneg (by norm_num) (hx.1 _)
  rcases hf with rfl|rfl
  · exact (K.plan hx).left_bound hx ⟨e,mem_sdiff.mpr ⟨hb he,hd⟩⟩
  · exact (K.plan hx).right_bound hx ⟨e,mem_sdiff.mpr ⟨hb he,hd⟩⟩

private theorem hit_nonneg (hx : x ∈ subtourLP n) (B : Labels n) :
    0 ≤ K.hitMean hx B := by
  refine div_nonneg (sum_nonneg fun T _ =>
    mul_nonneg (μ.prob_nonneg T) (mul_nonneg (Nat.cast_nonneg _)
      ((K.plan hx).chance_bounds hx T).1)) (by norm_num)

private theorem hit_stats (hx : x ∈ subtourLP n) (hf : F = L ∨ F = R) (hb : B ⊆ F) :
    K.hitMean hx B ∈ Set.Icc (0:ℝ) 1 ∧
    (∑ e ∈ B, x e) - 0.197 ≤ K.hitMean hx B ∧
    K.hitMean hx B ≤ (∑ e ∈ B, x e) + 0.187 := by
  have htotal : K.hitMean hx F = 1 := by
    have he : (fun T => ((T ∩ F).card : ℝ) * (K.plan hx).chance hx T) =
        (K.plan hx).chance hx := by
      funext T
      by_cases hT : (K.plan hx).chance hx T = 0
      · simp [hT]
      rw [K.hit_count hx hf T hT,Nat.cast_one,one_mul]
    rw [hitMean,he,(K.plan hx).chance_mean hx]
    norm_num
  have hc : K.hitMean hx (F \ B) = 1 - K.hitMean hx B := by
    rw [← htotal,K.hit_sum,K.hit_sum,K.hit_sum,sum_sdiff_eq_sub hb]
  have hp := K.hit_nonneg hx B
  have hp' := K.hit_nonneg hx (F \ B)
  have hu := K.hit_bound hx hf hb
  have hl := K.hit_bound hx hf (show F \ B ⊆ F from sdiff_subset)
  rw [sum_sdiff_eq_sub hb] at hl
  have hs : (∑ e ∈ F, x e) ≤ 1.01 := by
    rcases hf with rfl|rfl
    · exact h.left
    · exact h.right
  exact ⟨⟨hp, by linarith only [hc,hp']⟩,by linarith only [hc,hp,hs,hl],
    by linarith only [hc,hp',hu]⟩

def signCount (F T : Labels n) := (-1:ℝ) ^ (T ∩ F).card

private theorem exterior_sign (hx : x ∈ subtourLP n) (hf : F = L ∨ F = R) (hb : B ⊆ F) :
    μ.expect (fun T => signCount B T * (K.plan hx).chance hx T) =
      (1 - 2*K.hitMean hx B) * 0.115 := by
  have he : (fun T => signCount B T * (K.plan hx).chance hx T) =
      (fun T => (K.plan hx).chance hx T + (-2:ℝ) *
        (((T ∩ B).card : ℝ) * (K.plan hx).chance hx T)) := by
    funext T
    by_cases hz : (K.plan hx).chance hx T = 0
    · simp [hz]
    have hs := card_le_card (inter_subset_inter (Subset.rfl : T ⊆ T) hb)
    rw [K.hit_count hx hf T hz] at hs
    rcases show (T ∩ B).card = 0 ∨ (T ∩ B).card = 1 by omega with h₀|h₁
    · simp [signCount,h₀]
    · simp only [signCount,h₁,Nat.cast_one,pow_one]
      ring
  rw [he,μ.expect_add,μ.expect_mul_left,(K.plan hx).chance_mean hx,hitMean]
  ring

private theorem inside_sign (ha : A ⊆ internalEdges W) :
    InsideFunctionDetermined W (signCount A) := by
  intro T U he
  have hh (T : Labels n) : T ∩ A = insidePart W T ∩ A := by
    ext e
    rw [mem_inter,mem_inter,mem_insidePart]
    exact ⟨fun h' => ⟨⟨h'.1,(mem_internalEdges.mp (ha h'.2)).2⟩,h'.2⟩,
      fun h' => ⟨h'.1.1,h'.2⟩⟩
  rw [signCount,signCount,hh T,hh U,he]

private theorem outside_sign (hb : B ⊆ cutEdges W) :
    OutsideFunctionDetermined W (signCount B) := by
  intro T U he
  have hh (T : Labels n) : T ∩ B = outsidePart W T ∩ B := by
    ext e
    rw [mem_inter,mem_inter,mem_outsidePart]
    refine ⟨fun h' => ⟨⟨h'.1,?_⟩,h'.2⟩,fun h' => ⟨h'.1.1,h'.2⟩⟩
    obtain ⟨_,u,_,v,hv,rfl⟩ := mem_filter.mp (hb h'.2)
    exact fun hin => mem_compl.mp hv (hin v (by simp))
  rw [signCount,signCount,hh T,hh U,he]

include h in
private theorem exterior_members (hf : F = L ∨ F = R) (hb : B ⊆ F) :
    B ⊆ cutEdges W := by
  rw [← h.partition]
  rcases hf with rfl|rfl
  · exact hb.trans subset_union_left
  · exact hb.trans subset_union_right

theorem sign_independent (hx : x ∈ subtourLP n) (ha : A ⊆ internalEdges W)
    (hf : F = L ∨ F = R) (hb : B ⊆ F) :
    μ.expect (fun T => signCount (A ∪ B) T * (K.plan hx).chance hx T) =
      (∑ T, connLaw μ W T * signCount A T) * ((1 - 2*K.hitMean hx B) * 0.115) := by
  have hB := exterior_members (h := h) hf hb
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨_,u,_,v,hv,rfl⟩ := mem_filter.mp (hB he')
    exact mem_compl.mp hv ((mem_internalEdges.mp (ha he)).2 v (by simp))
  have hsign : signCount (A ∪ B) = fun T => signCount A T * signCount B T := by
    funext T
    rw [signCount,inter_union_distrib_left,card_union_of_disjoint
      (hd.mono inter_subset_right inter_subset_right),pow_add]
    rfl
  have hprob : μ.probEvent (InducesTreeOn W) = connMass μ W := by
    rw [probEvent_eq_eventMass, ← eventInt_one, PairPlan.full_face_integral μ h.nonempty]
    simp only [mul_one,connMass,totalMass]
  have he : μ.expect (fun T => (signCount A T * signCount B T) * (K.plan hx).chance hx T) *
      μ.probEvent (InducesTreeOn W) = eventInt μ.prob (InducesTreeOn W) (signCount A) *
      μ.expect (fun T => signCount B T * (K.plan hx).chance hx T) :=
    (K.plan hx).accepted_independence hx K.entropy (inside_sign ha) (outside_sign hB)
  rw [hprob,K.exterior_sign hx hf hb, PairPlan.full_face_integral μ h.nonempty] at he
  rw [hsign]
  apply mul_right_cancel₀ (K.toMatched.positive hx).ne'
  rw [he,mul_right_comm _ _ (connMass μ W)]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_right_comm,connLaw,faceDist]
  exact congrArg (· * signCount A T) (div_mul_cancel₀ _ (K.toMatched.positive hx).ne').symm

/-- Parity on a union of an interior test and a test on a single side.
The means are for independent Bernoullis, including the exterior bit. -/
theorem odd_representation (hx : x ∈ subtourLP n) (ha : A ⊆ internalEdges W)
    (hf : F = L ∨ F = R) (hb : B ⊆ F) :
    ∃ (m : ℕ) (q : Option (Fin m) → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      |(∑ i, q i) - ((∑ e ∈ A, x e) + ∑ e ∈ B, x e)| ≤ 0.197 ∧
      μ.expect (fun T => if Odd (T ∩ (A ∪ B)).card then (K.plan hx).chance hx T else 0) =
        0.115 * Charges.oddProbability univ q := by
  have hn := K.toMatched.normalized hx
  have hr : FixedRankWeight (n-1) (connLaw μ W) :=
    fun G hG => Classical.byContradiction fun he => hG (hn.supported G he)
  obtain ⟨m,p,hp,hl⟩ := exists_bernoulli_rank_law (K.toMatched.stable hx) hr hn.nonneg hn.total A
  let q : Option (Fin m) → ℝ := fun
    | none => K.hitMean hx B
    | some i => p i
  obtain ⟨hi,hi'⟩ := K.inside_mean hx ha
  obtain ⟨ho,hl',hu⟩ := K.hit_stats hx hf hb
  refine ⟨m,q,?_,?_,?_⟩
  · rintro (_|i)
    · exact ho
    · exact ⟨(hp i).1.le,(hp i).2⟩
  · rw [Fintype.sum_option]
    change |K.hitMean hx B + (∑ i, p i) - _| ≤ _
    rw [← expCard_eq_sum_of_rankLaw hl]
    exact abs_le.mpr ⟨by linarith only [hl',hi],by linarith only [hu,hi']⟩
  have hs := K.sign_independent hx ha hf hb
  have hp' := Charges.oddProbability_eq univ q
  rw [Fintype.prod_option] at hp'
  change 1 - 2 * Charges.oddProbability univ q =
    (1 - 2 * K.hitMean hx B) * ∏ i, (1 - 2 * p i) at hp'
  have hprod : (∑ T, connLaw μ W T * signCount A T) = ∏ i, (1 - 2 * p i) :=
    rank_sign hl
  have hid : (fun T => signCount (A ∪ B) T * (K.plan hx).chance hx T) =
      (fun T => (K.plan hx).chance hx T + (-2:ℝ) *
        (if Odd (T ∩ (A ∪ B)).card then (K.plan hx).chance hx T else 0)) := by
    funext T
    by_cases ht : Odd (T ∩ (A ∪ B)).card
    · rw [signCount,ht.neg_one_pow,ite_eq_left ht]
      ring
    rw [signCount,(Nat.not_odd_iff_even.mp ht).neg_one_pow,ite_eq_right ht]
    ring
  rw [hid,μ.expect_add,μ.expect_mul_left,(K.plan hx).chance_mean hx,hprod] at hs
  linarith only [hs,hp']

end Exterior.BoundaryLaw

namespace Link
variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
    {r : RootEdge n} {H : Labels n} (l : Link x r H)
    (K : BoundaryLaw μ l.data) {S : Shore n}

theorem separated (hs : S ⊆ l.U ∨ S ⊆ l.V) :
    (cutEdges S \ cutEdges (l.U ∪ l.V)) ⊆ internalEdges (l.U ∪ l.V) ∧
    (cutEdges S ∩ cutEdges (l.U ∪ l.V) ⊆ Geometry.side l.U l.V ∨
      cutEdges S ∩ cutEdges (l.U ∪ l.V) ⊆ Geometry.side l.V l.U) := by
  have hs' : S ⊆ l.U ∪ l.V :=
    hs.elim (fun h => h.trans subset_union_left) (fun h => h.trans subset_union_right)
  constructor
  · intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_filter.mp he
    refine mem_internalEdges_pair.mpr ⟨fun hc => mem_compl.mp hv (hc ▸ hu),hs' hu,?_⟩
    exact Classical.byContradiction fun hc =>
      hn (mem_cutEdges_pair.mpr (.inl ⟨hs' hu,hc⟩))
  have hside (U V : Shore n) (hu : S ⊆ U) (heq : U ∪ V = l.U ∪ l.V) :
      cutEdges S ∩ cutEdges (l.U ∪ l.V) ⊆ Geometry.side U V := by
    intro e he
    obtain ⟨he,h'⟩ := mem_inter.mp he
    obtain ⟨_,u,hu',v,_,rfl⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _,u,hu hu',v,?_,rfl⟩
    rw [heq,mem_compl]
    exact ((mem_cutEdges_pair.mp h').resolve_right (fun hh => hh.2 (hs' hu'))).2
  exact hs.imp (fun h => hside _ _ h rfl) (fun h => hside _ _ h (union_comm _ _))

/-- A terminal on one side has this representation even after removing
an arbitrary subset of its cut. This also applies to the lighter side
with a separating bundle deleted. -/
theorem odd_representation (hx : x ∈ subtourLP n)
    (hs : S ⊆ l.U ∨ S ⊆ l.V) {F : Labels n} (hf : F ⊆ cutEdges S) :
    ∃ (m : ℕ) (q : Option (Fin m) → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      |(∑ i, q i) - ∑ e ∈ F, x e| ≤ 0.197 ∧
      μ.expect (fun T => if Odd (T ∩ F).card then (K.plan hx).chance hx T else 0) =
        0.115 * Charges.oddProbability univ q := by
  let E := cutEdges (l.U ∪ l.V)
  obtain ⟨ha,hb⟩ := l.separated hs
  have ha' : F \ E ⊆ internalEdges (l.U ∪ l.V) :=
    (sdiff_subset_sdiff hf Subset.rfl).trans ha
  have hb' : F ∩ E ⊆ cutEdges S ∩ E := inter_subset_inter hf Subset.rfl
  have hh : ∃ G, (G = Geometry.side l.U l.V ∨ G = Geometry.side l.V l.U) ∧ F ∩ E ⊆ G := by
    rcases hb with hh|hh
    · exact ⟨_,.inl rfl,hb'.trans hh⟩
    · exact ⟨_,.inr rfl,hb'.trans hh⟩
  obtain ⟨G,hG,hsG⟩ := hh
  have he := K.odd_representation hx ha' hG hsG
  have hu : (∑ e ∈ F \ E, x e) + (∑ e ∈ F ∩ E, x e) = ∑ e ∈ F, x e := by
    rw [← sum_union (disjoint_left.mpr (fun e he he' =>
      (mem_sdiff.mp he).2 (mem_inter.mp he').2)),sdiff_union_inter]
  rw [sdiff_union_inter,hu] at he
  exact he

/-- Accepted odd mass for a nonexceptional terminal. -/
theorem one_side_probability (hx : x ∈ subtourLP n)
    (hn : S.Nonempty) (hs : S ⊆ l.U ∨ S ⊆ l.V) (hc : cutSum x S ≤ 2.006) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then (K.plan hx).chance hx T else 0) ≤
      0.115 * 0.63 := by
  have hs' : S ⊆ l.U ∪ l.V :=
    hs.elim (fun h => h.trans subset_union_left) (fun h => h.trans subset_union_right)
  have hl := hx.2.2 S hn (fun he => l.data.root (hs' (he.symm ▸ mem_univ _)))
  obtain ⟨m,q,hq,hmean,hodd⟩ := l.odd_representation K hx hs (Subset.rfl : cutEdges S ⊆ _)
  change |(∑ i, q i) - cutSum x S| ≤ 0.197 at hmean
  rw [hodd]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Charges.one_side_probability (fun i _ => hq i)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hmean
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Link
end RecursiveTSP
