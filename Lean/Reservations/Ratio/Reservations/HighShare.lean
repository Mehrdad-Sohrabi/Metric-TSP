import Reservations.Earned

/-!
# Large exterior shares and common parts

The common mass is defined for each actual label, by intersecting
the original LP mass with the conditional mass of samples in which
that label is the unique crossing. This section proves the lower
bound on its total and compares original and alternate premiums.
-/
noncomputable section
namespace Reservations.Exterior.Score
open Finset TSPGap Trees Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1100000

variable {n : ℕ} {x c : Vec (n+1)} {P U : Finset (Fin n)}

theorem crossing_mass (ν : TreeDist n (internal x)) (hu : U ⊆ P) :
    ∑ e ∈ inner P U, edgeMean ν e =
      2 + excess x U - pairSum x (U.image Fin.castSucc) (P.image Fin.castSucc)ᶜ := by
  have hm (e) (he : e ∈ inner P U) : edgeMean ν e = internal x e := by
    rw [edgeMean,probEvent_filter]
    exact ν.marginals e (internalEdges_subset_edgeFinset P (mem_inter.mp he).2)
  have hd : Disjoint U (P \ U) := disjoint_sdiff_self_right
  have hi : U.image Fin.castSucc ⊆ P.image Fin.castSucc := image_subset_image hu
  have he : (U.image Fin.castSucc)ᶜ =
      (P \ U).image Fin.castSucc ∪ (P.image Fin.castSucc)ᶜ := by
    rw [image_sdiff P U (Fin.castSucc_injective n)]
    ext v
    have h : v ∈ U.image Fin.castSucc → v ∈ P.image Fin.castSucc := fun hv => hi hv
    simp only [mem_compl,mem_sdiff,mem_union]
    tauto
  have hh : Disjoint ((P \ U).image Fin.castSucc) (P.image Fin.castSucc)ᶜ :=
    disjoint_left.mpr (fun _ h k => mem_compl.mp k ((image_subset_image sdiff_subset) h))
  rw [sum_congr rfl hm,inner_eq hu,sum_betweenEdges _ hd,excess,cutSum_eq_pairSum,he,
    pairSum_union_right x _ hh]
  have hp : pairSum (internal x) U (P \ U) =
      pairSum x (U.image Fin.castSucc) ((P \ U).image Fin.castSucc) := by
    simp only [pairSum,sum_image (Fin.castSucc_injective n).injOn,internal,Sym2.map_mk]
  linarith only [hp]

theorem crossing_subset (P U : Finset (Fin n)) :
    inner P U ⊆ internalEdges P \ internalEdges (P \ U) := by
  intro e he
  obtain ⟨hc,hi⟩ := mem_inter.mp he
  obtain ⟨u,hu,v,_,rfl⟩ := mem_cutEdges_iff''.mp hc
  exact mem_sdiff.mpr ⟨hi,fun h => (mem_sdiff.mp
    ((mem_internalEdges.mp h).2 u (Sym2.mem_mk_left u v))).2 hu⟩

def unique (J : Finset (Edge n)) (T : Sample n) : ℝ :=
  if times J T = 1 then 1 else 0

def selected (q : Law (Sample n)) (J : Finset (Edge n)) (e : Edge n) :=
  q.avg (fun T => unique J T * present e T)

theorem selected_nn (q : Law (Sample n)) (J : Finset (Edge n)) (e : Edge n) :
    0 ≤ selected q J e := by
  unfold selected Law.avg unique present
  apply sum_nonneg
  intro T _
  exact mul_nonneg (q.nonneg T) (mul_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl))

theorem selected_total (q : Law (Sample n)) (J : Finset (Edge n)) :
    ∑ e ∈ J, selected q J e = q.avg (unique J) := by
  unfold selected
  rw [← q.avg_sum J (fun e T => unique J T * present e T)]
  apply congrArg q.avg
  funext T
  rw [← mul_sum,← times_sum]
  by_cases h : times J T = 1 <;> simp [unique,h]

theorem selected_le (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (J : Finset (Edge n)) (e : Edge n) :
    selected (onRegion ν P hp) J e ≤ conditionalEdge ν P e := by
  rw [conditionalEdge, ← onRegion_event ν P hp (fun T => e ∈ T)]
  apply Law.avg_mono
  intro T
  by_cases h : times J T = 1 <;> by_cases he : e ∈ T.val <;> simp [unique,present,h,he]

theorem count_mean (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (J : Finset (Edge n)) :
    (onRegion ν P hp).avg (fun T => (times J T : ℝ)) = ∑ e ∈ J, conditionalEdge ν P e := by
  simp only [times_sum]
  rw [Law.avg_sum _ J present]
  exact sum_congr rfl fun e _ => onRegion_event ν P hp (fun T => e ∈ T)

theorem single_from_mean (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hu : U ⊆ P) (hU : U.Nonempty) (ho : (P \ U).Nonempty) :
    2 - ∑ e ∈ inner P U, conditionalEdge ν P e ≤
      (onRegion ν P hp).avg (unique (inner P U)) := by
  let q := onRegion ν P hp
  let J := inner P U
  have h : q.avg (fun T => 2 - (times J T:ℝ)) ≤ q.avg (unique J) := by
    apply sum_le_sum
    intro T _
    by_cases ht : InducesTreeOn P T.val
    · have h1 : 1 ≤ times J T := by
        unfold J
        rw [times,inter_comm,crossing_count ht hu hU ho]
        omega
      apply mul_le_mul_of_nonneg_left _ (q.nonneg T)
      by_cases he : times J T = 1
      · norm_num [unique,he]
      · have h2 : (2:ℝ) ≤ times J T := by exact_mod_cast (by omega : 2 ≤ times J T)
        simp only [unique,ite_eq_right he]
        linarith
    · simp [q,onRegion,ht]
  rw [q.avg_sub (fun _ => 2) (fun T => (times J T:ℝ)), q.avg_const] at h
  rw [← count_mean ν hp]
  exact h

variable (d : Candidate c x) (ν : TreeDist n (internal x))

def common (hp : 0 < ν.probEvent (InducesTreeOn d.P)) (e : Edge n) :=
  min (edgeMean ν e) (selected (onRegion ν d.P hp) (inner d.P d.U) e)

def missing (Z : Finset (Edge n)) :=
  ∑ e ∈ inner d.P d.U \ Z, edgeMean ν e

def increase := touchingGain ν d.P d.U + excess x d.U/2

theorem common_bound (hx : x ∈ subtourLP (n+1)) (hν : IsMaxEntropyLimit ν)
    (hp : 0 < ν.probEvent (InducesTreeOn d.P)) (he : excess x d.P < 2)
    (Z : Finset (Edge n)) (hz : Z ⊆ inner d.P d.U) :
    let w := 1 - d.b
    let m := repairs ν d.P d.U
    let q := onRegion ν d.P hp
    1-2*m+w ≤ q.avg (unique (inner d.P d.U)) ∧
    1-w-2*increase d ν-missing d ν Z ≤ ∑ e ∈ Z, common d ν hp e := by
  intro w m q
  let J := inner d.P d.U
  obtain ⟨hg,_,hm⟩ := repair_mean hx ν hν d.P d.U d.sub d.right he
  have hchange := (conditional_shift hx ν hν d.P (d.left.mono d.sub) hp).1
  have hinc : (∑ e ∈ J, conditionalEdge ν d.P e) - (∑ e ∈ J, edgeMean ν e) ≤
      touchingGain ν d.P d.U := by
    rw [← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg (crossing_subset d.P d.U)
      (fun e he _ => sub_nonneg.mpr (hchange e (mem_sdiff.mp he).1))
  have hsum : ∑ e ∈ J, edgeMean ν e = 1+w+excess x d.U := by
    unfold J w Candidate.b
    rw [crossing_mass ν d.sub]
    ring
  have hmean : 2 - ∑ e ∈ J, conditionalEdge ν d.P e ≤ q.avg (unique J) :=
    single_from_mean ν hp d.sub d.left d.right
  have hpoint (e) (he : e ∈ J) :
      selected q J e - (conditionalEdge ν d.P e - edgeMean ν e) ≤ common d ν hp e := by
    have h1 : selected q J e ≤ conditionalEdge ν d.P e := selected_le ν hp J e
    have h2 := hchange e (mem_inter.mp he).2
    exact le_min (by linarith only [h1]) (sub_le_self _ (sub_nonneg.mpr h2))
  have hl := sum_le_sum hpoint
  rw [sum_sub_distrib,selected_total,sum_sub_distrib] at hl
  have hr : (∑ e ∈ J, common d ν hp e) ≤ missing d ν Z + ∑ e ∈ Z, common d ν hp e := by
    rw [← sum_sdiff (f := common d ν hp) hz]
    exact add_le_add (sum_le_sum (fun _ _ => min_le_left _ _)) le_rfl
  have hx' : m = w + increase d ν := hm
  change 1-2*m+w ≤ q.avg (unique J) ∧ _
  unfold increase at *
  constructor <;> linarith only [hinc,hsum,hmean,hl,hr,hx',hg]


/-- Positive parts can only increase the symmetric double sum. -/
theorem exchange_square {E : Type} (S : Finset E) (w : ℝ) (r t : E → ℝ)
    (hr : ∀ e ∈ S, 0 ≤ r e) :
    w * (∑ e ∈ S, r e)^2 ≤
      ∑ e ∈ S, r e * ∑ f ∈ S, r f * max 0 (w + t e - t f) := by
  have h (e) : (∑ f ∈ S, r f * (w + t e - t f)) =
      (∑ f ∈ S, r f) * (w + t e) - ∑ f ∈ S, r f*t f := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
  calc
    _ = ∑ e ∈ S, r e * ∑ f ∈ S, r f * (w + t e - t f) := by
      simp_rw [h]
      simp only [mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib]
      have he : ∑ e ∈ S, r e * (∑ f ∈ S, r f) * t e =
          (∑ f ∈ S, r f) * ∑ e ∈ S, r e * t e := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [he,← sum_mul,← sum_mul,← sum_mul]
      ring
    _ ≤ _ := sum_le_sum fun e he => mul_le_mul_of_nonneg_left
      (sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (le_max_right _ _) (hr f hf)) (hr e he)

def highGain (Z : Finset (Edge n)) (t : Edge n → ℝ) (w lam : ℝ) (T : Sample n) :=
  ∑ e ∈ Z, (unique (inner d.P d.U) T * present e T) *
    ∑ f ∈ Z, (lam * edgeMean ν f) * max 0 (w+t e-t f)

theorem square_gain (hp : 0 < ν.probEvent (InducesTreeOn d.P)) (Z : Finset (Edge n))
    (t : Edge n → ℝ) (w lam : ℝ) (hl : 0 ≤ lam) :
    lam * (w*(∑ e ∈ Z, common d ν hp e)^2) ≤
      (onRegion ν d.P hp).avg (highGain d ν Z t w lam) := by
  let r := common d ν hp
  let q := onRegion ν d.P hp
  let J := inner d.P d.U
  have hnn (e : Edge n) : 0 ≤ edgeMean ν e := by
    rw [edgeMean,probEvent_filter]
    exact sum_nonneg fun T _ => ν.prob_nonneg T
  have hr (e : Edge n) : 0 ≤ r e := le_min (hnn e) (selected_nn q J e)
  refine le_trans (mul_le_mul_of_nonneg_left (exchange_square Z w r t (fun _ _ => hr _)) hl) ?_
  unfold highGain
  rw [mul_sum, q.avg_sum Z (fun e T => (unique J T * present e T) *
    ∑ f ∈ Z, (lam * edgeMean ν f) * max 0 (w+t e-t f))]
  refine sum_le_sum fun e he => ?_
  rw [q.avg_mul_const _ (fun T => unique J T * present e T),mul_left_comm lam (r e),mul_sum]
  apply mul_le_mul _ _ (sum_nonneg fun f _ =>
      mul_nonneg hl (mul_nonneg (hr f) (le_max_left _ _))) (selected_nn q J e)
  · exact min_le_right _ _
  · apply sum_le_sum
    intro f _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hl) (le_max_left _ _)

def highBound (w m X lam U V δ bar : ℝ) :=
  (1-δ)*bar*(2*w/9)*(1-m) + (δ*w/7)*
    (V*(1-2*m+w)+U*lam*(0.96-1.6*w-3.2*X))

theorem ninth (q : Law (Sample n)) (w ρ : ℝ) (hw : 0 ≤ w) (K : Sample n → ℕ) :
    (2*w/9)*(1-q.avg (fun T => (K T:ℝ))) ≤ q.avg (fun T => z9 w ρ (K T)) := by
  have pt (T) : (2*w/9)*(1-(K T:ℝ)) ≤ z9 w ρ (K T) := by
    rcases Nat.eq_zero_or_pos (K T) with h|h
    · simp [z9,h,max_eq_right hw]
    have h1 : (1:ℝ) ≤ K T := by exact_mod_cast (show 1 ≤ K T from h)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h1))
      (div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (by norm_num))
  have hh := q.avg_mono pt
  rw [q.avg_smul _ (fun T => 1-(K T:ℝ)),q.avg_sub (fun _ => 1) (fun T => (K T:ℝ)),
    q.avg_const] at hh
  exact hh


theorem common_arithmetic {z w u m X lam U V ψ P G D : ℝ}
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hl : 0 ≤ lam) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hz : 1-w-2*X-u ≤ z) (hP : 1-2*m+w ≤ P) (hG : lam*(w*z^2) ≤ G)
    (hD : V*w*P + U*G ≤ D) (hψ : 1.6*w*U ≤ ψ) :
    w*(V*(1-2*m+w)+U*lam*(0.96-1.6*w-3.2*X)) ≤ D + lam*u*ψ := by
  have he : 0.96-1.6*w-3.2*X-1.6*u ≤ z^2 := by
    linarith only [hz,sq_nonneg (z-0.8)]
  linarith only [hD,mul_le_mul_of_nonneg_left hG hU,
    mul_le_mul_of_nonneg_left hP (mul_nonneg hV hw),
    mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hU hl) hw),
    mul_le_mul_of_nonneg_left hψ (mul_nonneg hl hu)]

theorem high_benchmark (hx : x ∈ subtourLP (n+1)) (hν : IsMaxEntropyLimit ν)
    (hp : 0 < ν.probEvent (InducesTreeOn d.P)) (he : excess x d.P < 2)
    (Z : Finset (Edge n)) (hz : Z ⊆ inner d.P d.U) (t : Edge n → ℝ)
    (ρ lam U V δ bar ψ : ℝ) (hl : 0 ≤ lam) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hbar : 0 ≤ bar) (D : Sample n → ℝ) :
    let w := 1-d.b
    let q := onRegion ν d.P hp
    let K := fun T : Sample n => deficit T.val (d.P \ d.U)
    (1.6*w*U ≤ (w+ρ)*ψ) →
    (∀ T, q.mass T ≠ 0 → V*w*unique (inner d.P d.U) T + U*highGain d ν Z t w lam T ≤ D T) →
    highBound w (repairs ν d.P d.U) (increase d ν) lam U V δ bar ≤
      benchmark q w ρ δ bar ψ (lam * missing d ν Z) K D := by
  intro w q K hψ hd0
  have hw : 0 ≤ w := sub_nonneg.mpr d.exterior
  have hu : 0 ≤ missing d ν Z := by
    apply sum_nonneg
    intro e _
    rw [edgeMean,probEvent_filter]
    exact sum_nonneg fun T _ => ν.prob_nonneg T
  have hD : q.avg (fun T => V*w*unique (inner d.P d.U) T + U*highGain d ν Z t w lam T) ≤
      q.avg D := by
    apply sum_le_sum
    intro T _
    by_cases h : q.mass T = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hd0 T h) (q.nonneg T)
  rw [q.avg_add (fun T => V*w*unique (inner d.P d.U) T) (fun T => U*highGain d ν Z t w lam T),
    q.avg_smul _ (unique _),q.avg_smul _ (highGain _ _ _ _ _ _)] at hD
  have h := common_bound d ν hx hν hp he Z hz
  have h1 := common_arithmetic hw hu hl hU hV h.2 h.1 (square_gain d ν hp Z t w lam hl) hD hψ
  have h2 := ninth q w ρ hw K
  have hr : q.avg (fun T => (K T:ℝ)) = repairs ν d.P d.U :=
    (Conditioned.repairs_law d.P ν hν d.U d.right hp).2
  rw [hr] at h2
  unfold highBound benchmark
  linarith only [mul_le_mul_of_nonneg_left h1 hd,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.mpr hd') hbar)]

end Reservations.Exterior.Score
