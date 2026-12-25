import Reservations.SplitScore
import Reservations.Integrate

/-!
# The regional saving after payment for both requirements

Only the singleton endpoint inequality remains as a distributional
input to this step. All later removal probabilities, the total count
cutoff, score integration and internal conditioning are performed here.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} {lam : ℝ}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)

theorem ordered_scores (S : Sample n) (hq : Q ∈ D) (hu : U ∈ L.children Q) :
    0 ≤ L.fullB S hx hl Q U ∧ L.fullB S hx hl Q U ≤ L.fullA S hx hl Q U ∧
      0 ≤ L.full9 S Q U := by
  have props : 0 ≤ L.price Q ∧ 0 ≤ L.ρ ∧ 0 ≤ Panel.weight x Q U ∧
      (∀ f ∈ inner Q U, L.price Q ≤ c f) := by
    obtain ⟨d,rfl,rfl,hs,hr⟩ := L.checked Q hq U hu
    rw [hs,hr]
    exact ⟨d.base,d.extra,sub_nonneg.mpr d.exterior,d.floor⟩
  obtain ⟨hs,hr,hw,hc⟩ := props
  let q := alternateLaw (L.interval Q) hx hl Q U
  let E := inner Q U ∩ core S
  have hp : 0 ≤ ∑ e ∈ E, (c e - L.price Q) :=
    sum_nonneg fun e he => sub_nonneg.mpr (hc e (mem_inter.mp he).1)
  have hn : 0 ≤ ∑ e ∈ E, (units (L.price Q) L.ρ (c e) : ℝ) * tick (L.price Q) L.ρ :=
    sum_nonneg fun _ _ => by unfold tick; positivity
  have ha := mul_nonneg hs hw
  refine ⟨?_,?_,mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _)⟩
  · rw [← q.avg_const 0]
    apply q.avg_mono
    intro w
    split
    · exact mul_nonneg (add_nonneg hs (le_min hp (mul_nonneg hs hr))) hw
    · cases w <;> simp
  · apply q.avg_mono
    intro w
    split
    · exact le_add_of_nonneg_right (by cases w <;> simp)
    · cases w with
      | none => exact le_max_left _ _
      | some e =>
        apply max_le_max le_rfl
        dsimp only [E] at hn
        linarith only [hn,ha,hc e.val e.property]

theorem sizes (S : Sample n) (hq : Q ∈ D) (hu : U ∈ L.children Q) :
    let v := L.v7 S hx hl
    let z := L.v9 S
    (v.exactHeight Q (v.A Q U) ∧ v.exactHeight Q (v.B Q U) ∧ v.B Q U ≤ v.A Q U) ∧
    (z.exactHeight Q (z.A Q U) ∧ z.exactHeight Q (z.B Q U) ∧ z.B Q U ≤ z.A Q U) := by
  obtain ⟨hb,hle,hz⟩ := L.ordered_scores hx hl S hq hu
  refine ⟨⟨?_,?_,hle⟩,⟨?_,?_,le_rfl⟩⟩
  · apply Potential.canonical_exact
    · exact hb.trans hle
    · exact mem_union.mpr (.inl (mem_image_of_mem _ hu))
  · apply Potential.canonical_exact
    · exact hb
    · exact mem_union.mpr (.inr (mem_image_of_mem _ hu))
  · apply Potential.canonical_exact
    · exact hz
    · exact mem_union.mpr (.inl (mem_image_of_mem _ hu))
  · apply Potential.canonical_exact
    · exact hz
    · exact mem_union.mpr (.inr (mem_image_of_mem _ hu))

def credit (δ : ℝ) (S : Sample n) (Q U : Shore (n+1)) (s k t : ℝ) :=
  (1-δ)/9 * (L.v9 S).paid ∅ Q U s k t +
  δ/7 * (L.v7 S hx hl).paid D Q U s k t

def exits (Q : Shore (n+1)) (z : Triple n) (U : Shore (n+1)) :=
  total (outer Q U) z

def means (q : Law (Triple n)) (Q : Shore (n+1)) (U : Shore (n+1)) :=
  q.avg (fun z => (exits Q z U : ℝ))

def endpointTests (Q : Shore (n+1)) (q : Law (Triple n)) (p : ℝ)
    (s k t : Shore (n+1) → ℝ) :=
  Single.Endpoints q p (L.children Q) (exits Q) (means q Q) s k t

theorem fixed_bound (hpD : P.image Fin.castSucc ∈ D) (hP : P.Nonempty)
    (he : excess x P < 2) (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (s k t : Shore (n+1) → ℝ)
    (ht : ∀ U ∈ L.children (P.image Fin.castSucc), 0 ≤ t U ∧ t U ≤ 1)
    (bound : L.endpointTests (P.image Fin.castSucc) (Conditioned.draws P hx μ hp)
      (exitMean x μ P) s k t) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (S : Sample n) :
    let Q := P.image Fin.castSucc
    let q := Conditioned.draws P hx μ hp
    (∑ U ∈ L.children Q, means q Q U * L.credit hx hl δ S Q U (s U) (k U) (t U)) ≤
      exitMean x μ P * q.avg (L.fixed hx hl δ Q S) := by
  let Q := P.image Fin.castSucc
  let q := Conditioned.draws P hx μ hp
  let p := exitMean x μ P
  let N := exits Q
  let m := means q Q
  let all := total (cutEdges Q)
  have pos : 0 ≤ p := by
    unfold p
    rw [← Conditioned.cut_total P hx μ hp]
    exact sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have tail (U) (hu : U ∈ L.children Q) :
      p * q.avg (fun z => if 21 < all z then (N z U : ℝ) else 0) ≤ m U / 1000000 :=
    Conditioned.cutoff21 P hx μ hμ hP hp he (outer_in_cut (L.child_sub hpD hu))
  let f := fun (v : Potential (n+1)) R z =>
    if 21 < all z then 0 else v.integrated R Q (L.children Q) (N z)
  let a := L.v7 S hx hl
  let b := L.v9 S
  have h7 := a.thinned Q D (L.children Q) q p pos N all m s k t ht bound tail
    (fun U hu => (L.sizes hx hl S hpD hu).1)
  have h9 := b.thinned Q ∅ (L.children Q) q p pos N all m s k t ht bound tail
    (fun U hu => (L.sizes hx hl S hpD hu).2)
  have eq : L.fixed hx hl δ Q S = fun z => (1-δ)/9 * f b ∅ z + δ/7 * f a D z := by
    funext z
    unfold fixed
    by_cases hz : 21 < all z
    · simp [show ¬ total (cutEdges Q) z ≤ 21 from not_le.mpr hz,f,hz]
    · simp [show total (cutEdges Q) z ≤ 21 from le_of_not_gt hz,f,hz,integrand,a,b,all,Q,N]
      ring!
  have credit_eq (U) : m U * L.credit hx hl δ S Q U (s U) (k U) (t U) =
      (1-δ)/9 * (m U * b.paid ∅ Q U (s U) (k U) (t U)) +
      δ/7 * (m U * a.paid D Q U (s U) (k U) (t U)) := by
    unfold credit a b
    ring
  change (∑ U ∈ L.children Q, m U * L.credit hx hl δ S Q U (s U) (k U) (t U)) ≤
      p * q.avg (L.fixed hx hl δ Q S)
  simp_rw [credit_eq]
  rw [eq,q.avg_add (fun z => (1-δ)/9 * f b ∅ z) (fun z => δ/7 * f a D z),
    q.avg_smul _ (f b ∅),q.avg_smul _ (f a D),sum_add_distrib,← mul_sum,← mul_sum,mul_add,
    mul_left_comm p ((1-δ)/9),mul_left_comm p (δ/7)]
  exact add_le_add (mul_le_mul_of_nonneg_left h9 (div_nonneg (sub_nonneg.mpr hd') (by norm_num)))
    (mul_le_mul_of_nonneg_left h7 (by positivity))

end Reservations.Exterior.Trees.RegionList
