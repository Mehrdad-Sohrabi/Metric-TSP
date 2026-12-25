import Reservations.CoarseHit

/-!
# A computable exterior test in LP masses

We use the nine-position comparison. The lower bound below is independent
of the maximum-entropy law, the sampled tree and the two root draws.
The internal deficit is averaged using the conditional edge marginals.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open Reservations.Exterior.Trees.Count
open Conditioned
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} (L : RegionList c x D)
    (hx : x ∈ subtourLP (n+1))

def slack (x : Vec (n+1)) (Q : Shore (n+1)) := cutSum x Q - 2

def estimate (x : Vec (n+1)) (Q U : Shore (n+1)) :=
  1 - mass x Q U + (slack x Q + slack x U)/2

def repairValue (Q U : Shore (n+1)) :=
  2 * max 0 (L.price Q * (1 - mass x Q U - 2*L.ρ*estimate x Q U))

theorem core_count (T : Sample n) (P : Shore n) :
    (internalEdges (P.image Fin.castSucc) ∩ core T).card =
      (internalEdges P ∩ T.val).card := by
  rw [core_part,card_map,insidePart_eq_internalEdges_inter (mem_treeFamily.mp T.property).1]

include hx in
theorem estimate_repairs (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    (onRegion μ P hp).avg (fun T => (deficit (core T) (Q \ U) : ℝ)) ≤ estimate x Q U := by
  obtain ⟨d,hd,rfl,_,_⟩ := L.checked _ hD U hu
  have eq : P = d.P := (image_injective (Fin.castSucc_injective n)) hd
  subst P
  let q := onRegion μ d.P hp
  have hm := (repairs_law d.P μ hμ d.U d.right hp).2
  have ht (T : Sample n) : deficit (core T) (d.P.image Fin.castSucc \ d.U.image Fin.castSucc) =
      deficit T.val (d.P \ d.U) := by
    rw [← image_sdiff _ _ (Fin.castSucc_injective n),deficit,deficit,
      core_count,card_image_of_injective _ (Fin.castSucc_injective n)]
  obtain ⟨_,hgain,hr⟩ := repair_mean hx μ hμ d.P d.U d.sub d.right he
  dsimp only
  simp_rw [ht,hm]
  change repairs μ d.P d.U ≤ 1 - pairSum x (d.U.image Fin.castSucc) (d.P.image Fin.castSucc)ᶜ +
    (excess x d.P + excess x d.U)/2
  linarith only [hr,hgain]

include hx in
theorem repair_mean_lower (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    L.repairValue Q U ≤ (onRegion μ P hp).avg (fun T => L.full9 T Q U) := by
  let Q := P.image Fin.castSucc
  let q := onRegion μ P hp
  let f := fun T => (deficit (core T) (Q \ U) : ℝ)
  let a := 2*L.price Q*(1-mass x Q U)
  let b := 4*L.price Q*L.ρ
  have hprice : 0 ≤ L.price Q ∧ 0 ≤ L.ρ := by
    obtain ⟨d,_,_,hs,hr⟩ := L.checked Q hD U hu
    rw [hs,hr]; exact ⟨d.base,d.extra⟩
  have hb : 0 ≤ b := by unfold b; have := hprice.1; have := hprice.2; positivity
  have pt (T) : a - b*f T ≤ L.full9 T Q U := by
    unfold full9 internal9
    have h : L.price Q * (Panel.weight x Q U - 2*L.ρ*f T) ≤
        max 0 (L.price Q * (Panel.weight x Q U - 2*L.ρ*f T)) := le_max_right _ _
    unfold a b mass
    unfold Panel.weight f at *
    linarith only [h]
  have h := q.avg_mono pt
  rw [q.avg_sub (fun _ => a) (fun T => b*f T),q.avg_const,q.avg_smul _ f] at h
  have hm : q.avg f ≤ estimate x Q U := L.estimate_repairs hx hD hu μ hμ he hp
  have hh : a - b * estimate x Q U ≤ q.avg (fun T => L.full9 T Q U) :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hm hb) _).trans h
  have hn : 0 ≤ q.avg (fun T => L.full9 T Q U) := by
    rw [← q.avg_const 0]
    exact q.avg_mono fun _ => mul_nonneg (by norm_num) (le_max_left _ _)
  change L.repairValue Q U ≤ q.avg (fun T => L.full9 T Q U)
  rw [repairValue,mul_max_of_nonneg _ _ (by norm_num),mul_zero]
  refine max_le hn ?_
  unfold a b at hh
  linarith only [hh]

def childCredit (Q U : Shore (n+1)) :=
  (1-slack x Q/2) * max 0 (mass x Q U - slack x Q/2) *
    ((L.coeff Q U - 1/2000000) * L.repairValue Q U / 9)

def test (Q : Shore (n+1)) :=
  if slack x Q < 2 then ∑ U ∈ L.children Q, L.childCredit Q U else 0

end Reservations.Exterior.Trees.RegionList
