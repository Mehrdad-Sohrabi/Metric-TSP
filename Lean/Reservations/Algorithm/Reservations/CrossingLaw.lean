import Reservations.PhysicalDraw

/-!
# Original crossings under conditional sampling

Every label in the designated crossing set lies in the nonroot graph.
Mapping this set back identifies the mean of the rounded premium and
the exact disallowed interval mass.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {s : ℝ}
    (P U : Shore n)

theorem inner_map :
    inner (P.image Fin.castSucc) (U.image Fin.castSucc) =
      (inner P U).map (liftLabel n) := by
  have hmap : internalEdges (P.image Fin.castSucc) = (internalEdges P).map (liftLabel n) := by
    change insideEdges (P.image Fin.castSucc) = (insideEdges P).map (liftLabel n)
    rw [inside_map,map_eq_image]
    rfl
  ext f
  rw [Exchange.inner,mem_inter,hmap]
  constructor
  · rintro ⟨hf,hg⟩
    obtain ⟨e,he,rfl⟩ := mem_map.mp hg
    exact mem_map.mpr ⟨e,mem_inter.mpr ⟨(map_cut_edge U e).mp hf,he⟩,rfl⟩
  · intro hf
    obtain ⟨e,he,rfl⟩ := mem_map.mp hf
    exact ⟨(map_cut_edge U e).mpr (mem_inter.mp he).1,mem_map.mpr ⟨e,(mem_inter.mp he).2,rfl⟩⟩

def sampledCross (T : Sample n) := inner (P.image Fin.castSucc) (U.image Fin.castSucc) ∩ core T

theorem cross_map (T : Sample n) :
    sampledCross P U T = (inner P U ∩ T.val).map (liftLabel n) := by
  rw [sampledCross,inner_map,core,map_inter]

theorem cross_count (T : Sample n) : (sampledCross P U T).card = times (inner P U) T := by
  rw [cross_map,card_map,times,inter_comm]

theorem fee_original (ν : TreeDist n (internal x)) (f : Edge n) (hf : f ∈ inner P U) :
    x (liftLabel n f) = edgeMean ν f := by
  rw [edgeMean,probEvent_filter]
  exact (ν.marginals f (internalEdges_subset_edgeFinset P (mem_inter.mp hf).2)).symm

def approved (c : Vec (n+1)) (s : ℝ) :=
  (inner P U).filter fun e => liftLabel n e ∈ intervalLabels c s ρ

def missingX (x c : Vec (n+1)) (s : ℝ) :=
  Lottery.missingMass x (P.image Fin.castSucc) (U.image Fin.castSucc) (intervalLabels c s ρ)

variable (d : Candidate c x)

theorem excluded_eq (ν : TreeDist n (internal x)) :
    missingX d.P d.U x c d.s = missing d ν (approved d.P d.U c d.s) := by
  have h : inner d.P d.U \ approved d.P d.U c d.s =
      (inner d.P d.U).filter fun e => liftLabel n e ∉ intervalLabels c d.s ρ := by
    ext e
    simp only [mem_sdiff,approved,mem_filter]
    tauto
  rw [missingX,Lottery.missingMass,inner_map,sum_map,missing,h,sum_filter]
  refine sum_congr rfl fun e he => ?_
  rw [fee_original d.P d.U ν e he]
  split <;> simp_all

theorem mass_cap (hx : x ∈ subtourLP (n+1)) (hs : 0 < d.s) :
    α d.b ≤ (physicalDraw c hx hs (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)).mass +
      Λ*missingX d.P d.U x c d.s := by
  let P := d.P.image Fin.castSucc
  let U := d.U.image Fin.castSucc
  let B := intervalLabels c d.s ρ
  have he : intervalMass x P U B + missingX d.P d.U x c d.s = cutSum x U-d.b :=
    Lottery.mass_identity _ (image_subset_image d.sub)
  have hc : 2 ≤ cutSum x U := hx.2.2 _ (d.left.image _)
    (fun h => last_not_mem d.U (show Fin.last n ∈ U from h.symm ▸ mem_univ _))
  have h0 : 0 ≤ missingX d.P d.U x c d.s := Lottery.missing_nn B hx
  change α d.b ≤ (∑ i : ↥(inner P U), alternateWeight x Λ P U B i.val) + _
  rw [alternateWeight_total B hx lam_nn]
  refine le_trans ?_ (le_of_eq (min_add_add_right _ _ _))
  apply le_min
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg lam_nn h0))
  · refine (min_le_right _ _).trans ?_
    rw [← mul_add,he]
    exact mul_le_mul_of_nonneg_left (by linarith) lam_nn

theorem premium_income (hx : x ∈ subtourLP (n+1)) (hs : 0 < d.s)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (hp : 0 < ν.probEvent (InducesTreeOn d.P)) :
    (physicalDraw c hx hs (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)).expense ≤
      Λ*(onRegion ν d.P hp).avg (fun T => selectedPremium c d.s (sampledCross d.P d.U T)) := by
  let J := inner d.P d.U
  let K := inner (d.P.image Fin.castSucc) (d.U.image Fin.castSucc)
  have pre (f : ↥K) : ∃ e ∈ J, liftLabel n e = f.val := mem_map.mp ((inner_map d.P d.U) ▸ f.property)
  choose g hg hg' using pre
  refine expense_bound _ hx ν hν d.P (d.left.mono d.sub) hp g
    (fun i => (mem_inter.mp (hg i)).2) _ ?_ lam_nn ?_
  · intro T _
    have h1 := (premium_bounds hs (sampledCross d.P d.U T)
      (c := c) (fun e he => d.floor e (mem_inter.mp he).1)).2.2
    refine le_trans (le_of_eq ?_) h1
    have ht (i : ↥K) : present (g i) T = if i.val ∈ core T then 1 else 0 := by
      rw [← hg' i]
      simp [present,core]
    change (∑ i : ↥K, fractionPaid d.s (c i.val) * present (g i) T) = _
    simp_rw [ht,mul_ite,mul_one,mul_zero]
    rw [sum_coe_sort K (fun f => if f ∈ core T then fractionPaid d.s (c f) else 0),
      ← sum_filter,filter_mem_eq_inter]
    rfl
  · intro i
    have h : edgeMean ν (g i) = x i.val := by
      rw [← fee_original d.P d.U ν _ (hg i),hg' i]
    rw [h]
    exact (alternateWeight_bounds _ hx lam_nn _ _ _).2

end Reservations.Exterior.Controls.Region
