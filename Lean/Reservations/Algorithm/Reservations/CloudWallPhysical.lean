import Reservations.CloudWallGate
import Reservations.ProposalPhysical
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Middle-excess pole bounds on original shores. We use the original
witness, the surrounding proposal cap and the same conditional tree law
for both poles. The mass calculation has no small-excess restriction. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Finset TSPGap Exchange Admissible Trees Laminar.HeadTripod.Middle
open scoped Classical
set_option maxHeartbeats 3400000
set_option maxRecDepth 5200

variable {n : ℕ}
structure Domain (x : Vec n) (r : Fin n) (P I U V : Shore n) : Prop where
  free : r ∉ P
  side : Admissible.Side x P r I
  cap : ex x P ≤ 0.4
  left : U ⊆ P
  right : V ⊆ P
  une : U.Nonempty
  vne : V.Nonempty
  sep : Disjoint U V

variable {x : Vec n} {P I C U V : Shore n} {r : Fin n}
  (hx : x ∈ subtourLP n) (G : Domain x r P I U V)

theorem Domain.swap (G : Domain x r P I U V) : Domain x r P I V U :=
  ⟨G.free,G.side,G.cap,G.right,G.left,G.vne,G.une,G.sep.symm⟩

include G in
theorem Domain.ne : P.Nonempty := G.une.mono G.left

include G hx in
theorem Domain.e0 : 0 ≤ ex x P := sub_nonneg.mpr (cut_ge hx G.ne G.free)

include G hx in
theorem Domain.a0 : 0 ≤ ex x I := sub_nonneg.mpr (cut_ge hx G.side.ne G.side.root)

include G hx in
theorem Domain.j0 : 0 ≤ ex x (P ∪ I) := sub_nonneg.mpr
  (cut_ge hx (G.ne.mono subset_union_left) (r:=r) fun h => (mem_union.mp h).elim G.free G.side.root)

include G in
theorem Domain.witness : ex x I + ex x (P ∪ I) ≤ ex x P := by
  have h := missing_eq (x:=x) G.side.off
  rw [missing,cutSum_compl] at h
  unfold ex
  linarith only [h,G.side.small]

include hx G in
theorem Domain.price_b : outside x P U ≤ 1 + (ex x P + ex x U)/2 := by
  have hd : Disjoint U Pᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (G.left h)
  have hw : U ∪ Pᶜ = (P \ U)ᶜ := by ext; simp only [mem_union,mem_compl,mem_sdiff]; tauto
  have h := cutSum_add_cutSum_of_disjoint x hd
  rw [hw,cutSum_compl,cutSum_compl] at h
  have hne : (P \ U).Nonempty := G.vne.mono fun _ hv =>
    mem_sdiff.mpr ⟨G.right hv,disjoint_left.mp G.sep.symm hv⟩
  have h' := cut_ge hx hne (r:=r) (fun h' => G.free (mem_sdiff.mp h').1)
  unfold outside ex
  linarith only [h,h']

include G in
theorem Domain.broke : outside x P U - pairSum x U I = outside x (P ∪ I) U := by
  have hd : Disjoint I (P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ h)
  unfold outside
  rw [compl_side G.side.off.symm,union_comm I P,pairSum_union_right x U hd]
  ring

include G in
theorem Domain.X : pairSum x P I = 1+(ex x P+ex x I-ex x (P ∪ I))/2 := by
  unfold ex
  linarith only [cutSum_add_cutSum_of_disjoint x G.side.off.symm]

include G in
theorem Domain.Y : outside x (P ∪ I) P = 1+(ex x P+ex x (P ∪ I)-ex x I)/2 := by
  have hd : Disjoint I (P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ h)
  have hc := cutSum_eq_pairSum x P
  rw [compl_side G.side.off.symm,union_comm I P,pairSum_union_right x P hd] at hc
  have eq := G.X
  unfold outside ex at *
  linarith only [eq,hc]

include hx G in
theorem Domain.pole {p : Rate} (hp : PoleBounds x P I U p) (C : Shore n) :
    PoleOK (ex x P) (ex x (P ∪ I)) (physical x P I C U p) := by
  refine ⟨sub_nonneg.mpr (cut_ge hx G.une (r:=r) (fun h => G.free (G.left h))),
    G.price_b hx,sub_nonneg.mpr (pair_mono hx U inter_subset_left),
    sub_nonneg.mpr hp.link_upper,hp.link_nn,hp.mass_nn,?_,hp.inside_lower,?_⟩
  · change p.mass ≤ _
    linarith only [hp.mass_upper,G.Y,G.a0 hx,G.witness]
  change outside x P U - pairSum x U I - _ ≤ _
  rw [G.broke]
  exact hp.mass_lower

include hx G in
theorem Domain.both_amounts (A : Shore n) : pairSum x U A + pairSum x V A ≤ pairSum x P A := by
  rw [← pairSum_union_left _ _ G.sep,pairSum_comm,pairSum_comm x P]
  exact pair_mono hx _ (union_subset G.left G.right)

include hx G in
theorem Domain.wide_data {p q : Rate} {s u t z : ℝ} (R : Rates x P I C U V s p q)
    (lo : 0.282 ≤ ex x P) (hu : u = 1/2-t+z) (hz : z = reserve x P U V + fees x P U V)
    (ht : z ≤ t) (ht' : t ≤ 0.287) (highShare : 0.26 ≤ u) :
    Data (ex x P) (ex x I) (ex x (P ∪ I)) u (pairSum x P (I \ C)) t z
      (physical x P I C U p) (physical x P I C V q) := by
  refine ⟨lo,G.cap,G.a0 hx,G.j0 hx,G.witness,by rw [hu]; ring,hz.symm,ht,ht',highShare,
    G.pole hx R.left _,G.swap.pole hx R.right _,?_,R.links,?_,?_,?_⟩
  · dsimp only [Pole.lost,physical]
    rw [witness_loss,witness_loss]
    exact G.both_amounts hx _
  · dsimp only [Pole.y,physical]
    rw [G.broke,G.swap.broke]
    exact R.exits
  · exact (G.both_amounts hx _).trans_eq G.X
  dsimp only [Pole.y,physical]
  rw [G.broke,G.swap.broke]
  exact (G.both_amounts hx _).trans_eq G.Y

include hx G in
theorem Domain.data {p q : Rate} {s u t z : ℝ} (R : Rates x P I C U V s p q)
    (lo : 0.282 ≤ ex x P) (hu : u = 1/2-t+z) (hz : z = reserve x P U V + fees x P U V)
    (ht : z ≤ t) (ht' : t ≤ 0.227) :
    Data (ex x P) (ex x I) (ex x (P ∪ I)) u (pairSum x P (I \ C)) t z
      (physical x P I C U p) (physical x P I C V q) := by
  have nonneg : 0 ≤ z := by
    rw [hz]
    have h₁ := (G.pole hx R.left C).j_nn
    have h₂ := (G.swap.pole hx R.right C).j_nn
    exact add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (add_nonneg h₁ h₂)
  exact G.wide_data hx R lo hu hz ht (by linarith only [ht']) (by linarith only [hu,ht',nonneg])

include hx G in
theorem rates_bound {u t z s : ℝ} {p q : Rate} (R : Rates x P I C U V s p q)
    (lo : 0.282 ≤ ex x P) (hu : u = 1/2-t+z) (hz : z = reserve x P U V + fees x P U V)
    (ht : z ≤ t) (ht' : t ≤ 0.227)
    (cases : witnessI x P I C U V u ∨ witnessY x P I U V u) :
    saving (ex x P) t z - t ≤ (Column.K:ℝ) * s +
      pairSum x P (I \ C) + regional (ex x P) t z := by
  have h := G.data hx R lo hu hz ht ht'
  refine le_trans (saving_bound h ?_) (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (rates_term R) (by norm_num [Column.K])) le_rfl) le_rfl)
  rcases cases with hi|hy
  · exact .inl (from_witness_I hi p q)
  right
  constructor <;> dsimp only [physical,Pole.y]
  · rw [G.broke]; exact hy.1
  rw [G.swap.broke]; exact hy.2

section Original
variable {n : ℕ} {x : Vec (n+1)} {P I C U V : Shore (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

theorem physical_bound (hμ : IsMaxEntropyLimit μ)
    (G : Domain x (Fin.last n) P I U V) {u t z : ℝ}
    (lo : 0.282 ≤ ex x P) (hu : u = 1/2-t+z) (hz : z = reserve x P U V + fees x P U V)
    (ht : z ≤ t) (ht' : t ≤ 0.227)
    (cases : witnessI x P I C U V u ∨ witnessY x P I U V u) :
    saving (ex x P) t z - t ≤ (Column.K:ℝ) * expected hx μ P I C U V +
      pairSum x P (I \ C) + regional (ex x P) t z := by
  obtain ⟨p,q,R,_,_⟩ := capped_original_rates hx μ hμ G.free G.side
    G.cap G.left G.right G.sep G.une G.vne C
  exact rates_bound hx G R lo hu hz ht ht' cases

end Original
end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.physical_bound
