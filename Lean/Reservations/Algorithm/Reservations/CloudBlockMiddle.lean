import Reservations.CloudBlockOptimum
import Reservations.PathFullCharges
import Reservations.PathMiddleDisjoint

/-! Retain the actual locked edges of any optimizing basis, including
an optimizer whose arbitrary ties differ from a chosen witness. -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} (B : Blocks L) (C : ChildTrees d) (K : Labels n)

namespace Blocks

def ExtendsBy (C : ChildTrees d) : Prop :=
  ∃ A : Blocks L, B.Achieves A ∧ ∀ R, (A R).lift ⊆ C.tree R

theorem locked_lift {C : ChildTrees d} (sub : B.ExtendsBy C) (R)
    (e : ↥(B.middleEdges R)) : Sym2.map (L.localPlan R).emb e.val ∈ C.tree R := by
  obtain ⟨A,ha,sub⟩ := sub
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp e.property
  have h₁ := (ha R).preserve J hj h
  have h₂ := (A R).fixed_sub ((A R).fixed_partial hj h₁)
  exact sub R (mem_image.mpr ⟨_,h₂,rfl⟩)

variable {C} (sub : B.ExtendsBy C)

def flexAsChild (sub : B.ExtendsBy C) (R : d.Region)
    (e : ↥(B.middleEdges R)) : ↥(C.tree R) :=
  ⟨Sym2.map (L.localPlan R).emb e.val,B.locked_lift sub R e⟩

def flexChildMiddle (sub : B.ExtendsBy C) : B.Middle ↪ C.Edge where
  toFun σ := ⟨σ.1,B.flexAsChild sub σ.1 σ.2⟩
  inj' := by
    rintro ⟨R,e⟩ ⟨S,f⟩ h
    have he : R = S := congrArg Sigma.fst h
    subst S
    have hf : B.flexAsChild sub R e = B.flexAsChild sub R f :=
      eq_of_heq (Sigma.mk.inj h).2
    have hv : e = f := Subtype.ext
      (Sym2.map.injective (L.localPlan R).emb_inj (congrArg Subtype.val hf))
    rw [hv]

def flexMiddleIndex (sub : B.ExtendsBy C) :=
  (B.flexChildMiddle sub).trans (C.paidIndex K)

def flexMiddleSet (sub : B.ExtendsBy C) :=
  univ.map (B.flexMiddleIndex K sub)

theorem flexOrdinary_link (R) (e : ↥(B.middleEdges R)) :
    (C.fullPrescription K).link (B.flexMiddleIndex K sub ⟨R,e⟩) =
      .paid (C.adj R (B.flexAsChild sub R e)) :=
  C.paid_link K (B.flexChildMiddle sub ⟨R,e⟩)

theorem flexLabels_eq (R) (e : ↥(B.middleEdges R)) :
    (C.adj R (B.flexAsChild sub R e)).labels = labels (L.localPlan R).U e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
    change betweenEdges (R.kid (s((L.localPlan R).emb i,(L.localPlan R).emb j) : Sym2 _).out.1)
        (R.kid (s((L.localPlan R).emb i,(L.localPlan R).emb j) : Sym2 _).out.2) =
        betweenEdges ((L.localPlan R).U i) ((L.localPlan R).U j)
    rcases out_cases ((L.localPlan R).emb i) ((L.localPlan R).emb j) with
      ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb]
    rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb]
    exact Bands.Region.swap_between _ _

end Blocks
end Reservations.Grid

namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K : Labels n}

namespace PriceFamily
variable {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S) {C : ChildTrees d}
  (hc : IsMetric c) (ht : IsKruskal (-c) K)
  (sub : P.bases.ExtendsBy C)

def flexMarkedLinks (sub : P.bases.ExtendsBy C) :=
  ((C.fullPrescription K).withMid (P.bases.flexMiddleSet K sub)).links L hc ht

theorem flexRetention (R) (e : ↥(P.bases.middleEdges R)) :
    let a := P.flexMarkedLinks hc ht sub
    let i := P.bases.flexMiddleIndex K sub ⟨R,e⟩
    a.s i = R.price ∧ a.ledger.m i ≤ (L.localPlan R).cap e.val ∧
      a.π i ≤ min ρ ((S R).book.premium ((P.search R).labels e.val)) := by
  intro a i
  let q := L.localPlan R
  let b := C.adj R (P.bases.flexAsChild sub R e)
  have hp : a.s i = R.price := by
    change ((C.fullPrescription K).link i).price = _
    rw [P.bases.flexOrdinary_link K sub R e]
    rfl
  have he := P.bases.middle_fixed R e.property
  have he' := (P.search R).contains (mem_union_left _ he)
  have hl : b.labels = labels q.U e.val := P.bases.flexLabels_eq sub R e
  refine ⟨hp,?_,le_min (a.cap i) ?_⟩
  · have hsub : a.lowSet i ⊆ labels q.U e.val := by
      refine (filter_subset _ _).trans ?_
      change ((C.fullPrescription K).link i).bundle L ⊆ _
      rw [P.bases.flexOrdinary_link K sub R e]
      exact fun _ h => hl ▸ (b.selected L h).2
    have hm : a.ledger.m i = min 1 (a.lowMass i) := a.total i
    rw [hm,Region.Schedule.cap,← (S R).book.sum_mass x ((P.search R).search.sub he')]
    exact min_le_min le_rfl (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hx.1 _)
  have hd := (P.search R).bought.label _ he'
  have hcheapest : c (a.least i) ≤ c ((P.search R).labels e.val) := by
    change c (((C.fullPrescription K).link i).cheapest) ≤ _
    rw [P.bases.flexOrdinary_link K sub R e]
    exact b.cheapest.2 _ (hl.symm ▸ hd)
  have h₁ := a.price i
  rw [hp] at h₁
  have h₂ : R.price*(1+(S R).book.premium ((P.search R).labels e.val)) =
      c ((P.search R).labels e.val) + R.price*(S R).tracking ((P.search R).labels e.val) := by
    rw [Book.premium,← add_assoc]
    exact q.label_price _ _ _ _
  have h₃ : 0 < R.price := d.positive _
  apply le_of_mul_le_mul_left _ h₃
  linarith only [h₁,h₂,hcheapest,mul_nonneg h₃.le
    ((S R).nonneg ((P.search R).labels e.val))]

theorem flexMargin_paid (R) (e : ↥(P.bases.middleEdges R)) :
    R.price*P.previousMargin R e.val ≤
      portionMargin (P.flexMarkedLinks hc ht sub) (P.bases.flexMiddleIndex K sub ⟨R,e⟩) := by
  obtain ⟨h₁,h₂,h₃⟩ := P.flexRetention hc ht sub R e
  let a := P.flexMarkedLinks hc ht sub
  let i : Fin a.count := P.bases.flexMiddleIndex K sub ⟨R,e⟩
  change R.price*_ ≤ a.s i*(1-a.ledger.m i)*(ρ-a.π i)
  change a.s i = R.price at h₁
  rw [previousMargin,h₁,← mul_assoc]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) (d.positive R.level).le)
    (sub_le_sub_left h₃ _) (sub_nonneg.mpr (min_le_left _ _))
    (mul_nonneg (d.positive _).le
      (sub_nonneg.mpr ((P.flexMarkedLinks hc ht sub).ledger.each _)))

end PriceFamily
end Reservations.Grid

namespace Reservations.Grid.PriceFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K : Labels n}
  {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S) {C : ChildTrees d}
  (hc : IsMetric c) (ht : IsKruskal (-c) K)
  (sub : P.bases.ExtendsBy C)

theorem flexMiddle_total :
    P.middleTotal ≤ (P.flexMarkedLinks hc ht sub).ledger.midLoss := by
  let a := P.flexMarkedLinks hc ht sub
  let f := fun σ : P.bases.Middle => σ.1.price * P.previousMargin σ.1 σ.2.val
  have h : (∑ σ, f σ) ≤ ∑ σ, portionMargin a (P.bases.flexMiddleIndex K sub σ) :=
    sum_le_sum fun σ _ => P.flexMargin_paid hc ht sub σ.1 σ.2
  have e₁ : (∑ σ, f σ) = P.middleTotal := by
    rw [Fintype.sum_sigma,middleTotal]
    refine sum_congr rfl fun R _ => ?_
    dsimp only [f]
    rw [← mul_sum,sum_coe_sort,Blocks.middleEdges,sum_biUnion (P.bases.middle_disjoint R)]
  rw [e₁] at h
  change P.middleTotal ≤ ∑ i ∈ P.bases.flexMiddleSet K sub, portionMargin a i
  exact h.trans_eq (Finset.sum_map univ (P.bases.flexMiddleIndex K sub) (fun i => portionMargin a i)).symm

theorem flexMiddle_paid :
    α*P.middleTotal ≤ (Column.v:ℝ)*Paths.Global.middle (P.flexMarkedLinks hc ht sub) := by
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  have he : α ≤ (Column.v:ℝ)*Column.b/Column.t := by
    have hh := (Rat.cast_le (K := ℝ)).mpr Paths.Price.triangle.2.1
    push_cast at hh
    exact hh
  let a := P.flexMarkedLinks hc ht sub
  have hn : 0 ≤ a.ledger.midLoss :=
    sum_nonneg (s := a.mid) (f := portionMargin a) (fun _ _ => portionMargin_nn a _)
  refine (mul_le_mul_of_nonneg_left (P.flexMiddle_total hc ht sub) hα).trans
    ((mul_le_mul_of_nonneg_right he hn).trans_eq ?_)
  unfold Paths.Global.middle
  dsimp only [a]
  ring

end Reservations.Grid.PriceFamily

namespace Reservations.Grid.Blocks
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} (B : Blocks L) {C : ChildTrees d} (K : Labels n)
  (sub : B.ExtendsBy C)

theorem flexMiddle_accept (R) (e : ↥(B.middleEdges R)) :
    (C.adj R (B.flexAsChild sub R e)).accept L := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
    let σ := B.flexAsChild sub R ⟨s(i,j),he⟩
    have hout : C.ends R σ = (s((L.localPlan R).emb i,(L.localPlan R).emb j) : Sym2 _).out := rfl
    have heq : (C.adj R σ).endpoints = {(L.localPlan R).U i,(L.localPlan R).U j} := by
      simp only [Adjacency.endpoints,ChildTrees.adj,hout]
      rcases out_cases ((L.localPlan R).emb i) ((L.localPlan R).emb j) with
        ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb]
      rw [h₁,h₂,(L.localPlan R).kid_emb,(L.localPlan R).kid_emb,pair_comm]
    change Disjoint (C.adj R σ).endpoints L.removals
    rw [heq]
    refine disjoint_left.mpr fun U hU hr => ?_
    rcases mem_insert.mp hU with rfl|h
    · exact L.final_not_removed ((L.localPlan R).U_mem i) hr
    exact L.final_not_removed ((mem_singleton.mp h) ▸ (L.localPlan R).U_mem j) hr

theorem flexMiddle_not_attach :
    ∀ i ∈ B.flexMiddleSet K sub, ¬ Laminar.Attach (T := K) C L i := by
  intro i hi
  obtain ⟨σ,_,rfl⟩ := mem_map.mp hi
  obtain ⟨R,e⟩ := σ
  rintro ⟨j,he,hn⟩
  change Fin.castAdd (zeroEdges c K).card
    ((Fintype.equivFin C.Edge) ⟨R,B.flexAsChild sub R e⟩) = Fin.castAdd _ j at he
  have h : (Fintype.equivFin C.Edge).symm j = ⟨R,B.flexAsChild sub R e⟩ := by
    rw [← Fin.castAdd_inj.mp he,Equiv.symm_apply_apply]
  rw [h] at hn
  exact hn (B.flexMiddle_accept sub R e)

end Reservations.Grid.Blocks

#print axioms Reservations.Grid.Blocks.flexMiddle_not_attach
#print axioms Reservations.Grid.PriceFamily.flexMiddle_paid
