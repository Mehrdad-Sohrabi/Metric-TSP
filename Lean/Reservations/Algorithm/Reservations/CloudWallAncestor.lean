import Reservations.ProposalAncestor
import Reservations.CloudWallRelief
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Ancestors in the proposal listing may use a live matrix and the
middle-excess relief. The crossing-child case needs a second cut bound
at that child. This generalizes the calculation in ProposalOriented,
using the fee argument from HeadAncestorBound. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open HeadTripod.Witness (cross_bound left_mono)
open scoped Classical
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {root : Fin n}
    {v w : Fin R.children.card} {D I : Piece n}


open HeadTripod.Cell (broadRelief broad_relief_lt broad_relief_le broad_crossing)
private def childFee (R : d.Region) (v : Fin R.children.card) :=
  HeadPole.extra (cutSum x R.P - 2) (cutSum x (R.kid v) - 2) (R.outer (R.kid v))

private theorem wide_oriented (hx : x ∈ subtourLP n) (hr : root ∉ R.P)
    (hD : D.Nonempty) (hd : D ⊆ R.P \ I) (hi : root ∉ I)
    (ha0 : 0 ≤ cutSum x I - 2) (ha1 : cutSum x I - 2 ≤ 0.4)
    (hs : (R.P ∩ I).Nonempty) (hvw : v ≠ w)
    {f m : ℝ}
    (hprice : HeadPole.unused (R.outer (R.kid v)) + HeadPole.unused (R.outer (R.kid w)) +
      childFee R v + childFee R w + 1.5*(cutSum x R.P-2) - broadRelief (cutSum x R.P - 2) < f)
    (hF : f ≤ (1 + (cutSum x R.P-2))/2)
    {S Z Q Y : Finset (Fin n)} (hS : S ⊆ R.P) (_hZ : Z ⊆ R.P)
    (hsep : Disjoint S Z) (hq : R.Pᶜ = Q ∪ Y) (hdis : Disjoint Q Y)
    (hclass : ∀ t, R.kid t ⊆ S ∨ R.kid t ⊆ Z ∨
      (D ⊆ R.kid t ∧ (R.kid t ∩ I).Nonempty))
    (hnear : 1 - (cutSum x I - 2)/2 ≤ pairSum x S Q)
    (hdq : 1 ≤ pairSum x R.P Q)
    (hk : pairSum x S Y ≤ ((cutSum x R.P - 2) + (cutSum x I - 2))/2)
    (hk' : pairSum x Z Q ≤ ((cutSum x R.P - 2) + (cutSum x I - 2))/2)
    (hu : pairSum x R.P Q - 1 + pairSum x S Y ≤
      cutSum x R.P - 2 + (cutSum x I - 2)/2)
    (hu' : pairSum x R.P Y - 1 + pairSum x Z Q ≤
      cutSum x R.P - 2 + (cutSum x I - 2)/2)
    (hm : m ≤ max ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1))
    (hless : ∀ t, t = v ∨ t = w →
      f ≤ m/2 + pairSum x (R.kid t) Y) :
    pairSum x D (I \ R.P) ≤ 1.5 * (cutSum x I - 2) := by
  have base := cross_bound hx hr hi hs hD hd (Subset.rfl : I \ R.P ⊆ I \ R.P)
  by_contra! hbig
  have hc2 : 2 * (cutSum x I - 2) < cutSum x R.P - 2 := by linarith only [base,hbig]
  have hn0 : 0 ≤ cutSum x R.P - 2 := by linarith only [hc2,ha0]
  have sum := Admissible.cut_two (x := x) hdis hq

  have hnv : 0 ≤ HeadPole.unused (R.outer (R.kid v)) := le_max_left _ _
  have hnw : 0 ≤ HeadPole.unused (R.outer (R.kid w)) := le_max_left _ _
  have child_nn (t) : 0 ≤ cutSum x (R.kid t) - 2 :=
    sub_nonneg.mpr (Admissible.cut_ge hx (R.mem_children.mp (R.kid_mem t)).1.nonempty
      (r:=root) (fun h => hr ((R.mem_children.mp (R.kid_mem t)).2 h)))
  have fee (t) : 0 ≤ childFee R t := HeadPole.extra_nn (child_nn t) _ _
  have notS (t) (ht : t = v ∨ t = w) (h : R.kid t ⊆ S) : False := by
    have h1 := hless t ht
    have h2 := left_mono hx h Y
    rcases max_choice ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1) with h4|h4 <;>
      linarith only [hm,h4,h1,h2,hprice,hnv,hnw,hu,hk,hdq,hc2,hn0,fee v,fee w,broad_relief_le hn0]
  have hv := (hclass v).resolve_left (notS v (.inl rfl))
  have hw := (hclass w).resolve_left (notS w (.inr rfl))
  have hsep' := R.children_disjoint (R.kid_mem v) (R.kid_mem w) (fun e => hvw (R.kid_inj e))
  have hinside (t) := (R.mem_children.mp (R.kid_mem t)).2

  have hb (t) : R.outer (R.kid t) = pairSum x (R.kid t) R.Pᶜ := rfl
  have hcross (t u : Fin R.children.card)
      (horder : (t = v ∧ u = w) ∨ (t = w ∧ u = v))
      (ht : D ⊆ R.kid t ∧ (R.kid t ∩ I).Nonempty) (huZ : R.kid u ⊆ Z) : False := by
    have htu : Disjoint (R.kid t) (R.kid u) := by
      rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hsep'
      · exact hsep'.symm
    have hbound := left_mono hx (union_subset (hinside t) (hinside u)) Y
    rw [pairSum_union_left x Y htu] at hbound
    have huq := left_mono hx huZ Q
    have heq := hb u
    rw [hq,Admissible.pair_two _ hdis] at heq

    have pay : 1 - R.outer (R.kid u) + childFee R t + 1.5*(cutSum x R.P-2) -
        broadRelief (cutSum x R.P-2) < f := by
      have htop : 1 - R.outer (R.kid u) ≤ HeadPole.unused (R.outer (R.kid u)) := le_max_right _ _
      have f1 := fee v
      have f2 := fee w
      rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [htop,hnv,hnw,hprice,f1,f2]
    have h1 := hless t (horder.imp And.left And.left)
    have h2 : (cutSum x R.P - 2)/4 + childFee R t <
        (cutSum x I - 2)/2 + broadRelief (cutSum x R.P - 2) := by
      rcases max_choice ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1) with h4|h4 <;>
        linarith only [h4,hm,h1,pay,heq,hbound,huq,hu',hk',sum]
    have tiny := broad_crossing hc2 (child_nn t) h2
    have hl := cross_bound hx (A := R.kid t) (fun h => hr (hinside t h)) hi ht.2 hD
      (show D ⊆ R.kid t \ I from fun _ h => mem_sdiff.mpr ⟨ht.1 h,(mem_sdiff.mp (hd h)).2⟩)
      (show I \ R.P ⊆ I \ R.kid t from fun _ h => mem_sdiff.mpr
        ⟨(mem_sdiff.mp h).1,fun k => (mem_sdiff.mp h).2 (hinside t k)⟩)
    linarith only [tiny,hl,hbig]
  rcases hv with hv|hv <;> rcases hw with hw|hw
  · have off : 1.429 + (cutSum x R.P-2) < R.outer (R.kid v) + R.outer (R.kid w) := by
      have a : 1 - R.outer (R.kid v) ≤ HeadPole.unused (R.outer (R.kid v)) := le_max_right _ _
      have b : 1 - R.outer (R.kid w) ≤ HeadPole.unused (R.outer (R.kid w)) := le_max_right _ _
      linarith only [a,b,hF,hprice,fee v,fee w,broad_relief_lt (cutSum x R.P - 2)]
    rw [hb,hb] at off
    have hq0 : Q ⊆ R.Pᶜ := by rw [hq]; exact subset_union_left
    have a0 := Admissible.pair_mono hx S hq0
    have hle := left_mono hx (union_subset hS (union_subset (hinside v) (hinside w))) R.Pᶜ
    have dis : Disjoint S (R.kid v ∪ R.kid w) := hsep.mono_right (union_subset hv hw)
    rw [pairSum_union_left x _ dis,pairSum_union_left x _ hsep',← cutSum_eq_pairSum] at hle
    linarith only [hnear,ha1,off,hle,a0]
  · exact hcross w v (.inr ⟨rfl,rfl⟩) hw hv
  · exact hcross v w (.inl ⟨rfl,rfl⟩) hv hw
  · obtain ⟨u,hu⟩ := hD
    exact disjoint_left.mp hsep' (hv.1 hu) (hw.1 hu)


end Reservations.Laminar.HeadSite.Access

namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "𝔸" => regionNode hn P



local notation "𝕄" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)



variable (S : Finset (HeadTripod.Rows C)) (v w : Fin P.children.card)
local notation "𝕍" => P.kid v
local notation "𝕎" => P.kid w
local notation "𝕖" => ex x P.P

local notation "𝕃" => less hn C L hc hK (T:=T) root P v w
local notation "𝕊" => sources hn C L hc hK (T:=T) root P S v w
local notation "𝕡" => amount hn C L hc hK (T:=T) root P S v w
local notation "𝕝" => lesser hn C L hc hK (T:=T) root P S v w
local notation "𝕦" => width hn C L hc hK (T:=T) root P S v w



open Exterior.Proposals.Small
open HeadTripod.Witness (shortfall transfer cross_bound four left_mono deficient_of_shortfall)

theorem selected_ancestor_relief {D I J : Piece n} (hD : D ∈ d.nodes) (hne : D.Nonempty)
    (hsub : D ⊂ P.P) (hI : Admissible.Side x D root I)
    (origI : ∀ A ∈ d.nodes, Disjoint A D → A ⊆ I ∨ A ⊆ (D ∪ I)ᶜ)
    (he : ex x D ≤ 0.4) (hs : (P.P ∩ I).Nonempty)
    (hr : root ∉ P.P) (hJ : Admissible.Side x P.P root J)
    (origJ : ∀ A ∈ d.nodes, Disjoint A P.P → A ⊆ J ∨ A ⊆ (P.P ∪ J)ᶜ)
    (hh : shortfall (x:=x) P.P (fun A => 2*𝕡 A) J)
    (hvw : v ≠ w) (hsmall : 𝕖 ≤ 0.4)
    (hu : 𝕦 ≤ 1/2) (hg : -HeadTripod.Cell.broadRelief 𝕖 < uncovered x P.P 𝕍 𝕎 𝕦) :
    pairSum x D (I \ P.P) ≤ 1.5 * ex x I := by
  have ha0 := sub_nonneg.mpr (Admissible.cut_ge hx hI.ne hI.root)
  have ha1 : cutSum x I - 2 ≤ 0.4 := by
    have hmiss : 0 < Admissible.missing x D I := sub_pos.mpr hI.small
    rw [Admissible.missing_eq hI.off] at hmiss
    obtain ⟨u,hu'⟩ := hI.ne
    have gy := Admissible.cut_ge hx (S := (D ∪ I)ᶜ) (r := u)
      ⟨root,mem_compl.mpr (fun h => (mem_union.mp h).elim (fun g => hr (hsub.1 g)) hI.root)⟩
      (fun h => mem_compl.mp h (mem_union_right _ hu'))
    unfold ex at he
    linarith only [gy,hmiss,he]
  rcases (I \ P.P).eq_empty_or_nonempty with h0|hout
  · rw [h0]
    simp only [pairSum,sum_empty,sum_const_zero,ex]
    linarith only [ha0]
  have hd : D ⊆ P.P \ I := fun _ h => mem_sdiff.mpr ⟨hsub.1 h,disjoint_left.mp hI.off.symm h⟩
  have h4 := four hx hr hI.root hs (hne.mono hd) hout
  have hside := transfer hx hI hsub.1 hout
  have e : P.P ∪ (I \ P.P) = P.P ∪ I := by ext; simp only [mem_union,mem_sdiff]; tauto
  have c4 : cutSum x P.P ≤ 4 := by unfold ex at hsmall; linarith only [hsmall]
  obtain ⟨Q,hq,hm⟩ := comparable_cap hn C L hc hK (T:=T) root P S v w hvw hr c4 hJ origJ hh hside
  rw [e] at hq
  have dg : Disjoint (P.P ∩ I) (P.P \ I) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have du : Disjoint (I \ P.P) (P.P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ (mem_sdiff.mp h).1)
  have dy : Disjoint P.P (P.P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_left _ h)
  have eq : P.Pᶜ = (I \ P.P) ∪ (P.P ∪ I)ᶜ := by
    ext; simp only [mem_compl,mem_union,mem_sdiff]; tauto
  have hcls := classify_child hD hsub origI
  have hp : 𝕝 ≤ 𝕡 (I \ P.P) + 𝕡 (P.P ∪ I)ᶜ := by
    refine split_total hn C L hc hK root P S v w fun i h => ?_
    obtain ⟨ho,hd'⟩ := origins hn C L hc hK root P S v w h
    rcases origI _ ho (hd'.mono_right hsub.1) with h|h
    · exact .inl fun _ h' => mem_sdiff.mpr ⟨h h',disjoint_left.mp hd' h'⟩
    refine .inr fun _ h' => mem_compl.mpr fun h'' => ?_
    exact (mem_union.mp h'').elim (disjoint_left.mp hd' h')
      (fun b => mem_compl.mp (h h') (mem_union_right _ b))
  have hF : 𝕝 ≤ (1+(cutSum x P.P-2))/2 := by
    unfold width ex at hu
    linarith only [hu]

  have hprice : HeadPole.unused (P.outer 𝕍) + HeadPole.unused (P.outer 𝕎) +
      childFee P v + childFee P w + 1.5*(cutSum x P.P-2) -
      HeadTripod.Cell.broadRelief (cutSum x P.P-2) < 𝕝 := by
    change -HeadTripod.Cell.broadRelief (cutSum x P.P-2) <
      𝕝 - (cutSum x P.P-2)/2 -
        (HeadPole.unused (P.outer 𝕍) + HeadPole.unused (P.outer 𝕎) +
          (childFee P v + childFee P w)) - (cutSum x P.P-2) at hg
    linarith only [hg]
  rcases hq with rfl|rfl
  · have ht := hside.into hx
    rw [pairSum_comm] at ht
    refine wide_oriented hx hr hne hd hI.root ha0 ha1 hs hvw hprice hF
      inter_subset_left sdiff_subset dg eq du hcls h4.inside ht.le h4.diagonal h4.off
      h4.forward h4.reverse hm ?_
    obtain ⟨h₁,h₂⟩ := on_side hn C L hc hK (T:=T) root P S v w dy
    rintro _ (rfl|rfl) <;> linarith only [h₁,h₂,hp]
  have ht := hside.away hx hr
  rw [e,pairSum_comm] at ht
  rw [union_comm] at eq
  refine wide_oriented hx hr hne hd hI.root ha0 ha1 hs hvw hprice hF
    sdiff_subset inter_subset_left dg.symm eq du.symm
    (fun t => by rcases hcls t with g|g|g <;> tauto) h4.outside ht.le h4.off h4.diagonal
    h4.reverse h4.forward hm ?_
  obtain ⟨h₁,h₂⟩ := on_side hn C L hc hK (T:=T) root P S v w
    (show Disjoint P.P (I \ P.P) from sdiff_disjoint.symm)
  rintro _ (rfl|rfl) <;> linarith only [h₁,h₂,hp]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.selected_ancestor_relief
