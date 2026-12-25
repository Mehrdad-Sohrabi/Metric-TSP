import Reservations.HeadLesser
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The ancestor bound for eligible cells
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Witness
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SimpleGraph
open scoped Classical
set_option maxHeartbeats 700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region) (a b : Fin R.children.card)

local notation "𝕂" => aboveKeep K R.P
local notation "𝕞" => amount (T := T) hn C L hc hK root 𝕂 R a b
local notation "𝔇" => observed (T := T) hn C L hc hK root K R
local notation "𝔊" => edgeGraph (C.tree R)
local notation "𝔐" => Portions.matrix (𝔇)
local notation "𝕊" => active (T := T) hn C L hc hK root K R

private theorem classify {D I : Finset (Fin n)} (_hd : D ⊆ R.P)
    (hD : D ∈ (ofBands d hn).sets) (hi : admissible (d := d) hn root K D I)
    (hs : (R.P ∩ I).Nonempty) (t : Fin R.children.card) :
    R.kid t ⊆ R.P ∩ I ∨ R.kid t ⊆ R.P \ I ∨
      (D ⊆ R.kid t ∧ (R.kid t ∩ I).Nonempty) := by
  have ht := R.kid_mem t
  have hsub := (R.mem_children.mp ht).2
  by_cases h : Disjoint (R.kid t) D
  · rcases hi.2.2 _ ((mem_ofBands d hn).mpr (.inl ⟨_,(R.mem_children.mp ht).1⟩)) h with u|u
    · exact Or.inl fun _ v => mem_inter.mpr ⟨hsub v,u v⟩
    · exact Or.inr (Or.inl fun _ v => mem_sdiff.mpr ⟨hsub v,fun q =>
        mem_compl.mp (u v) (mem_union_right _ q)⟩)
  have hdt : D ⊆ R.kid t := by
    rcases (ofBands d hn).laminar _ hD _
        ((mem_ofBands d hn).mpr (.inl ⟨_,(R.mem_children.mp ht).1⟩)) with u|u|u
    · exact u
    · by_contra hh
      obtain ⟨p,hp⟩ := hs
      obtain ⟨V,hV,hpV⟩ := R.children_cover (mem_inter.mp hp).1
      have hle := above_child d hn R ht hV hD ⟨u,hh⟩
      exact disjoint_left.mp hi.1.off (mem_inter.mp hp).2 (hle hpV)
    · exact (h u.symm).elim
  by_cases h' : (R.kid t ∩ I).Nonempty
  · exact Or.inr (Or.inr ⟨hdt,h'⟩)
  · exact Or.inr (Or.inl fun v hv => mem_sdiff.mpr ⟨hsub hv,fun hu =>
      h' ⟨v,mem_inter.mpr ⟨hv,hu⟩⟩⟩)

private theorem oriented {D I : Finset (Fin n)} (hr : root ∉ R.P)
    (hD : D.Nonempty) (hd : D ⊆ R.P \ I) (hi : root ∉ I)
    (ha0 : 0 ≤ cutSum x I - 2) (ha1 : cutSum x I - 2 ≤ 0.24)
    (hs : (R.P ∩ I).Nonempty)
    {v w : Fin R.children.card} (hvw : v ≠ w)
    (hE : (𝔐).Eligible (poleFee R) v w)
    (hF : (𝔐).lesser v w ≤ (1 + (𝔐).e)/2)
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
    (hm : 𝕞 Q ≤ max ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1))
    (hless : ∀ t, t = v ∨ t = w →
      (𝔐).lesser v w ≤ 𝕞 Q/2 + pairSum x (R.kid t) Y) :
    pairSum x D (I \ R.P) ≤ 1.5 * (cutSum x I - 2) := by
  have base := cross_bound hx hr hi hs hD hd (Subset.rfl : I \ R.P ⊆ I \ R.P)
  by_contra! hbig
  have hc2 : 2 * (cutSum x I - 2) < cutSum x R.P - 2 := by linarith only [base,hbig]
  have hn0 : 0 ≤ cutSum x R.P - 2 := by linarith only [hc2,ha0]
  have sum := Admissible.cut_two (x := x) hdis hq
  have fee := poleFee_nn R hx
  have hprice := hE.2
  rw [observed_excess] at hprice
  have hnv : 0 ≤ (𝔐).topDef v := le_max_left _ _
  have hnw : 0 ≤ (𝔐).topDef w := le_max_left _ _
  have pos : 0 ≤ (𝔐).target (poleFee R) v w :=
    add_nonneg (add_nonneg hnv hnw) (add_nonneg (fee v) (fee w))
  have notS (t) (ht : t = v ∨ t = w) (h : R.kid t ⊆ S) : False := by
    have h1 := hless t ht
    have h2 := left_mono hx h Y
    have h3 := Cell.relief_le hn0
    rcases max_choice ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1) with h4|h4 <;>
      linarith only [hm,h4,h1,h2,h3,hprice,pos,hu,hk,hdq,hc2,hn0]
  have hv := (hclass v).resolve_left (notS v (.inl rfl))
  have hw := (hclass w).resolve_left (notS w (.inr rfl))
  have hsep' := R.children_disjoint (R.kid_mem v) (R.kid_mem w) (fun e => hvw (R.kid_inj e))
  have hinside (t) := (R.mem_children.mp (R.kid_mem t)).2
  have hb (t) : (𝔐).b t = pairSum x (R.kid t) R.Pᶜ :=
    observed_b (T := T) hn C L hc hK root K R t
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
    have pay : 1 - (𝔐).b u + poleFee R t ≤ (𝔐).target (poleFee R) v w := by
      unfold Cell.target
      have htop : 1 - (𝔐).b u ≤ (𝔐).topDef u := le_max_right _ _
      have f1 := fee v
      have f2 := fee w
      rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [htop,hnv,hnw,f1,f2]
    have h1 := hless t (horder.imp And.left And.left)
    have h2 : (cutSum x R.P - 2)/4 + poleFee R t <
        (cutSum x I - 2)/2 + Cell.relief (cutSum x R.P - 2) := by
      rcases max_choice ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1) with h4|h4 <;>
        linarith only [h4,hm,h1,hprice,pay,heq,hbound,huq,hu',hk',sum]
    have hp : R.P ≠ univ := fun h => hr (h.symm ▸ mem_univ root)
    unfold poleFee at h2
    rw [show Grid.excess x R.P = cutSum x R.P - 2 from ite_eq_right hp] at h2
    have hrt := HeadPole.child_excess_eq R (R.kid_mem t)
    have hr0 : 0 ≤ Grid.excess x (R.kid t) := by
      rw [hrt]
      exact R.child_excess hx (R.kid_mem t)
    have hsmall := (Cell.small_crossing hc2 hr0 h2).2.2.2
    have hl := cross_bound hx (A := R.kid t) (fun h => hr (hinside t h)) hi ht.2 hD
      (show D ⊆ R.kid t \ I from fun _ h => mem_sdiff.mpr ⟨ht.1 h,(mem_sdiff.mp (hd h)).2⟩)
      (show I \ R.P ⊆ I \ R.kid t from fun _ h => mem_sdiff.mpr
        ⟨(mem_sdiff.mp h).1,fun k => (mem_sdiff.mp h).2 (hinside t k)⟩)
    linarith only [hsmall,hrt,hl,hbig]
  rcases hv with hv|hv <;> rcases hw with hw|hw
  · have off := (𝔐).exterior_gap hE (fee v) (fee w) hF
    rw [observed_excess,hb,hb] at off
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

/-- **Lemma `head:ancestor`, nontrivial case.** The chosen ancestor is
root-free, strictly above D, meets I, and has an eligible pair with a
witness on the chosen split. The bound does not need minimality. If no
ancestor exists then the outside part is empty. -/
theorem ancestor {D I J : Finset (Fin n)}
    (hD : D ∈ (ofBands d hn).sets) (hsub : D ⊆ R.P)
    (hI : admissible (d := d) hn root K D I)
    (he : cutSum x D - 2 ≤ 0.24) (hs : (R.P ∩ I).Nonempty)
    (hr : root ∉ R.P) (hJ : admissible (d := d) hn root K R.P J)
    (hh : shortfall (x := x) R.P (𝕞) J)
    (hnos : (𝔐).NoSplit 𝔊)
    {v w : Fin R.children.card} (hvw : v ≠ w)
    (hv : v ∈ (𝔇).rem) (hw : w ∈ (𝔇).rem)
    (ha : ((𝔊).deleteEdges {s(a,b)}).Reachable a v)
    (hb : ((𝔊).deleteEdges {s(a,b)}).Reachable b w)
    (hel : (𝔐).Eligible (poleFee R) v w) :
    pairSum x D (I \ R.P) ≤ 1.5 * (cutSum x I - 2) := by
  have ha0 := sub_nonneg.mpr (Admissible.cut_ge hx hI.1.ne hI.1.root)
  have ha1 : cutSum x I - 2 ≤ 0.24 := by
    have hmiss : 0 < Admissible.missing x D I := sub_pos.mpr hI.1.small
    rw [Admissible.missing_eq hI.1.off] at hmiss
    obtain ⟨u,hu⟩ := hI.1.ne
    have gy := Admissible.cut_ge hx (S := (D ∪ I)ᶜ) (r := u)
      ⟨root,mem_compl.mpr (fun h => (mem_union.mp h).elim (fun g => hr (hsub g)) hI.1.root)⟩
      (fun h => mem_compl.mp h (mem_union_right _ hu))
    linarith only [gy,hmiss,he]
  rcases (I \ R.P).eq_empty_or_nonempty with h0|hu
  · rw [h0]
    simp only [pairSum,sum_empty,sum_const_zero]
    linarith only [ha0]
  have hd : D ⊆ R.P \ I := fun _ h => mem_sdiff.mpr ⟨hsub h,disjoint_left.mp hI.1.off.symm h⟩
  have hne := (ofBands d hn).ne D hD
  have h4 := four hx hr hI.1.root hs (hne.mono hd) hu
  have hF := (𝔐).lesser_le_excess (child_connected C R) hnos hvw hv hw
  have he4 : cutSum x R.P ≤ 4 := by
    have pos : 0 ≤ (𝔐).target (poleFee R) v w := add_nonneg
      (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (poleFee_nn R hx v) (poleFee_nn R hx w))
    have h2 := hel.2
    have hr' := Cell.relief_lt (𝔐).e
    have hlim : (𝔐).e ≤ 2 := by linarith only [h2,hr',pos,hF]
    rw [observed_excess] at hlim
    linarith only [hlim]
  have hside := transfer hx hI.1 hsub hu
  have e : R.P ∪ (I \ R.P) = R.P ∪ I := by ext; simp only [mem_union,mem_sdiff]; tauto
  obtain ⟨Q,hq,hm⟩ := comparable_bound (T := T) hn C L hc hK root K R a b hr he4 hJ hh hside
  rw [e] at hq
  have dg : Disjoint (R.P ∩ I) (R.P \ I) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have du : Disjoint (I \ R.P) (R.P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_right _ (mem_sdiff.mp h).1)
  have dy : Disjoint R.P (R.P ∪ I)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_left _ h)
  have eq : R.Pᶜ = (I \ R.P) ∪ (R.P ∪ I)ᶜ := by
    ext; simp only [mem_compl,mem_union,mem_sdiff]; tauto
  have hcls := classify hn root K R hsub hD hI hs
  have hp := split_descendant (T := T) hn C L hc hK root K R hsub hI
  rcases hq with rfl|rfl
  · have ht := hside.into hx
    rw [pairSum_comm] at ht
    exact oriented (T := T) hn C L hc hK root K R a b hr hne hd hI.1.root ha0 ha1 hs hvw hel hF
      inter_subset_left sdiff_subset dg eq du hcls h4.inside ht.le h4.diagonal h4.off
      h4.forward h4.reverse hm (fun _ h => lesser_charge (T := T) hn C L hc hK root K R a b hvw hv hw ha hb dy hp h)
  · have ht := hside.away hx hr
    rw [e,pairSum_comm] at ht
    rw [union_comm] at eq
    exact oriented (T := T) hn C L hc hK root K R a b hr hne hd hI.1.root ha0 ha1 hs hvw hel hF
      sdiff_subset inter_subset_left dg.symm eq du.symm
      (fun t => by rcases hcls t with g|g|g <;> tauto) h4.outside ht.le h4.off h4.diagonal
      h4.reverse h4.forward hm (fun _ h => lesser_charge (T := T) hn C L hc hK root K R a b hvw hv hw ha hb sdiff_disjoint.symm (fun i j => (hp i j).symm) h)

end Reservations.Laminar.HeadTripod.Witness
