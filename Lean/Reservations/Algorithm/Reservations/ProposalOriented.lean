import Reservations.ProposalAccounting
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The ancestor estimate in either orientation
Here every ancestor in the proposed list has excess at most 0.24.
The crossing-child contradiction needs only the two ordinary pole
deficits in this interval.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open HeadTripod.Witness (cross_bound left_mono)
open scoped Classical
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {root : Fin n}
    {v w : Fin R.children.card} {D I : Piece n}

theorem classify_child (hD : D ∈ d.nodes) (hd : D ⊂ R.P)
    (hi : ∀ A ∈ d.nodes, Disjoint A D → A ⊆ I ∨ A ⊆ (D ∪ I)ᶜ) (t : Fin R.children.card) :
    R.kid t ⊆ R.P ∩ I ∨ R.kid t ⊆ R.P \ I ∨
      (D ⊆ R.kid t ∧ (R.kid t ∩ I).Nonempty) := by
  have ht := R.kid_mem t
  have hsub := (R.mem_children.mp ht).2
  rcases below_child R ht hD hd with h|h
  · by_cases h' : (R.kid t ∩ I).Nonempty
    · exact .inr (.inr ⟨h,h'⟩)
    exact .inr (.inl fun v hv => mem_sdiff.mpr ⟨hsub hv,fun hu =>
      h' ⟨v,mem_inter.mpr ⟨hv,hu⟩⟩⟩)
  rcases hi _ (node_child R ht) h.symm with u|u
  · exact Or.inl fun _ v => mem_inter.mpr ⟨hsub v,u v⟩
  exact Or.inr (Or.inl fun _ v => mem_sdiff.mpr ⟨hsub v,fun q =>
    mem_compl.mp (u v) (mem_union_right _ q)⟩)

theorem small_oriented (hx : x ∈ subtourLP n) (hr : root ∉ R.P)
    (hD : D.Nonempty) (hd : D ⊆ R.P \ I) (hi : root ∉ I)
    (ha0 : 0 ≤ cutSum x I - 2) (ha1 : cutSum x I - 2 ≤ 0.24)
    (hs : (R.P ∩ I).Nonempty) (hvw : v ≠ w)
    {f m : ℝ}
    (hprice : HeadPole.unused (R.outer (R.kid v)) + HeadPole.unused (R.outer (R.kid w)) +
      1.5*(cutSum x R.P-2) < f)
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
  have notS (t) (ht : t = v ∨ t = w) (h : R.kid t ⊆ S) : False := by
    have h1 := hless t ht
    have h2 := left_mono hx h Y
    rcases max_choice ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1) with h4|h4 <;>
      linarith only [hm,h4,h1,h2,hprice,hnv,hnw,hu,hk,hdq,hc2,hn0]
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

    have pay : 1 - R.outer (R.kid u) + 1.5*(cutSum x R.P-2) < f := by
      have htop : 1 - R.outer (R.kid u) ≤ HeadPole.unused (R.outer (R.kid u)) := le_max_right _ _
      rcases horder with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith only [htop,hnv,hnw,hprice]
    have h1 := hless t (horder.imp And.left And.left)
    rcases max_choice ((cutSum x R.P - 2)/2) (pairSum x R.P Q - 1) with h4|h4 <;>
      linarith only [h4,hm,h1,pay,heq,hbound,huq,hu',hk',sum,hc2]
  rcases hv with hv|hv <;> rcases hw with hw|hw
  · have off : 1.5 + (cutSum x R.P-2) < R.outer (R.kid v) + R.outer (R.kid w) := by
      have a : 1 - R.outer (R.kid v) ≤ HeadPole.unused (R.outer (R.kid v)) := le_max_right _ _
      have b : 1 - R.outer (R.kid w) ≤ HeadPole.unused (R.outer (R.kid w)) := le_max_right _ _
      linarith only [a,b,hF,hprice]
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
#print axioms Reservations.Laminar.HeadSite.Access.small_oriented
