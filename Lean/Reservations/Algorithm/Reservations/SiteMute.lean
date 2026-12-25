import Reservations.SiteMaskedPrice
import Reservations.JointSmaller
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Actual diagram with unused outgoing directions erased
The designated heads and diagram are unchanged. A muted tail has
no positive primary coefficient at any threshold.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C
variable (stop : Piece n → Prop)
local notation "𝔹" => Fin (Fintype.card C.Edge + Finset.card (zeroEdges c T))
local notation "σ" => sigmaPos C 𝔼 hc hK root (portionAt (T := T) C 𝔼 hc hK)

def eraseAt (dd : Dir 𝔹) : Prop :=
  let u := paperSide (T:=T) C dd.1 (!dd.2)
  let v := paperSide (T:=T) C dd.1 dd.2
  (u ∈ L.removals ∧ v ∈ L.removals) ∨ muted L root stop u

def muteLift (U : Finset (Cities n)) : Prop :=
  ∃ V, Family.lift V = U ∧ muted L root stop V

def muteUnit (U : Finset (Cities n)) :=
  if muteLift L root stop U then 0 else σ U

theorem mute_lift_eq (V : Piece n) :
    muteLift L root stop (Family.lift V) ↔ muted L root stop V := by
  constructor
  · rintro ⟨U,h,hu⟩
    exact (lift_inj h) ▸ hu
  exact fun h => ⟨V,rfl,h⟩

theorem mute_nn (U : Finset (Cities n)) : 0 ≤ muteUnit C L hc hK (T:=T) root stop U := by
  unfold muteUnit
  split
  · exact le_rfl
  exact sigmaPos_nonneg C 𝔼 hc hK root _ _

theorem mute_le (U : Finset (Cities n)) : muteUnit C L hc hK (T:=T) root stop U ≤ σ U := by
  unfold muteUnit
  split
  · exact sigmaPos_nonneg C 𝔼 hc hK root _ _
  exact le_rfl

local notation "𝚂" => muteUnit C L hc hK (T:=T) root stop
local notation "𝚇" => eraseAt (T:=T) C L root stop
theorem muted_unit {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (U : Finset (Cities n)) :
    tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) hn2 hT hc)
      ((sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase 𝚇) U ≤
      (Column.J:ℝ) * 𝚂 U := by
  unfold tailUnitPos
  refine mul_le_mul_of_nonneg_left ?_ J_nonneg
  refine (Finset.fold_max_le _).mpr ⟨mute_nn C L hc hK root stop U,fun dd hd => ?_⟩
  obtain ⟨_,htail,h,t,hpos⟩ := Finset.mem_filter.mp hd
  rw [withDiagram_tail hn C hc (sitePortion (T := T) C) hn2 hT root] at htail
  have hn' : ¬ eraseAt (T:=T) C L root stop dd := by
    intro hh
    simp [PrimaryFlow.erase,hh] at hpos
  have hm : ¬ muteLift L root stop U := by
    rintro ⟨V,hv,h⟩
    rw [← htail,paperTail] at hv
    exact hn' (Or.inr ((lift_inj hv) ▸ h))
  rw [muteUnit,ite_eq_right hm,← site_sigma C L hc hK root]
  simp only [PrimaryFlow.erase,hn',ite_false] at hpos
  have hpos' : 0 < poolFlow root
      (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root)
      (rootFree (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) root (sitePortion (T := T) C)) dd h t := hpos
  obtain ⟨e,he⟩ := poolFlow_pos' hpos'
  obtain ⟨hp,h0,h1⟩ := rootFree_pos he
  rw [headsWith_side hn C (sitePortion (T := T) C) hT root] at h0 h1
  exact (Finset.le_fold_max _).mpr
    (.inr ⟨dd,Finset.mem_filter.mpr ⟨mem_univ _,htail,h0,h1,e,hp⟩,le_rfl⟩)

theorem muted_need (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) :
    smallerNeedOf hn C L hc hK hn2 hT root K htop hsingle z 𝚇 ≤
      ((sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase 𝚇).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        𝚂 U *
          max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  unfold smallerNeedOf
  rw [withTails_eq hn C hc (sitePortion (T := T) C) hn2 hT root]
  exact need_le_of_unit root z
    (fun U => tailUnitPos_nonneg _ _ U)
    (fun U => muted_unit hn C L hc hK root stop (keep := K) (htop := htop) (hsingle := hsingle)
      hn2 hT U)

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.muted_need
