import Reservations.PrincipalBonus

/-!
# Recognizing the only possible nonprincipal component

All touched components after removal have the same previous component.
The decrease in the cardinality of this image controls the total
number of nonprincipal choices.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Region.Step
set_option maxHeartbeats 1350000

theorem one_collision {V W : Type*} [DecidableEq V] [DecidableEq W]
    {S : Finset V} {f : V → W} {a b c : V}
    (h : S.card ≤ (S.image f).card+1) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (e : a ≠ c) (g : b ≠ c) (e' : f a = f c) (g' : f b = f c) : a = b := by
  by_contra ne
  have aux : c ∈ (S.erase a).erase b := mem_erase.mpr ⟨g.symm,mem_erase.mpr ⟨e.symm,hc⟩⟩
  have sub : S.image f ⊆ ((S.erase a).erase b).image f := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    by_cases h₁ : v = a
    · rw [h₁,e']; exact mem_image_of_mem _ aux
    by_cases h₂ : v = b
    · rw [h₂,g']; exact mem_image_of_mem _ aux
    exact mem_image_of_mem _ (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,hv⟩⟩)
  have h₂ : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm ne,hb⟩
  have hs := (card_le_card sub).trans card_image_le
  have k₁ := card_erase_add_one ha
  have k₂ := card_erase_add_one h₂
  omega

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {i : Fin P.m} {A B : Piece n} {e f : Label n}
    {D E : Finset (Piece n)} {t : ℝ}

namespace Block

theorem as_cluster (k : P.Block i D) (ha : A ∈ D) :
    D = cluster (P.site i).graph (P.step i).rest A := by
  obtain ⟨a,_,rfl⟩ := k
  exact cluster_eq (show A ∈ cluster (P.site i).graph (P.step i).rest a from ha)

theorem mem_clusters (k : P.Block i D) :
    D ∈ clusters (P.site i).graph (P.step i).rest := by
  obtain ⟨a,ha,rfl⟩ := k
  exact mem_image_of_mem _ ha

theorem prior (k : P.Block i D) (ha : A ∈ (P.step i).ends)
    (h : ∃ B ∈ D, (P.site i).graph.Adj A B) :
    previous (P.site i) (P.step i) D = previous (P.site i) (P.step i) (P.step i).C := by
  obtain ⟨B,hb,hb'⟩ := h
  have v : ∃ V ∈ (P.step i).C, (P.site i).graph.Adj A V := by
    rcases mem_insert.mp ha with rfl|ha
    · exact (P.avail i).touchU
    · rw [mem_singleton.mp ha]; exact (P.avail i).touchV
  obtain ⟨V,hv,hv'⟩ := v
  have lb := (P.step i).rest_sub (k.sub hb)
  have lv := (P.step i).rest_sub ((P.avail i).C_sub hv)
  have la := Region.Step.ends_sub (P.avail i) ha
  have a : (Exposure.remaining (P.site i).graph (P.step i).live).Adj A B := ⟨hb',la,lb⟩
  have b : (Exposure.remaining (P.site i).graph (P.step i).live).Adj A V := ⟨hv',la,lv⟩
  rw [k.as_cluster hb,(P.primary i).as_cluster hv,previous_eq (k.sub hb),
    previous_eq ((P.avail i).C_sub hv)]
  exact cluster_eq (mem_cluster.mpr ⟨lv,a.reachable.symm.trans b.reachable⟩)

theorem single_secondary (k : P.Block i D) (l : P.Block i E)
    (h : (P.step i).increase (P.site i) ≤ 1) (kd : D ≠ (P.step i).C) (le : E ≠ (P.step i).C)
    (ha : A ∈ (P.step i).ends) (hb : B ∈ (P.step i).ends)
    (hd : ∃ X ∈ D, (P.site i).graph.Adj A X) (he : ∃ X ∈ E, (P.site i).graph.Adj B X) :
    D = E := by
  apply one_collision _ k.mem_clusters l.mem_clusters (P.primary i).mem_clusters kd le
    (k.prior ha hd) (l.prior hb he)
  rw [(P.avail i).previous_image,(P.avail i).count]
  omega
end Block

end Reservations.Bands.Schedules
