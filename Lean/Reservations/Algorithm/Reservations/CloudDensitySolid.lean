import Reservations.CloudDensityGraphic

/-! # It suffices to check bridgeless subsets

Erasing a bridge strictly increases net pressure. In rank three,
absence of loops and bridges and five or more edges imply the
stronger upper bound on every residual density parameter. -/
noncomputable section
namespace Reservations.Paths.Density
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Graphic Column
set_option maxHeartbeats 2000000
variable {m : ℕ} {H E S : Labels m} {D : Vec m}

def Bridgeless (H S : Labels m) : Prop :=
  ∀ e ∈ S, rank H (S.erase e) = rank H S

def Loopless (H E : Labels m) : Prop :=
  ∀ e ∈ E, 1 ≤ rank H {e}

theorem rank_erase (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    {e} (he : e ∈ E) (hne : rank H (E.erase e) ≠ rank H E) :
    rank H E = rank H (E.erase e) + 1 := by
  obtain ⟨T,h₁,h₂⟩ := relative_pair hf hd (erase_subset e E)
  have h : T ∩ E.erase e = (T ∩ E).erase e := by
    ext; simp [and_left_comm]
  rw [h] at h₁
  by_cases h' : e ∈ T
  · rw [← h₂,← h₁,← Nat.cast_one,← Nat.cast_add,card_erase_add_one (mem_inter.mpr ⟨h',he⟩)]
  rw [erase_eq_of_notMem (fun u => h' (mem_inter.mp u).1)] at h₁
  exact (hne (h₁.symm.trans h₂)).elim

theorem solid_max (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hn : ∀ e ∈ E, 0 ≤ D e) :
    ∃ A ⊆ E, Bridgeless H A ∧ ∀ S ⊆ E, pressure (rank H) D S ≤ pressure (rank H) D A := by
  obtain ⟨A,h,hi⟩ := exists_max_image E.powerset (pressure (rank H) D)
    ⟨E,mem_powerset.mpr Subset.rfl⟩
  have ha := mem_powerset.mp h
  refine ⟨A,ha,?_,fun S hs => hi S (mem_powerset.mpr hs)⟩
  intro e he
  by_contra hne
  have eq := rank_erase ((union_subset_union_right ha).trans hf) (hd.mono_right ha) he hne
  have hle := hi (A.erase e) (mem_powerset.mpr ((erase_subset e A).trans ha))
  have hcard : ((A.erase e).card:ℝ)+1 = A.card := by exact_mod_cast card_erase_add_one he
  have hf' : 0 < (f:ℝ) := by exact_mod_cast Paths.Price.parameters.1
  rw [pressure,pressure,eq,← hcard,← sum_erase_add _ D he] at hle
  linarith only [hle,hf',hn e (ha he)]

theorem rank_three_bounds (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hr : rank H E = 3) (hc : 5 ≤ E.card) (hl : Loopless H E)
    (hb : Bridgeless H E) :
    RankBounds E (rank H) 0 (2/3) := by
  have g := graphic_bounds hf hd
  refine ⟨g.empty,g.floor,?_,g.submod⟩
  intro S hs
  rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
  · rw [h,g.empty,card_empty,Nat.cast_zero,hr]
    have this : (5:ℝ) ≤ (E.card:ℝ) := by exact_mod_cast hc
    linarith only [this]
  have sub := singleton_subset_iff.mpr hv
  obtain ⟨T,h₁,h₂⟩ := relative_pair ((union_subset_union_right hs).trans hf) (hd.mono_right hs) sub
  have low : 1 ≤ rank H S :=
    (hl v (hs hv)).trans (by rw [← h₁,← h₂]; exact Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl sub)))
  by_cases eq : E ⊆ S
  · rw [Subset.antisymm eq hs]
    linarith
  obtain ⟨e,he,hn⟩ := not_subset.mp eq
  have he' : S ⊆ E.erase e := subset_erase.mpr ⟨hs,hn⟩
  have bound := relative_ceiling ((union_subset_union_right (erase_subset e E)).trans hf)
    (hd.mono_right (erase_subset e E)) he'
  have hcard : ((E.erase e).card:ℝ)+1 = E.card := by exact_mod_cast card_erase_add_one he
  rw [hb e he] at bound
  linarith only [bound,hcard,low,hr]

end Reservations.Paths.Density
