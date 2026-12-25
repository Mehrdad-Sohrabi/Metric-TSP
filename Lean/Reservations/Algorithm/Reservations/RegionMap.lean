import Reservations.BandMap

noncomputable section
namespace Reservations.Grid
open TSPGap Finset Column
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {U : Finset (Fin n)} {i : ℤ}

theorem shift_ok (d : Bands c x) : d.u ∈ Set.Ioo (1:ℝ) (mu:ℝ) := by
  rw [← Bands.factor]
  exact d.hu

theorem at_price (d : Bands c x) {b : ℝ} (h : d.s i ≤ b) (hi : b < d.s (i+1)) :
    basePrice d.u b = d.s i := by
  have bp := (d.positive i).trans_le h
  have hle := (base_ge_iff d i bp.le).mpr h
  obtain ⟨j,eq,le,_⟩ := predecessor bp (shift_ok d)
  have e : basePrice d.u b = d.s j := by rw [basePrice,eq,Bands.s,Bands.factor,mul_comm]
  have lt : d.s j < d.s (i+1) := (e ▸ (base_bounds (shift_ok d) bp.le).1).trans_lt hi
  exact le_antisymm (e.trans_le (d.monotone (by
    by_contra! h'
    exact lt.not_ge (d.monotone (by omega))))) hle

theorem parent_end (hc : IsMetric c) (hu : U ≠ univ) (h : d.Cell i U)
    (hn : ¬d.Cell (i+1) U) :
    arrival hc d.u U = d.s i := by
  obtain ⟨hm,hb,ha⟩ := (shifted_cell hc d hu).mp h
  have lt : arrival hc d.u U < d.s (i+1) := by
    apply lt_of_not_ge
    intro le
    exact hn ((shifted_cell hc d hu).mpr
      ⟨hm,hb.trans_le (d.monotone (by omega)),le⟩)
  unfold arrival at ha lt ⊢
  split_ifs at ha lt ⊢
  · obtain ⟨h₁,h₂⟩ := bounds hc hm
    have nn := h₁.trans h₂
    exact at_price d ((base_ge_iff _ _ nn).mp ha)
      (lt_of_not_ge fun h => lt.not_ge ((base_ge_iff d _ nn).mpr h))
  · exact ((d.positive i).not_ge ha).elim

theorem child_info (hc : IsMetric c) (P : Bands.Region d) (hu : U ∈ P.children) :
    U ∈ members c ∧ arrival hc d.u U = P.price := by
  obtain ⟨h,sub⟩ := P.mem_children.mp hu
  have ne : U ≠ P.P := fun h' => P.not_lower le_rfl (h' ▸ h)
  have proper : U ≠ univ := fun e => ne (Subset.antisymm sub (by rw [e]; exact subset_univ _))
  refine ⟨((shifted_cell hc d proper).mp h).1,parent_end hc proper h ?_⟩
  intro hn
  obtain ⟨u,hm⟩ := h.nonempty
  exact ne (Subset.antisymm sub (P.upper.mono hn le_rfl (sub hm) hm))

theorem child_exists (hc : IsMetric c) (hm : U ∈ members c) (ha : 0 < arrival hc d.u U) :
    ∃ P : Bands.Region d, U ∈ P.children := by
  have hu := (member_info hm).2
  obtain ⟨nn,le⟩ := bounds hc hm
  have hp : basePrice d.u (start hc U) < basePrice d.u (last c U) := by
    by_contra bad
    simp [arrival,bad] at ha
  have eq : arrival hc d.u U = basePrice d.u (last c U) := by simp [arrival,hp]
  have hh : 0 < last c U :=
    (ha.trans_eq eq).trans_le (base_bounds (shift_ok d) (nn.trans le)).1
  obtain ⟨j,ej,_,_⟩ := predecessor hh (shift_ok d)
  have he : arrival hc d.u U = d.s j := by rw [eq,basePrice,ej,Bands.s,Bands.factor,mul_comm]
  have h : d.Cell j U := by
    refine (shifted_cell hc d hu).mpr ⟨hm,?_,he.ge⟩
    rw [← he,eq]
    simp [birth,hp]
  have hn : ¬d.Cell (j+1) U := by
    intro h'
    have step := ((shifted_cell hc d hu).mp h').2.2
    rw [he,Bands.succ,Bands.factor] at step
    exact (lt_mul_of_one_lt_left (d.positive j) mu_gt).not_ge step
  obtain ⟨v,hv⟩ := h.nonempty
  let C := (edgeGraph (d.F (j+1))).connectedComponentMk v
  have hC : d.Cell (j+1) (compVerts C) := ⟨C,rfl⟩
  have sub := h.mono hC (by omega) hv (mem_compVerts.mpr rfl)
  have strict : U ⊂ compVerts C := ⟨sub,fun le => hn ((Subset.antisymm le sub) ▸ hC)⟩
  let P : Bands.Region d := ⟨j,compVerts C,hC,⟨U,h,strict⟩⟩
  exact ⟨P,P.mem_children.mpr ⟨h,sub⟩⟩

theorem child_unique {P Q : Bands.Region d} (hu : U ∈ P.children) (hv : U ∈ Q.children) :
    P = Q := by
  obtain ⟨a,sa⟩ := P.mem_children.mp hu
  obtain ⟨b,sb⟩ := Q.mem_children.mp hv
  obtain ⟨v,h⟩ := a.nonempty
  have lo : ¬P.level < Q.level := by
    intro lt
    exact P.not_lower le_rfl ((Subset.antisymm sa
      (P.upper.mono b (by omega) (sa h) h)) ▸ a)
  have hi : ¬Q.level < P.level := by
    intro lt
    exact Q.not_lower le_rfl ((Subset.antisymm sb
      (Q.upper.mono a (by omega) (sb h) h)) ▸ b)
  exact Classical.byContradiction fun hne =>
    disjoint_left.mp (Bands.Region.disjoint (by omega) hne) (sa h) (sb h)

theorem region_birth (hc : IsMetric c) (P : Bands.Region d) (h : P.P ≠ univ) :
    P.P ∈ members c ∧ birth hc d.u P.P = P.price := by
  obtain ⟨hm,hb,ha⟩ := (shifted_cell hc d h).mp P.upper
  have le : d.s P.level ≤ birth hc d.u P.P := by
    by_contra! lt
    exact P.not_lower le_rfl ((shifted_cell hc d h).mpr
      ⟨hm,lt,(d.monotone (by omega : P.level ≤ P.level+1)).trans ha⟩)
  refine ⟨hm,?_⟩
  unfold birth at le hb ⊢
  split_ifs at le hb ⊢
  · have h₀ := (bounds hc hm).1
    exact at_price d ((base_ge_iff _ _ h₀).mp le)
      (lt_of_not_ge fun h' => hb.not_ge ((base_ge_iff _ _ h₀).mpr h'))
  · exact ((d.positive P.level).not_ge le).elim

theorem sum_children (hc : IsMetric c) (d : Bands c x) (f : Finset (Fin n) → ℝ) :
    (∑ P : Bands.Region d, ∑ U ∈ P.children, P.price*f U) =
      ∑ U ∈ members c, arrival hc d.u U * f U := by
  let F := fun U => arrival hc d.u U * f U
  let S := (univ : Finset (Bands.Region d)).biUnion Bands.Region.children
  have dis : (↑(univ : Finset (Bands.Region d)) : Set (Bands.Region d)).PairwiseDisjoint
      Bands.Region.children := by
    intro P _ Q _ ne
    exact disjoint_left.mpr fun _ a b => ne (child_unique a b)
  have sub : S ⊆ members c := by
    intro U h
    obtain ⟨P,_,hu⟩ := mem_biUnion.mp h
    exact (child_info hc P hu).1
  have whole : (∑ U ∈ S, F U) = ∑ U ∈ members c, F U := by
    apply sum_subset sub
    intro U hm out
    have h : arrival hc d.u U = 0 := by
      refine le_antisymm (le_of_not_gt fun ha => out ?_) (prices_nn hc (shift_ok d) hm).1
      obtain ⟨P,hu⟩ := child_exists hc hm ha
      exact mem_biUnion.mpr ⟨P,mem_univ _,hu⟩
    simp [F,h]
  change _ = ∑ U ∈ members c, F U
  rw [← whole]; unfold S; rw [sum_biUnion dis]
  refine sum_congr rfl fun P _ => sum_congr rfl fun U hu => ?_
  unfold F
  rw [(child_info hc P hu).2]
end Reservations.Grid
