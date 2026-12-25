import RecursiveTSP.ReferencePartners

/-!
# Nesting partner sectors

The components away from f are laminar. Two disjoint components would
give a sector intersection of small LP mass, but both witnesses contain
f and hence force almost one unit of mass in that intersection.
-/
noncomputable section
namespace RecursiveTSP.Retention
open Finset TSPGap
variable {n : ℕ} {A A' L L' D D' S : Shore n} {R : Labels n}
    {f g g' : Sym2 (Fin n)} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n}

theorem BridgePair.laminar (w : BridgePair R f g A L) (v : BridgePair R f g' A L')
    (hR : IsSpanningTree n R) : L ⊆ L' ∨ L' ⊆ L ∨ Disjoint L L' := by
  by_cases hi : g' ∈ internalEdges L
  · have hn : g' ∉ internalEdges Lᶜ := by
      intro h
      induction g' using Sym2.ind with
      | _ a b =>
        exact (mem_compl.mp (mem_internalEdges_pair.mp h).2.1) (mem_internalEdges_pair.mp hi).2.1
    have hd : Disjoint Lᶜ L' := (v.right.whole hR (w.right.flip.connected hR) hn).resolve_left
      (fun h => by
        obtain ⟨a,ha⟩ := w.left.nonempty
        exact disjoint_left.mp v.sep ha (h (mem_compl.mpr (disjoint_left.mp w.sep ha))))
    exact .inr (.inl (fun _ h => by_contra fun hh => disjoint_left.mp hd (mem_compl.mpr hh) h))
  exact (v.right.whole hR (w.right.connected hR) hi).imp_right Or.inr

theorem sector_subset (hl : L ⊆ L') : sector A L' ⊆ sector A L := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  have h := mem_middle.mp hb
  exact mem_betweenEdges_pair.mpr (.inl ⟨ha,mem_middle.mpr ⟨h.1,mt (@hl b) h.2⟩⟩)

theorem sectors_cover (A : Shore n) (hl : Disjoint L L') :
    cutEdges A ⊆ sector A L ∪ sector A L' := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_cutEdges_pair] at he
    have hu : u ∈ L → u ∉ L' := fun h => disjoint_left.mp hl h
    have hv : v ∈ L → v ∉ L' := fun h => disjoint_left.mp hl h
    simp only [sector,mem_union,mem_betweenEdges_pair,mem_middle]
    tauto

theorem interface_sector (hd : Disjoint D L) : interface D A ⊆ sector A L := by
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  exact mem_betweenEdges_pair.mpr (.inr
    ⟨(mem_inter.mp hv).2,mem_middle.mpr ⟨hn,disjoint_left.mp hd hu⟩⟩)

theorem inter_excess (hx : x ∈ subtourLP n) (ha : AvoidsRootEdge r D)
    (hb : AvoidsRootEdge r D') (hn : D.Nonempty) :
    cutSum x (D ∩ D') - 2 ≤ (cutSum x D - 2) + (cutSum x D' - 2) := by
  have h := hx.2.2 (D ∪ D') (hn.mono subset_union_left) (fun he => (ha.union hb).1
    (he.symm ▸ mem_univ _))
  linarith only [h,cutSum_submodular_identity x D D',pairSum_nonneg hx.1 (D \ D') (D' \ D)]

theorem split_of_internal (hf : f ∈ internalEdges D) (hc : f ∈ cutEdges A)
    (ha : AvoidsRootEdge r D) : SplitWitness r A D := by
  induction f using Sym2.ind with
  | _ u v =>
    obtain ⟨_,hu,hv⟩ := mem_internalEdges_pair.mp hf
    rcases mem_cutEdges_pair.mp hc with ⟨ha',hb'⟩ | ⟨hb',ha'⟩
    · exact ⟨⟨v,mem_sdiff.mpr ⟨hv,hb'⟩⟩,⟨u,mem_inter.mpr ⟨hu,ha'⟩⟩,ha⟩
    exact ⟨⟨u,mem_sdiff.mpr ⟨hu,ha'⟩⟩,⟨v,mem_inter.mpr ⟨hv,hb'⟩⟩,ha⟩

/-- Geometric data for one partner g observed from f. -/
structure Facing (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (R : Labels n)
    (f : Sym2 (Fin n)) where
  g : Sym2 (Fin n)
  A : Shore n
  L : Shore n
  D : Shore n
  pair : BridgePair R f g A L
  root : AvoidsRootEdge r D
  contains : f ∈ internalEdges D
  avoids : Disjoint D L
  excess : cutSum x D ≤ 2.017
  mass : ∑ e ∈ sector A L, x e ≤ 1.00875

namespace Facing
variable (w v : Facing x r R f)

def labels := sector w.A w.L

/-- Root membership distinguishes the two possible outer sides of f. -/
def side : Bool := decide (r.u₀ ∈ w.A)

theorem same (hR : IsSpanningTree n R) (h : w.side = v.side) : w.A = v.A := by
  have he := cut_unique hR (w.pair.left.trans v.pair.left.symm)
  refine he.resolve_right fun he => ?_
  by_cases hr : r.u₀ ∈ v.A <;> simp [side,he,hr] at h

theorem overlap (hx : x ∈ subtourLP n) (ha : w.A = v.A) :
    0.983 ≤ ∑ e ∈ w.labels ∩ v.labels, x e := by
  have hi : f ∈ internalEdges (w.D ∩ v.D) := by
    have hw := mem_internalEdges.mp w.contains
    have hv := mem_internalEdges.mp v.contains
    exact mem_internalEdges.mpr ⟨hw.1,fun u hu => mem_inter.mpr ⟨hw.2 _ hu,hv.2 _ hu⟩⟩
  have hs := split_of_internal hi w.pair.left.crossing (w.root.mono inter_subset_left)
  have hb := inter_excess hx w.root v.root (hs.nonempty.mono inter_subset_left)
  have hsub : interface (w.D ∩ v.D) w.A ⊆ w.labels ∩ v.labels := by
    apply subset_inter
    · exact interface_sector (w.avoids.mono_left inter_subset_left)
    rw [ha]
    exact interface_sector (v.avoids.mono_left inter_subset_right)
  refine (le_trans ?_ (hs.interface_mass hx)).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e))
  linarith only [hb,w.excess,v.excess]

theorem comparable (hx : x ∈ subtourLP n) (hR : IsSpanningTree n R)
    (h : w.side = v.side) : w.L ⊆ v.L ∨ v.L ⊆ w.L := by
  have ha := w.same v hR h
  have hv : BridgePair R f v.g w.A v.L := ha.symm ▸ v.pair
  rcases w.pair.laminar hv hR with hl | hl | hd
  · exact Or.inl hl
  · exact Or.inr hl
  have hsub : cutEdges w.A ⊆ w.labels ∪ v.labels := by
    unfold labels
    rw [← ha]
    exact sectors_cover _ hd
  have ht := hx.2.2 w.A w.pair.left.nonempty (fun he => by
    obtain ⟨u,hu⟩ := w.pair.left.flip.nonempty
    exact mem_compl.mp hu (he.symm ▸ mem_univ _))
  have hu := ht.trans (sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.1 e))
  have hi := w.overlap v hx ha
  have hw : (∑ e ∈ w.labels, x e) ≤ 1.00875 := w.mass
  have hv' : (∑ e ∈ v.labels, x e) ≤ 1.00875 := v.mass
  exfalso
  have hsum : (∑ e ∈ w.labels ∪ v.labels, x e) + (∑ e ∈ w.labels ∩ v.labels, x e) =
      (∑ e ∈ w.labels, x e) + (∑ e ∈ v.labels, x e) := sum_union_inter
  linarith only [hu,hi,hw,hv',hsum]

theorem nested (hx : x ∈ subtourLP n) (hR : IsSpanningTree n R)
    (h : w.side = v.side) : w.labels ⊆ v.labels ∨ v.labels ⊆ w.labels := by
  unfold labels
  rw [w.same v hR h]
  exact (w.comparable v hx hR h).symm.imp sector_subset sector_subset

/-- The subfamily of sectors on one side is a chain, for any criterion
fixed before seeing the actual tree. -/
def chain (hx : x ∈ subtourLP n) (hR : IsSpanningTree n R) (s : Bool)
    (P : Facing x r R f → Prop) : PartnerChain n := by
  classical
  let C := univ.filter fun F : Labels n => ∃ w, P w ∧ w.side = s ∧ w.labels = F
  refine ⟨C,?_⟩
  intro F hF G hG
  obtain ⟨w,_,hw,rfl⟩ := (mem_filter.mp hF).2
  obtain ⟨v,_,hv,rfl⟩ := (mem_filter.mp hG).2
  exact w.nested v hx hR (hw.trans hv.symm)

theorem mem_chain (hx : x ∈ subtourLP n) (hR : IsSpanningTree n R)
    {s : Bool} {P : Facing x r R f → Prop} {F : Labels n} :
    F ∈ (chain hx hR s P).sets ↔ ∃ w, P w ∧ w.side = s ∧ w.labels = F := by
  classical
  simp [chain]

end Facing
end RecursiveTSP.Retention
