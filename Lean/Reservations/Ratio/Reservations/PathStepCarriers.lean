import Reservations.PathTouched
import Reservations.PathRealPrincipals

/-!
# Claim (path:token), rank of a restored step on the carriers

There is at most one retained link to each side component, in
addition to the principal link. When the principal unmarked link
joins the pair, both removed ends are carriers. Otherwise the
principal component supplies a further active component.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Schedule Residual Route
set_option maxHeartbeats 3100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {s : Step n}
  {X : Finset (Piece n)} {e : Label n} {E M : Edges n}

structure Pattern (R : d.Region) (s : Step n) (E M : Edges n) where
  out : SideLinks R s
  main : Label n
  member : main ∈ s.principalSet
  marks : M ≤ {main}
  retained : E = out.kept + {main}

namespace SideLinks
variable (v : SideLinks R s) (a : s.Available R)
include a

theorem active_side (hs : CoversEnds R v.kept X) {D} (hd : D ∈ s.sides R) :
    D ∈ hits R s.rest X ∧ (s.ends ∩ X).Nonempty := by
  obtain ⟨U,hu,V,hv,hadj,hl⟩ := v.joins D hd
  have he : v.link D ∈ v.kept := mem_copies.mpr ⟨D,hd,rfl⟩
  have hh := hs.pair (a.sub (ends_sub a hu))
    (a.sub (s.rest_sub (in_rest (side_iff.mp hd).2.1 hv))) hadj.ne he hl
  exact ⟨hit_cluster (side_iff.mp hd).2.1 hv hh.2,⟨U,mem_inter.mpr ⟨hu,hh.1⟩⟩⟩

theorem side_rank (hs : CoversEnds R v.kept X) :
    (hits R s.live X).card + (s.sides R).card ≤ (hits R s.rest X).card + (s.ends ∩ X).card := by
  rcases (s.sides R).eq_empty_or_nonempty with h|⟨D,hd⟩
  · rw [h,card_empty,add_zero]
    exact a.hits_increase X
  have h := a.hits_rank (fun _ h => (v.active_side a hs h).1) (fun _ hd => a.same_origin hd)
  have h₁ := card_pos.mpr (v.active_side a hs hd).2
  omega

theorem main_rank (hm : e ∈ s.principalSet) (hs : CoversEnds R (v.kept+{e}) X) :
    (hits R s.live X).card + ((s.sides R).card+1) ≤
      (hits R s.rest X).card + (s.ends ∩ X).card := by
  have hd : CoversEnds R v.kept X := hs.of_le le_self_add
  have sub : s.sides R ⊆ hits R s.rest X := fun _ h => (v.active_side a hd h).1
  have he : e ∈ v.kept+{e} := Multiset.mem_add.mpr (.inr (by simp))
  rcases mem_union.mp hm with h|h
  · have h₁ := hs.pair (a.sub a.left) (a.sub a.right) a.adj.ne he h
    have h₂ : (s.ends ∩ X).card = 2 := by
      have hx : s.ends ⊆ X := insert_subset h₁.1 (singleton_subset_iff.mpr h₁.2)
      rw [inter_eq_left.mpr hx,ends,card_pair a.adj.ne]
    have hh := a.hits_rank sub (fun _ hd => a.same_origin hd)
    omega
  obtain ⟨V,hv,h⟩ := mem_offers.mp h
  have hn : s.V ≠ V := fun eq => disjoint_left.mp s.disjoint_ends (eq ▸ s.on_right) (a.C_sub hv)
  have h₁ := hs.pair (a.sub a.right) (a.sub (s.rest_sub (a.C_sub hv))) hn he h
  have h₂ := card_pos.mpr (show (s.ends ∩ X).Nonempty from ⟨s.V,mem_inter.mpr ⟨s.on_right,h₁.1⟩⟩)
  have hc := hit_cluster a.principal hv h₁.2
  have hh := a.hits_rank (insert_subset hc sub) (by
    intro D hD
    rcases mem_insert.mp hD with rfl|hd
    · rfl
    exact a.same_origin hd)
  rw [card_insert_of_notMem (show s.C ∉ s.sides R from fun h => (side_iff.mp h).1 rfl)] at hh
  omega

end SideLinks

namespace Pattern
variable (p : Pattern R s E M)
include p

theorem size : E.card = (s.sides R).card + 1 := by
  rw [p.retained]
  simp [SideLinks.kept,copies]

theorem sub : M ≤ E := p.retained.symm ▸ p.marks.trans le_add_self

theorem cases_mark : M = 0 ∨ M = {p.main} := by
  have h := p.marks
  simpa only [Multiset.le_singleton] using h

theorem rank (a : s.Available R) (hs : CoversEnds R (E-M) X) :
    (hits R s.live X).card + (E-M).card ≤ (hits R s.rest X).card + (s.ends ∩ X).card := by
  rcases p.cases_mark with h|h
  · rw [h,tsub_zero] at hs ⊢
    rw [p.retained] at hs
    rw [p.size]
    exact p.out.main_rank a p.member hs
  have eq : E-M = p.out.kept := (congrArg₂ (· - ·) p.retained h).trans (add_tsub_cancel_right _ _)
  rw [eq] at hs ⊢
  rw [show p.out.kept.card = (s.sides R).card by simp [SideLinks.kept,copies]]
  exact p.out.side_rank a hs

end Pattern
end Reservations.Bands.Region.Step
