import RecursiveTSP.Removals
import TSPGap.SubtreeProbability

/-!
# Counting residual incidences

A high internal label can be counted at both of its children. A label
incident to a removed part can be counted at only one surviving child.
Both assertions are proved by counting the endpoints of unordered edges.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region

open Finset TSPGap Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
variable {U V : Shore n} {S Y : Finset (Shore n)}

def contact (x : Sym2 (Fin n) → ℝ) (U : Shore n) (F : Labels n) : ℝ :=
  ∑ e ∈ F ∩ cutEdges U, x e

theorem contact_nonneg (hx : x ∈ subtourLP n) (U : Shore n) (F : Labels n) :
    0 ≤ contact x U F := sum_nonneg fun e _ => hx.1 e

theorem contact_sum (x : Sym2 (Fin n) → ℝ) (Y : Finset (Shore n)) (F : Labels n) :
    (∑ U ∈ Y, contact x U F) =
      ∑ e ∈ F, ((Y.filter fun U => e ∈ cutEdges U).card : ℝ) * x e := by
  have hh (U : Shore n) :
      contact x U F = ∑ e ∈ F, if e ∈ cutEdges U then x e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter]; rfl
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl (fun e _ => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem one_child (sub : Y ⊆ R.children) (u : Fin n) :
    (Y.filter (fun U => u ∈ U)).card ≤ 1 := by
  refine card_le_one.mpr (fun A ha B hb => ?_)
  obtain ⟨ha',hua⟩ := mem_filter.mp ha
  obtain ⟨hb',hub⟩ := mem_filter.mp hb
  by_contra h
  exact disjoint_left.mp (R.children_disjoint (sub ha') (sub hb') h) hua hub

theorem at_most_two (sub : Y ⊆ R.children) (e : Sym2 (Fin n)) :
    (Y.filter (fun U => e ∈ cutEdges U)).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hs : Y.filter (fun U => s(u,v) ∈ cutEdges U) ⊆
        (Y.filter (fun U => u ∈ U)) ∪ (Y.filter (fun U => v ∈ U)) := by
      intro U h
      obtain ⟨hU,hf⟩ := mem_filter.mp h
      rcases mem_cutEdges_pair.mp hf with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hU,h.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hU,h.1⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add (one_child sub u) (one_child sub v)))

theorem contact_total (hx : x ∈ subtourLP n) (sub : Y ⊆ R.children) (F : Labels n) :
    (∑ U ∈ Y, contact x U F) ≤ 2 * ∑ e ∈ F, x e := by
  rw [contact_sum,mul_sum]
  exact sum_le_sum (fun e _ =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast at_most_two sub e) (hx.1 e))

theorem contact_cut (hx : x ∈ subtourLP n) (sub : Y ⊆ R.children)
    (P : Shore n) (sep : (∀ U ∈ Y, U ⊆ P) ∨ (∀ U ∈ Y, Disjoint U P)) :
    (∑ U ∈ Y, contact x U (cutEdges P)) ≤ cutSum x P := by
  rw [contact_sum,cutSum]
  refine sum_le_sum (fun e he => ?_)
  apply mul_le_of_le_one_left (hx.1 e)
  have aux (u v : Fin n) (hu : u ∈ P) (hv : v ∉ P) :
      (Y.filter (fun U => s(u,v) ∈ cutEdges U)).card ≤ 1 := by
    rcases sep with hs | hs
    · refine le_trans (card_le_card ?_) (one_child sub u)
      intro U h
      obtain ⟨hU,hf⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hU,((mem_cutEdges_pair.mp hf).resolve_right
        (fun h => hv (hs U hU h.1))).1⟩
    · refine le_trans (card_le_card ?_) (one_child sub v)
      intro U h
      obtain ⟨hU,hf⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hU,((mem_cutEdges_pair.mp hf).resolve_left
        (fun h => disjoint_left.mp (hs U hU) h.1 hu)).1⟩
  obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_filter.mp he
  exact_mod_cast aux u v hu (mem_compl.mp hv)

theorem contact_outer (hs : U ⊆ R.P) :
    contact x U (cutEdges R.P) = pairSum x U R.Pᶜ := by
  have hsep : Disjoint U R.Pᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hs h)
  rw [contact, ← sum_betweenEdges x hsep]
  have h : cutEdges R.P ∩ cutEdges U = betweenEdges U R.Pᶜ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      have h1 : u ∈ U → u ∈ R.P := fun h => hs h
      have h2 : v ∈ U → v ∈ R.P := fun h => hs h
      simp only [mem_inter,mem_cutEdges_pair,mem_betweenEdges_pair,mem_compl]
      tauto
  rw [h]

def neighbors (R : Region d) (S : Finset (Shore n)) (U : Shore n) : Labels n :=
  (S.filter (R.graph.Adj U)).biUnion (fun V => betweenEdges U V)

theorem sum_neighbors (hu : U ∈ R.children) (sub : S ⊆ R.children) :
    (∑ e ∈ R.neighbors S U, x e) =
      ∑ V ∈ S.filter (R.graph.Adj U), pairSum x U V := by
  have hsep (V : Shore n) (hv : V ∈ S.filter (R.graph.Adj U)) : Disjoint U V :=
    R.children_disjoint hu (sub (mem_filter.mp hv).1) (mem_filter.mp hv).2.1
  have hd : (↑(S.filter (R.graph.Adj U)) : Set (Shore n)).PairwiseDisjoint
      (fun V => betweenEdges U V) := by
    intro V hv W hw hne
    have h := R.children_disjoint (sub (mem_filter.mp hv).1) (sub (mem_filter.mp hw).1) hne
    refine disjoint_left.mpr (fun e he hf => ?_)
    obtain ⟨_,u,hu',v,hv',rfl⟩ := mem_filter.mp he
    rcases mem_betweenEdges_pair.mp hf with h₁ | h₁
    · exact disjoint_left.mp h hv' h₁.2
    · exact disjoint_left.mp (hsep V hv) h₁.1 hv'
  rw [neighbors,sum_biUnion hd]
  exact sum_congr rfl (fun V hv => sum_betweenEdges x (hsep V hv))

theorem nonneighbor_high {u v : Fin n} (hu : U ∈ R.children) (hv : V ∈ R.children)
    (hne : U ≠ V) (hua : u ∈ U) (hvb : v ∈ V) (h : ¬ R.graph.Adj U V) :
    s(u,v) ∈ R.highLabels := by
  have hne' : u ≠ v := fun he => disjoint_left.mp (R.children_disjoint hu hv hne) (he ▸ hua) hvb
  have hl : s(u,v) ∉ d.F (R.level+1) := fun hl => h
    ⟨hne,⟨_,mem_inter.mpr ⟨mem_betweenEdges_pair.mpr (.inl ⟨hua,hvb⟩),hl⟩⟩⟩
  obtain ⟨hc,hs⟩ := R.mem_children.mp hu
  have hn : s(u,v) ∉ withinCells (d.F R.level) := by
    intro he
    obtain ⟨C,_,hC⟩ := mem_biUnion.mp he
    have hC' : d.Cell R.level (compVerts C) := ⟨C,rfl⟩
    have h' := (mem_insideEdges.mp hC).2
    have hsub := hC'.mono hc le_rfl (h' u (Sym2.mem_mk_left _ _)) hua
    exact disjoint_left.mp (R.children_disjoint hu hv hne)
      (hsub (h' v (Sym2.mem_mk_right _ _))) hvb
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_insideEdges.mpr ⟨mt Sym2.mk_isDiag_iff.mp hne',?_⟩,
    hl⟩,hn⟩
  intro w hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact hs hua
  · exact (R.mem_children.mp hv).2 hvb


theorem contact_as (x : Sym2 (Fin n) → ℝ) (U : Shore n) (F : Labels n) :
    contact x U F = ∑ e ∈ cutEdges U, if e ∈ F then x e else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]; rfl

theorem contact_le (hx : x ∈ subtourLP n) (U : Shore n) (F : Labels n) :
    contact x U F ≤ ∑ e ∈ F, x e :=
  sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => hx.1 e)

section Holes
variable {ι : Type*} {I : Finset ι} {hole : ι → Shore n}

/-- A hole may be an entire removed pair or a single child. -/
structure Cover (R : Region d) (S Y : Finset (Shore n)) (I : Finset ι)
    (hole : ι → Shore n) : Prop where
  live : S ⊆ R.children
  sub : Y ⊆ S
  excluded : ∀ j ∈ I, ∀ U ∈ Y, Disjoint U (hole j)
  cover : ∀ U ∈ Y, ∀ V ∈ R.children, R.graph.Adj U V → V ∉ S → ∃ j ∈ I, V ⊆ hole j

namespace Cover
variable (a : Cover R S Y I hole)
include a

theorem split {e : Sym2 (Fin n)} (hu : U ∈ Y) (he : e ∈ cutEdges U) :
    e ∈ R.neighbors S U ∨ e ∈ cutEdges R.P ∨ e ∈ R.highLabels ∨
      ∃ j ∈ I, e ∈ cutEdges (hole j) := by
  obtain ⟨_, u,hu',v,hv',rfl⟩ := mem_filter.mp he
  have hU := a.live (a.sub hu)
  have hup := (R.mem_children.mp hU).2 hu'
  by_cases h : v ∈ R.P
  · obtain ⟨V,hv,hV⟩ := R.children_cover h
    have hne : U ≠ V := fun h => (mem_compl.mp hv') (h.symm ▸ hV)
    by_cases ha : R.graph.Adj U V
    · by_cases hs : V ∈ S
      · exact .inl (mem_biUnion.mpr ⟨V,mem_filter.mpr ⟨hs,ha⟩,
          mem_betweenEdges_pair.mpr (.inl ⟨hu',hV⟩)⟩)
      obtain ⟨j,hj,hsub⟩ := a.cover U hu V hv ha hs
      exact .inr (.inr (.inr ⟨j,hj,mem_cutEdges_pair.mpr (.inr
        ⟨hsub hV, fun hh => disjoint_left.mp (a.excluded j hj U hu) hu' hh⟩)⟩))
    exact .inr (.inr (.inl (nonneighbor_high hU hv hne hu' hV ha)))
  exact .inr (.inl (mem_cutEdges_pair.mpr (.inl ⟨hup,h⟩)))

theorem local_loss (hx : x ∈ subtourLP n) (hu : U ∈ Y) :
    cutSum x U - (∑ V ∈ S.filter (R.graph.Adj U), pairSum x U V) ≤
      contact x U (cutEdges R.P) + contact x U R.highLabels +
      ∑ j ∈ I, contact x U (cutEdges (hole j)) := by
  rw [← sum_neighbors (a.live (a.sub hu)) a.live, sub_le_iff_le_add']
  refine le_trans ?_ (add_le_add_left (contact_le hx U (R.neighbors S U)) _)
  unfold cutSum
  simp only [contact_as]
  rw [sum_comm (s := I), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum (fun e he => ?_)
  have hn (F : Labels n) : 0 ≤ if e ∈ F then x e else 0 := by
    split; exacts [hx.1 e,le_rfl]
  have hsum : 0 ≤ ∑ j ∈ I, if e ∈ cutEdges (hole j) then x e else 0 :=
    sum_nonneg fun _ _ => hn _
  rcases a.split hu he with he | he | he | ⟨j,hj,he⟩
  · rw [ite_eq_left he]
    linarith only [hsum,hn (cutEdges R.P),hn R.highLabels]
  · rw [ite_eq_left he]
    linarith only [hsum,hn (R.neighbors S U),hn R.highLabels]
  · rw [ite_eq_left he]
    linarith only [hsum,hn (R.neighbors S U),hn (cutEdges R.P)]
  · have hm := single_le_sum (s := I)
      (f := fun j => if e ∈ cutEdges (hole j) then x e else 0) (fun _ _ => hn _) hj
    rw [ite_eq_left he] at hm
    linarith only [hm,hn (R.neighbors S U),hn (cutEdges R.P),hn R.highLabels]

theorem charges (hx : x ∈ subtourLP n) :
    (∑ U ∈ Y, (contact x U R.highLabels + ∑ j ∈ I, contact x U (cutEdges (hole j)))) ≤
      2*R.highMass + ∑ j ∈ I, cutSum x (hole j) := by
  rw [sum_add_distrib, sum_comm (t := I)]
  exact add_le_add (contact_total hx (a.sub.trans a.live) _)
    (sum_le_sum (fun j hj => contact_cut hx (a.sub.trans a.live) _ (.inr (a.excluded j hj))))

theorem missing (hx : x ∈ subtourLP n) :
    (∑ U ∈ Y, (cutSum x U - ∑ V ∈ S.filter (R.graph.Adj U), pairSum x U V)) ≤
      cutSum x R.P + 2*R.highMass + ∑ j ∈ I, cutSum x (hole j) := by
  have hp := contact_cut hx (a.sub.trans a.live) R.P
    (.inl (fun _ hu => (R.mem_children.mp (a.live (a.sub hu))).2))
  have hl := sum_le_sum (fun U hu => a.local_loss hx (U := U) hu)
  have hc := a.charges hx
  simp only [sum_add_distrib] at hc hl
  linarith only [hp,hl,hc]

theorem capped (hx : x ∈ subtourLP n) :
    (∑ U ∈ Y, min (cutSum x U - ∑ V ∈ S.filter (R.graph.Adj U), pairSum x U V) 0.013) ≤
      (∑ U ∈ Y, min (pairSum x U R.Pᶜ) 0.013) + 2*R.highMass + ∑ j ∈ I, cutSum x (hole j) := by
  rw [add_assoc]
  refine le_trans ?_ (add_le_add_right (a.charges hx) _)
  rw [← sum_add_distrib]
  refine sum_le_sum (fun U hu => ?_)
  have h := a.local_loss hx (U := U) hu
  rw [contact_outer (R.mem_children.mp (a.live (a.sub hu))).2] at h
  have h₁ := contact_nonneg hx U R.highLabels
  have h₂ := sum_nonneg (s := I) (f := fun j => contact x U (cutEdges (hole j)))
    (fun _ _ => contact_nonneg hx _ _)
  rw [← min_add_add_right]
  exact le_min ((min_le_left _ _).trans (by linarith only [h]))
    ((min_le_right _ _).trans (by linarith only [h₁,h₂]))

end Cover
end Holes

end RecursiveTSP.Price.Grid.Region
