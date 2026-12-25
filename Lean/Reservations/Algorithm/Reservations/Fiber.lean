import Reservations.HitTour
import Reservations.Separate
import Reservations.Compete

/-!
# Internal and external data live on different fibers

The region prices and partition widths depend on the induced internal
tree. Every sampled count used to decide singleton status and the parent
cutoff depends on the complementary edge set and the two root choices.
-/
noncomputable section
namespace Reservations.Exterior
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1400000

namespace Exchange
variable {n : ℕ} {x : Vec n} {lam : ℝ}
    {P : Shore n} {K : Finset (Shore n)} {N N' : Shore n → ℕ}

theorem hit_agree (r : Shore n → ℝ) (hn : ∀ U ∈ K, N U = N' U) :
    Single.hit K N r = Single.hit K N' r := by
  have eq : K.filter (fun U => N U = 1) = K.filter (fun U => N' U = 1) :=
    filter_congr fun U hu => by rw [hn U hu]
  rw [Single.hit,Single.hit,eq]

theorem integrated_agree (x : Vec n) (lam : ℝ) (F : Shore n → Finset (Label n))
    (C : Shore n → Finset (Shore n))
    (A B A' B' : Shore n → Shore n → ℝ) (R : Finset (Shore n))
    (ha : A P = A' P) (hb : B P = B' P) (hn : ∀ U ∈ K, N U = N' U) :
    (hierarchyPotential x lam F C A B).integrated R P K N =
      (hierarchyPotential x lam F C A' B').integrated R P K N' := by
  let v := hierarchyPotential x lam F C A B
  let v' := hierarchyPotential x lam F C A' B'
  have hh : v.heights P = v'.heights P := by
    change Potential.levels C A B P = Potential.levels C A' B' P
    simp only [Potential.levels,ha,hb]
  have hw : v.width P = v'.width P := by
    have hw' (S S' : Finset ℝ) (hs : ∀ t ∈ S, 0 < t) (hs' : ∀ t ∈ S', 0 < t)
        (eq : S = S') : (widths_exist S hs).choose = (widths_exist S' hs').choose := by
      subst S'; rfl
    exact hw' _ _ (v.positive P) (v'.positive P) hh
  change v.integrated R P K N = v'.integrated R P K N'
  refine sum_congr hh fun t _ => ?_
  have hrem : v.removal R P t = v'.removal R P t := by
    have h : v.B P = v'.B P := hb
    funext U
    unfold Potential.removal
    rw [h]
    rfl
  have h : v.A P = v'.A P := ha
  rw [hw,hrem,h]
  exact congrArg (_ * ·) (hit_agree _ fun U hu => hn U (mem_filter.mp hu).1)

end Exchange
namespace Trees.RegionList
open Reservations.Exterior.Trees.Count
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {lam : ℝ}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)

theorem core_part (P : Shore n) (T : Sample n) :
    internalEdges (P.image Fin.castSucc) ∩ core T = (insidePart P T.val).map (liftLabel n) := by
  have hmap : internalEdges (P.image Fin.castSucc) = (internalEdges P).map (liftLabel n) := by
    change insideEdges (P.image Fin.castSucc) = (insideEdges P).map (liftLabel n)
    rw [inside_map,map_eq_image]
    rfl
  rw [core,hmap,← map_inter,insidePart_eq_internalEdges_inter (mem_treeFamily.mp T.property).1]

theorem only_inside {S T : Sample n} (hi : insidePart P S.val = insidePart P T.val)
    (δ : ℝ) (N : Shore (n+1) → ℕ) :
    L.integrand S hx hl δ (P.image Fin.castSucc) N =
    L.integrand T hx hl δ (P.image Fin.castSucc) N := by
  let Q := P.image Fin.castSucc
  have eq : internalEdges Q ∩ core S = internalEdges Q ∩ core T := by
    rw [core_part,core_part,hi]
  have hm (U) := scores_agree hx hl c (L.price Q) L.ρ Q U eq
  have ha : L.fullA S hx hl Q = L.fullA T hx hl Q := funext fun U => (hm U).1
  have hb : L.fullB S hx hl Q = L.fullB T hx hl Q := funext fun U => (hm U).2.1
  have hz : L.full9 S Q = L.full9 T Q := funext fun U => (hm U).2.2
  have h1 := integrated_agree (N := N) (N' := N) (K := L.children Q)
    x 0 (mergeLabels D) L.children _ _ _ _ ∅ hz hz (fun _ _ => rfl)
  have h2 := integrated_agree (N := N) (N' := N) (K := L.children Q)
    x lam (mergeLabels D) L.children _ _ _ _ D ha hb (fun _ _ => rfl)
  unfold integrand v7 v9
  rw [h1,h2]

theorem outside_count {S T : Sample n} (hi : outsidePart P S.val = outsidePart P T.val)
    (i j : RootLabel n) {E : Finset (Label (n+1))} (he : E ⊆ cutEdges (P.image Fin.castSucc)) :
    Exchange.count (sampled S i j) E = Exchange.count (sampled T i j) E := by
  have ext (T : Sample n) :
      Exchange.count (T.val.val.map (Sym2.map Fin.castSucc)) E =
      Exchange.count ((outsidePart P T.val).val.map (Sym2.map Fin.castSucc)) E := by
    have hparts : (insidePart P T.val).val + (outsidePart P T.val).val = T.val.val := by
      have hp : (insidePart P T.val).disjUnion (outsidePart P T.val)
          (disjoint_inside_outside P T.val T.val) = T.val := by
        rw [disjUnion_eq_union, union_parts]
      exact congrArg Finset.val hp
    have hz : Exchange.count ((insidePart P T.val).val.map (Sym2.map Fin.castSucc)) E = 0 := by
      apply count_zero
      intro e mem
      obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp mem
      have hin := (mem_insidePart.mp (mem_val.mp hf)).2
      intro h
      obtain ⟨u,_,v,hv,rfl⟩ := mem_cutEdges_iff''.mp ((map_cut_edge P f).mp (he h))
      exact mem_compl.mp hv (hin v (Sym2.mem_mk_right _ _))
    rw [← hparts, Multiset.map_add, count_add,hz,zero_add]
  have add (T : Sample n) :
      sampled T i j = ({i.val} : Edges (n+1)) + {j.val} + T.val.val.map (Sym2.map Fin.castSucc) := by
    rw [sampled,add_assoc,Multiset.singleton_add,Multiset.singleton_add]
  rw [add,add T,count_add,count_add _ (T.val.val.map _),ext S,ext T,hi]

end Trees.RegionList
end Reservations.Exterior
