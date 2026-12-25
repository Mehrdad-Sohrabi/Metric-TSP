import CloudFlexWiringGlobal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Exactly one machine output for each paid edge of a regional tree

The label used by the mathematical adjacency is unordered. The program
keeps the orientation with smaller raw child index first, irrespective
of the order used by the abstract label.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Assembly
open Bands Bands.Region Grid Laminar SmallCut Flex Cable
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800

def increasing (a : Index) := decide (a.1 < a.2)

def records (U : Cells) (a : Index) := (U.getD a.1 [],U.getD a.2 [])

def halfEdges (p : Input) := (connect p).filter increasing

def pairs (p : Input) : Sides := (halfEdges p).map (records p.1.1)

def assemble (V : List Input) := V.flatMap pairs

noncomputable section
open scoped Classical
variable {m : ℕ} {T : Labels m} {σ : Equiv.Perm (Fin m)}

theorem rows_nodup (T : Labels m) : (writeRows T).Nodup := by
  apply List.Nodup.filter
  exact List.nodup_range.product List.nodup_range

theorem rows_bounds {a : Index} (h : a ∈ writeRows T) :
    a.1 < m ∧ a.2 < m := by
  have h' : a ∈ List.range m ×ˢ List.range m := (List.mem_filter.mp h).1
  exact (List.mem_product.mp h').imp List.mem_range.mp List.mem_range.mp

structure Enumerates (L : Rows) (σ : Equiv.Perm (Fin m)) (T : Labels m) : Prop where
  bounds : ∀ e ∈ L, e.1 < m ∧ e.2 < m
  test : ∀ i j : Fin m, (i.val,j.val) ∈ L ↔ s(σ i,σ j) ∈ T ∧ i < j
  clean : L.Nodup

variable {L : Rows} (h : Enumerates L σ T)

def fromPair (e : {a // a ∈ L}) : Fin m × Fin m :=
  (⟨e.val.1,(h.bounds _ e.property).1⟩,⟨e.val.2,(h.bounds _ e.property).2⟩)

theorem fromPair_spec (e : {a // a ∈ L}) :
    s(σ (fromPair h e).1,σ (fromPair h e).2) ∈ T ∧ (fromPair h e).1 < (fromPair h e).2 :=
  (h.test _ _).mp e.property

def toEdge (e : {a // a ∈ L}) : ↥T :=
  ⟨_,(fromPair_spec h e).1⟩

theorem toEdge_inj : Function.Injective (toEdge h) := by
  intro a b he
  have eq : s(σ (fromPair h a).1,σ (fromPair h a).2) =
      s(σ (fromPair h b).1,σ (fromPair h b).2) := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext (congrArg Fin.val (σ.injective h₁))
      (congrArg Fin.val (σ.injective h₂)))
  have ht := (fromPair_spec h a).2
  rw [σ.injective h₁,σ.injective h₂] at ht
  exact (ht.not_ge (fromPair_spec h b).2.le).elim

theorem toEdge_surj (wf : T ⊆ TSPGap.edgeFinset m) : Function.Surjective (toEdge h) := by
  rintro ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨i,rfl⟩ := σ.surjective u
    obtain ⟨j,rfl⟩ := σ.surjective v
    have hn : σ i ≠ σ j := by simpa [TSPGap.edgeFinset] using wf he
    rcases lt_or_gt_of_ne (fun e => hn (congrArg σ e)) with lt|lt
    · exact ⟨⟨_,(h.test i j).mpr ⟨he,lt⟩⟩,rfl⟩
    · have he' : s(σ j,σ i) ∈ T := by rw [Sym2.eq_swap]; exact he
      exact ⟨⟨_,(h.test j i).mpr ⟨he',lt⟩⟩,Subtype.ext Sym2.eq_swap⟩

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {C : ChildTrees d}
  {R : d.Region} {p : Input}

theorem Result.enumerates {T : Labels R.children.card} (h : Result R p T) :
    ∃ σ : Equiv.Perm (Fin R.children.card), Enumerates (halfEdges p) σ T ∧
    ∀ u : Fin R.children.card, members n (p.1.1.getD u.val []) = R.childAt (σ u) := by
  obtain ⟨σ,_,hc,he⟩ := h
  refine ⟨σ,?_,hc⟩
  rw [halfEdges,he]
  refine ⟨fun e h => rows_bounds (List.mem_filter.mp h).1,?_,(rows_nodup _).filter _⟩
  intro i j
  rw [List.mem_filter,write_spec,encoded_edge,increasing,decide_eq_true_eq]
  rfl

theorem Result.pairs_spec (h : Result R p (C.tree R)) :
    ∃ (J : List ↥(C.tree R)) (f : ↥(C.tree R) → Cell × Cell), J.Nodup ∧
      (∀ e, e ∈ J) ∧ pairs p = J.map f ∧
      ∀ e, s(members n (f e).1,members n (f e).2) =
        s((C.adj R e).U,(C.adj R e).V) := by
  obtain ⟨σ,he,hc⟩ := h.enumerates
  let τ := Equiv.ofBijective (toEdge he)
    ⟨toEdge_inj he,toEdge_surj he ((C.forest R).sub.trans R.full_sub)⟩
  let f := fun e => records p.1.1 (τ.symm e).val
  refine ⟨(halfEdges p).attach.map τ,f,he.clean.attach.map τ.injective,?_,?_,?_⟩
  · intro e
    exact List.mem_map.mpr ⟨τ.symm e,List.mem_attach _ _,τ.apply_symm_apply e⟩
  · rw [pairs,List.map_map]
    have eq : f ∘ τ = records p.1.1 ∘ Subtype.val := by
      funext a
      simp [f]
    rw [eq,← List.map_map,List.attach_map_subtype_val]
  · intro e
    obtain ⟨a,rfl⟩ := τ.surjective e
    dsimp only [f]
    rw [τ.symm_apply_apply]
    change s(members n (p.1.1.getD (fromPair he a).1.val []),
      members n (p.1.1.getD (fromPair he a).2.val [])) = _
    rw [hc,hc]
    exact (congrArg (Sym2.map R.childAt) (C.ends_mk R (τ a))).symm

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Result.pairs_spec
