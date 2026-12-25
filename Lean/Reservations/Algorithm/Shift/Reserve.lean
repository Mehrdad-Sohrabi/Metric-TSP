import Shift.PlanRows

/-!
# Computing the two-way reservation choices without sorting tied sites

Every round counts crossings of U other than the site's own mate.
When the count is odd, keep the second tree edge. Otherwise keep the
mate. Recompute all choices simultaneously from the previous forest.
Each iteration fixes another suffix of the mathematical site ordering.
-/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands
open RecursiveTSP.Pricing hiding Edges

def outside (r : LabelsRow) (e : Prim.Pair) :=
  cross r.1.2.2.1.1 e && !(Price.uses [r.2.1] e)

def forecast (es : Edges) (r : LabelsRow) :=
  if (es.filter (outside r)).length % 2 = 1 then r.2.1 else r.2.2.1

def project (es bad : Edges) := es.filter (fun e => !(Price.uses bad e))

abbrev PairData := Edges × Table
def pass (p : PairData) (es : Edges) := project p.1 (p.2.map (forecast es))
def current (p : PairData) (k : ℕ) := (pass p)^[k] (project p.1 [])
def reserve (p : PairData) := current p p.1.length

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {es : Edges}
  {T : Prim.Links n} {Q : P.Realized T} {i : Fin P.m} {r : LabelsRow}
  {a : Prim.Pair} {e : Sym2 (Fin n)}

lemma Names.cross (h : Names a e) (U : Node) :
    ShiftMachine.cross U a = true ↔ e ∈ cutEdges (decode n U) := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(a.1,a.2) = s(u.val,v.val) at h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [show a = (u.val,v.val) from Prod.ext h₁ h₂,cross_iff]
    · rw [show a = (v.val,u.val) from Prod.ext h₁ h₂,cross_iff,Sym2.eq_swap]

lemma Names.uses (h : Names a e) (bad : Edges) :
    Price.uses bad a = true ↔ Sym2.map Fin.val e ∈ bad.map Join.label := by
  rw [Price.uses_iff,h]

lemma outside_iff (hr : Actual Q r i) (h : Names a e) :
    outside r a = true ↔ e ∈ cutEdges (Q.plan.U i) ∧ e ≠ Q.plan.a i := by
  have hu : decode n r.1.2.2.1.1 = P.U i := congrArg Region.Step.U hr.1.2
  rw [outside,Bool.and_eq_true,h.cross,hu,Q.left,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    h.uses,List.map_singleton,List.mem_singleton,show Join.label r.2.1 =
      Sym2.map Fin.val (Q.plan.a i) from hr.2.1,(Sym2.map.injective Fin.val_injective).eq_iff]

lemma filter_repr {M : Multiset (Sym2 (Fin n))} (h : Represents es M) (p : Prim.Pair → Bool)
    (q : Sym2 (Fin n) → Prop) [DecidablePred q]
    (he : ∀ a, ∀ e ∈ M, Names a e → (p a = true ↔ q e)) :
    Represents (es.filter p) (M.filter q) := by
  classical
  let test := fun z : Sym2 ℕ => ∃ e, Sym2.map Fin.val e = z ∧ q e
  have hq (e : Sym2 (Fin n)) : test (Sym2.map Fin.val e) ↔ q e := by
    simp only [test,(Sym2.map.injective Fin.val_injective).eq_iff,exists_eq_left]
  have hh := congrArg (Multiset.filter test) h
  change Multiset.filter _ ((es : Multiset Prim.Pair).map Join.label) =
    Multiset.filter _ (M.map (Sym2.map Fin.val)) at hh
  have hp (a : Prim.Pair) (ha : a ∈ (es : Multiset Prim.Pair)) :
      test (Join.label a) ↔ p a = true := by
    have hm : Join.label a ∈ M.map (Sym2.map Fin.val) := by
      rw [← h,Multiset.mem_coe]
      exact List.mem_map.mpr ⟨_,ha,rfl⟩
    obtain ⟨e,he',hname⟩ := Multiset.mem_map.mp hm
    rw [← hname,hq,he _ _ he' hname.symm]
  rw [Multiset.filter_map,Multiset.filter_map,
    Multiset.filter_congr (p := test ∘ Join.label) (q := fun a => p a = true) hp,
    Multiset.filter_congr (p := test ∘ Sym2.map Fin.val) (q := q) (fun e _ => hq e),
    Multiset.filter_coe] at hh
  exact hh

lemma repr_length {M : Multiset (Sym2 (Fin n))} (h : Represents es M) :
    es.length = M.card := by
  have hh := congrArg Multiset.card h
  simpa only [Multiset.coe_card,List.length_map,Multiset.card_map] using hh

end Reservations.ShiftMachine
