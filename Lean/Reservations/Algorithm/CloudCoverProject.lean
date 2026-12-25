import CloudCoverAllocation

/-! Projecting the geometric columns onto the child networks. The two
routing fields of each wire are a scope tag (0 extra, 1 primary, 2
auxiliary) and the owner identifier. Each child lists its atoms. -/
namespace Reservations.Paper.DirectedLP
open SmallCut

abbrev Child := ℕ × List ℕ
abbrev Layer := ℕ × List Child × List Pair
abbrev Wire := Pair × Pair × Pair
abbrev Plans := List Layer × List Wire × List ℕ
abbrev Query := Plans × List ℚ

def locate (F : Layer) (x : ℕ) : ℕ :=
  ((F.2.1.filter fun c => c.2.contains x).map Prod.fst).getD 0 0

def permitted (F : Layer) (tag : Pair) : Bool :=
  if tag.1 == 0 then true else
    if tag.1 == 1 then !(F.1 == tag.2) else F.1 == tag.2

def project (F : Layer) (e : Wire) : Arc :=
  let head := locate F e.2.2.1
  (e.1.1,if permitted F e.2.1 && !(head == 0)
    then (head,locate F e.2.2.2) else (0,0))

def expand (Q : Plans) : Schedule :=
  ((Q.2.1.map Prod.fst,Q.2.2),Q.1.map fun F =>
    (F.1,F.2.1.map Prod.fst,F.2.2,Q.2.1.map (project F)))

def cover (solve : Solver) (q : Query) := compute solve (expand q.1,q.2)

noncomputable section
open Finset Matrix Cover Multi Classical Wall
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
variable {U P D C : Type} [PartialOrder P] [DecidableEq P] [DecidableEq U]
  [Fintype P] [DecidableEq D] [Fintype D] [Fintype C]
  {V : P → Type} [∀ p, DecidableEq (V p)] [∀ p, Fintype (V p)]
  {graph : ∀ p, V p → V p → Prop}
  {m : ℕ} {u : P → ℕ} {r : ∀ p, V p → ℕ} {v : U → ℕ}
  (H : Hierarchy.Cells U V)

def tag (u : P → ℕ) (parent : D → P) : Scope D P → Pair
  | .extra => (0,0)
  | .primary d => (1,u (parent d))
  | .auxiliary p => (2,u p)

def layer (v : U → ℕ) (u : P → ℕ) (r : ∀ p, V p → ℕ)
    (graph : ∀ p, V p → V p → Prop) (p : P) : Layer :=
  (u p,(univ : Finset (V p)).toList.map fun i =>
     (r p i+1,(H.node (H.child p i)).toList.map v),
   ((univ : Finset (V p × V p)).filter (fun q => graph p q.1 q.2)).toList.map
      (fun q => (r p q.1+1,r p q.2+1)))

def wire (a : C ≃ Fin m) (v : U → ℕ) (u : P → ℕ) (d : D → ℕ)
    (sc : C → Scope D P) (parent : D → P) (edge : C → U × U) (i : C) : Wire :=
  (((a i).val,code d (sc i).direction),tag u parent (sc i),v (edge i).1,v (edge i).2)

def plans (a : C ≃ Fin m) (v : U → ℕ) (u : P → ℕ) (d : D → ℕ) (r : ∀ p, V p → ℕ)
    (graph : ∀ p, V p → V p → Prop)
    (sc : C → Scope D P) (parent : D → P) (edge : C → U × U) : Plans :=
  ((univ : Finset P).toList.map (layer H v u r graph),
   (univ : Finset C).toList.map (wire a v u d sc parent edge),
   (univ : Finset D).toList.map fun i => d i+1)

theorem locate_layer (hv : Function.Injective v) (p : P) (x : U) :
    locate (layer H v u r graph p) (v x) = code (r p) (H.locate p x) := by
  let L := (((layer H v u r graph p).2.1.filter fun c => c.2.contains (v x)).map Prod.fst)
  have mem (k) : k ∈ L ↔ ∃ i, H.locate p x = some i ∧ r p i + 1 = k := by
    simp [L,layer,hv.eq_iff,H.found,and_comm]
  change L.getD 0 0 = _
  cases e : L with
  | nil =>
    cases h : H.locate p x with
    | none => rfl
    | some i =>
      have h' := (mem _).mpr ⟨i,h,rfl⟩
      simp [e] at h'
  | cons k ks =>
    obtain ⟨i,hi,rfl⟩ := (mem k).mp (by simp [e])
    rw [hi]
    rfl

theorem permitted_tag (hu : Function.Injective u) (parent : D → P) (s : Scope D P) (p : P) :
    permitted (layer H v u r graph p) (tag u parent s) = true ↔ s.counts parent p := by
  cases s <;> simp [permitted,tag,layer,hu.eq_iff,Scope.counts]

theorem project_wire (hv : Function.Injective v) (hu : Function.Injective u)
    (a : C ≃ Fin m) (d : D → ℕ) (sc : C → Scope D P) (parent : D → P)
    (edge : C → U × U) (p : P) (i : C) :
    project (layer H v u r graph p) (wire a v u d sc parent edge i) =
      ((a i).val,encodeArc (r p) (H.arcs sc parent edge p i)) := by
  simp only [project,wire,locate_layer H hv,Bool.and_eq_true,permitted_tag H hu,
    Hierarchy.Cells.arcs,Hierarchy.Cells.project]
  by_cases hs : (sc i).counts parent p <;> cases h : H.locate p (edge i).1 <;>
    simp [hs,code,encodeArc]

theorem expand_plans (hv : Function.Injective v) (hu : Function.Injective u)
    (a : C ≃ Fin m) (d : D → ℕ) (r : ∀ p, V p → ℕ) (graph : ∀ p, V p → V p → Prop)
    (sc : C → Scope D P) (parent : D → P) (edge : C → U × U) :
    expand (plans H a v u d r graph sc parent edge) =
      schedule a u d r graph (H.arcs sc parent edge) (fun i => (sc i).direction) := by
  simp only [expand,plans,List.map_map,Function.comp_def,project_wire H hv hu]
  simp only [layer,List.map_map,Function.comp_def,schedule,circuit,wire,agenda,code]
  rfl

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.expand_plans
