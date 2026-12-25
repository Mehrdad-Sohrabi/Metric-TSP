import CloudCoverProject
import CloudCoverRoster

/-! Geometric input represented by arbitrary list orders. Only the
actual labels of atoms, incidence of child names, and graph edges
are used. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Cover Multi Classical Wall Hierarchy SmallCut
set_option maxHeartbeats 1750000
set_option maxRecDepth 7800
variable {U P D C : Type} [PartialOrder P] [DecidableEq P] [DecidableEq U]
  [Fintype P] [DecidableEq D] [Fintype D] [Fintype C]
  {V : P → Type} [∀ p, DecidableEq (V p)] [∀ p, Fintype (V p)]
  {graph : ∀ p, V p → V p → Prop}
  {m : ℕ} {u : P → ℕ} {r : ∀ p, V p → ℕ} {v : U → ℕ}
  {H : Cells U V} {F : Layer} {p : P}

structure ReadLayer (H : Cells U V) (v : U → ℕ) (u : P → ℕ) (r : ∀ p, V p → ℕ)
    (graph : ∀ p, V p → V p → Prop) (p : P) (F : Layer) : Prop where
  name : F.1 = u p
  kids : (F.2.1.map Prod.fst).Perm ((univ : Finset (V p)).toList.map fun i => r p i+1)
  atoms : ∀ x k, (∃ c ∈ F.2.1, c.1 = k ∧ v x ∈ c.2) ↔
    ∃ i, x ∈ H.node (H.child p i) ∧ r p i + 1 = k
  edges : ∀ z, z ∈ F.2.2 ↔ ∃ i j, graph p i j ∧ (r p i+1,r p j+1) = z

theorem ReadLayer.lookup (h : ReadLayer H v u r graph p F) (x : U) :
    locate F (v x) = code (r p) (H.locate p x) := by
  let L := ((F.2.1.filter fun c => c.2.contains (v x)).map Prod.fst)
  have mem (k) : k ∈ L ↔ ∃ i, H.locate p x = some i ∧ r p i + 1 = k := by
    rw [show (∃ i, H.locate p x = some i ∧ r p i + 1 = k) ↔
      (∃ i, x ∈ H.node (H.child p i) ∧ r p i + 1 = k) from by simp only [H.found]]
    rw [←h.atoms]
    simp only [L,List.mem_map,List.mem_filter,List.contains_iff_mem]
    exact exists_congr fun c => by tauto
  change L.getD 0 0 = _
  cases e : L with
  | nil =>
    cases z : H.locate p x with
    | none => rfl
    | some i =>
      have h' := (mem _).mpr ⟨i,z,rfl⟩
      simp [e] at h'
  | cons k ks =>
    obtain ⟨i,hi,rfl⟩ := (mem k).mp (by simp [e])
    rw [hi]
    rfl

theorem ReadLayer.arc (h : ReadLayer H v u r graph p F)
    (hv : Function.Injective v) (hu : Function.Injective u)
    (a : C ≃ Fin m) (d : D → ℕ) (sc : C → Scope D P) (parent : D → P)
    (edge : C → U × U) (i : C) :
    project F (wire a v u d sc parent edge i) =
      ((a i).val,encodeArc (r p) (H.arcs sc parent edge p i)) := by
  rw [←project_wire (r:=r) (graph:=graph) H hv hu a d]
  have eq (t : Pair) : permitted F t = permitted (layer H v u r graph p) t := by
    rw [permitted,permitted,h.name];rfl
  simp only [project,wire,h.lookup,locate_layer H hv,eq]

structure ReadPlans (H : Cells U V) (a : C ≃ Fin m) (v : U → ℕ) (u : P → ℕ) (d : D → ℕ)
    (r : ∀ p, V p → ℕ) (graph : ∀ p, V p → V p → Prop)
    (sc : C → Scope D P) (parent : D → P) (edge : C → U × U) (Q : Plans) where
  read : P → Layer
  layers : Q.1.Perm ((univ : Finset P).toList.map read)
  valid : ∀ p, ReadLayer H v u r graph p (read p)
  wires : Q.2.1.Perm ((univ : Finset C).toList.map (wire a v u d sc parent edge))
  directions : Q.2.2.Perm ((univ : Finset D).toList.map fun i => d i+1)

variable {a : C ≃ Fin m} {d : D → ℕ} {sc : C → Scope D P} {parent : D → P}
  {edge : C → U × U} {Q : Plans}

def ReadPlans.compiled (h : ReadPlans H a v u d r graph sc parent edge Q)
    (hv : Function.Injective v) (hu : Function.Injective u) :
    SameSchedule (expand Q) (circuit a d (fun i => (sc i).direction))
      (parentNode a u r graph (H.arcs sc parent edge)) where
  links := by
    apply (h.wires.map Prod.fst).trans
    rw [List.map_map]
    exact List.Perm.refl _
  dirs := h.directions
  read p := ((h.read p).1,(h.read p).2.1.map Prod.fst,(h.read p).2.2,Q.2.1.map (project (h.read p)))
  nodes := by
    apply (h.layers.map _).trans
    rw [List.map_map]
    exact List.Perm.refl _
  same p := by
    refine ⟨(h.valid p).name,(h.valid p).kids,?_,?_⟩
    · intro z
      change z ∈ (h.read p).2.2 ↔ _
      rw [(h.valid p).edges]
      simp [parentNode,Prod.exists]
    · apply (h.wires.map (project (h.read p))).trans
      rw [List.map_map]
      simp only [Function.comp_def,(h.valid p).arc hv hu]
      exact List.Perm.refl _

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.ReadPlans.compiled
