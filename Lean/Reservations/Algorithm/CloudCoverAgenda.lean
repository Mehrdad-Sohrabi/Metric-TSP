import CloudCoverSketch

/-! A compact network consists of one list of children, one adjacency
list and one arc projection per parent. The agenda expands each such
entry into all wall/sink choices and allocates disjoint flow addresses. -/
namespace Reservations.Paper.DirectedLP
open SmallCut

abbrev Profile := List ℕ × List Pair × List Arc
abbrev Node := ℕ × Profile
abbrev Schedule := Circuit × List Node
abbrev Key := ℕ × Pair × Pair
abbrev Roster := ℕ × List Key
abbrev Request := Schedule × List ℚ

def keysAt (p : Node) : List Key :=
  (0 :: p.2.1).flatMap fun w => p.2.1.flatMap fun t =>
    p.2.1.flatMap fun i => p.2.1.map fun j => (p.1,(w,t),i,j)

def keys (L : List Node) := L.flatMap keysAt

def position (A : Roster) (k : Key) := A.1 + A.2.idxOf k

def stamp (A : Roster) (p : Node) (w t : ℕ) : Frame :=
  (p.2,w,t,p.2.1.flatMap fun i => p.2.1.map fun j =>
    ((i,j),position A (p.1,(w,t),i,j)))

def roll (A : Roster) (p : Node) : List Frame :=
  (0 :: p.2.1).flatMap fun w => p.2.1.map (stamp A p w)

def prepare (q : Request) : Input :=
  let names := keys q.1.2
  (q.2.length + names.length,(q.1.1,q.1.2.flatMap (roll (q.2.length,names))),q.2)

def compute (solve : Solver) (q : Request) := run solve (prepare q)

noncomputable section
open Finset Matrix Classical Cover Multi
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {P D C : Type} {V : P → Type} [Fintype P] [Fintype C] [Fintype D]
  [DecidableEq D] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {adj : ∀ p, V p → V p → Prop} {arcs : LocalArcs V C} {target : C → Option D}
  {m : ℕ} {a : C ≃ Fin m} {u : P → ℕ} {r : ∀ p, V p → ℕ} {d : D → ℕ}

def parentNode (a : C ≃ Fin m) (u : P → ℕ) (r : ∀ p, V p → ℕ)
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C) (p : P) : Node :=
  (u p, (univ : Finset (V p)).toList.map (fun i => r p i+1),
   ((univ : Finset (V p × V p)).filter (fun q => adj p q.1 q.2)).toList.map
      (fun q => (r p q.1+1,r p q.2+1)),
   (univ : Finset C).toList.map (fun i => ((a i).val, encodeArc (r p) (arcs p i))))

def agenda (a : C ≃ Fin m) (u : P → ℕ) (r : ∀ p, V p → ℕ)
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C) :=
  (univ : Finset P).toList.map (parentNode a u r adj arcs)

def schedule (a : C ≃ Fin m) (u : P → ℕ) (d : D → ℕ) (r : ∀ p, V p → ℕ)
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C) (target : C → Option D) : Schedule :=
  (circuit a d target,agenda a u r adj arcs)

def token (u : P → ℕ) (r : ∀ p, V p → ℕ) (q : Pipe V) : Key :=
  (u q.1,(code (r q.1) q.2.1,r q.1 q.2.2.1+1),r q.1 q.2.2.2.1+1,r q.1 q.2.2.2.2+1)

theorem token_inj (hu : Function.Injective u) (hr : ∀ p, Function.Injective (r p)) :
    Function.Injective (token u r) := by
  rintro ⟨p,w,t,i,j⟩ ⟨p',w',t',i',j'⟩ h
  have eq : p = p' := hu (congrArg Prod.fst h)
  subst p'
  simp [token,(hr p).eq_iff,(code_inj (hr p)).eq_iff] at h
  rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  rfl

theorem keys_count (a : C ≃ Fin m) (u : P → ℕ) (r : ∀ p, V p → ℕ)
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C) :
    (keys (agenda a u r adj arcs)).length = Fintype.card (Pipe V) := by
  simp [keys,agenda,parentNode,keysAt,List.length_flatMap,Finset.sum_map_toList,Pipe,
    Fintype.card_sigma,Fintype.card_prod,add_mul,add_comm]

theorem contains_token (q : Pipe V) :
    token u r q ∈ keys (agenda a u r adj arcs) := by
  rcases q with ⟨p,w,t,i,j⟩
  apply List.mem_flatMap.mpr
  refine ⟨parentNode a u r adj arcs p,List.mem_map.mpr ⟨p,by simp,rfl⟩,?_⟩
  let L := (parentNode a u r adj arcs p).2.1
  have named (x : V p) : r p x+1 ∈ L := List.mem_map.mpr ⟨x,by simp,rfl⟩
  have wall : code (r p) w ∈ 0::L := by
    rcases w with _|v
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (named v)
  exact List.mem_flatMap.mpr ⟨_,wall,List.mem_flatMap.mpr
    ⟨_,named t,List.mem_flatMap.mpr ⟨_,named i,List.mem_map.mpr ⟨_,named j,rfl⟩⟩⟩⟩

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.contains_token
