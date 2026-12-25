import CloudCoverProgram

/-! Raw transportation data. Vertex names are positive integers.
Zero denotes the external source or an absent wall. Each frame
contains the ordered children, the adjacency pairs, the columns
(projected head and tail), wall, sink, and the coordinate table. -/
namespace Reservations.Paper.DirectedLP

abbrev Pair := ℕ × ℕ
abbrev Arc := ℕ × Pair
abbrev Entry := Pair × ℕ
abbrev Frame := (List ℕ × List Pair × List Arc) × ℕ × ℕ × List Entry
abbrev Circuit := List Pair × List ℕ
abbrev Sketch := Circuit × List Frame

def initial (c : Circuit) : List Sparse :=
  c.1.map (fun e => ([],[e.1],0)) ++
  c.2.map (fun d => ([],c.1.flatMap (fun e => if e.2 == d then [e.1] else []),-1))

def findSlot (F : Frame) (i j : ℕ) : ℕ :=
  ((F.2.2.2.filter (fun p => p.1 == (i,j))).map Prod.snd).getD 0 0

def line (F : Frame) (i : ℕ) := F.1.1.map (findSlot F i)
def column (F : Frame) (j : ℕ) := F.1.1.map (fun i => findSlot F i j)
def entire (F : Frame) := F.1.1.flatMap (line F)

def b (F : Frame) : ℤ := if F.2.1 == 0 then 2 else 1

def volume (F : Frame) : ℤ := (F.1.1.length:ℤ) * b F + b F

def cap (F : Frame) (i j : ℕ) : ℤ :=
  (if F.1.2.1.contains (j,i) && !(i == F.2.1) then b F else 0) +
  if i == j then 2 * b F else 0

def cell (F : Frame) (i j : ℕ) : List Sparse :=
  [([],[findSlot F i j],0),
    ([findSlot F i j],
      F.1.2.2.flatMap (fun e => if e.2 == (j,i) && !(i == F.2.1) then [e.1] else []),
      cap F i j)]

def source (F : Frame) (i : ℕ) : Sparse :=
  (line F i,
   F.1.2.2.flatMap (fun e => if e.2 == (i,0) then [e.1] else []),
   b F + if i == F.2.1 then b F else 0)

def sink (F : Frame) (j : ℕ) : Sparse :=
  (column F j,[],b F + if F.2.2.1 == j then b F else 0)

def frame (F : Frame) : List Sparse :=
  F.1.1.flatMap (fun i => F.1.1.flatMap (cell F i)) ++
  F.1.1.map (source F) ++ F.1.1.map (sink F) ++
  [(entire F,[],volume F),([],entire F,-volume F)]

def build (p : Sketch) : List Sparse := initial p.1 ++ p.2.flatMap frame

noncomputable section
open Finset Matrix Cover Multi Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

variable {V D C : Type} [Fintype C] [Fintype V] [Fintype D] [DecidableEq V]
  [DecidableEq D] {n : ℕ} {r : V → ℕ}

def code {α : Type} (f : α → ℕ) (o : Option α) : ℕ :=
  match o with
    | some x => f x + 1
    | none => 0

theorem code_inj {α : Type} {f : α → ℕ} (hf : Function.Injective f) :
    Function.Injective (code f) := by
  rintro (_|x) (_|y) h <;> simp [code,hf.eq_iff] at h ⊢ <;> exact h

def circuit (a : C → Fin n) (d : D → ℕ) (target : C → Option D) : Circuit :=
  ((univ : Finset C).toList.map (fun i => ((a i).val,code d (target i))),
   (univ : Finset D).toList.map (fun i => code d (some i)))

theorem initial_circuit (a : C → Fin n) {d : D → ℕ} (hd : Function.Injective d)
    (target : C → Option D) :
    initial (circuit a d target) = directRows a target := by
  simp only [initial,circuit,directRows,List.map_map,List.flatMap_map,Function.comp_def,
    beq_iff_eq,(code_inj hd).eq_iff,selected]

def encodeArc (r : V → ℕ) (e : Option (V × Option V)) : Pair :=
  match e with
  | none => (0,0)
  | some (i,j) => (r i + 1, code r j)

def board (r : V → ℕ) (adj : V → V → Prop) (arcs : C → Option (V × Option V))
    (a : C → Fin n) (w : Option V) (t : V) (z : V → V → Fin n) : Frame :=
  (((univ : Finset V).toList.map (fun i => r i+1),
    ((univ : Finset (V × V)).filter (fun p => adj p.1 p.2)).toList.map
      (fun p => (r p.1+1,r p.2+1)),
    (univ : Finset C).toList.map (fun i => ((a i).val, encodeArc r (arcs i)))),
   code r w,r t+1,
   (univ : Finset (V × V)).toList.map (fun p => ((r p.1+1,r p.2+1),(z p.1 p.2).val)))

variable (adj : V → V → Prop) (arcs : C → Option (V × Option V)) (a : C → Fin n)
    (w : Option V) (t : V) (z : V → V → Fin n)

omit [DecidableEq V] in
theorem findSlot_board (hr : Function.Injective r) (i j : V) :
    findSlot (board r adj arcs a w t z) (r i+1) (r j+1) = (z i j).val := by
  let A := (univ : Finset (V × V)).toList.map
    (fun p => ((r p.1+1,r p.2+1),(z p.1 p.2).val))
  let L := (A.filter (fun p => p.1 == (r i+1,r j+1))).map Prod.snd
  have mem (k : ℕ) : k ∈ L ↔ (z i j).val = k := by
    simp [L,A,hr.eq_iff,Prod.exists]
  change L.getD 0 0 = _
  cases h : L with
  | nil =>
    have hh := (mem _).mpr rfl
    simp [h] at hh
  | cons k ks => exact ((mem k).mp (by simp [h])).symm

omit [DecidableEq V] in
theorem adj_board (hr : Function.Injective r) (i j : V) :
    (r i+1,r j+1) ∈ (board r adj arcs a w t z).1.2.1 ↔ adj i j := by
  simp [board,hr.eq_iff,Prod.exists]

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.findSlot_board
