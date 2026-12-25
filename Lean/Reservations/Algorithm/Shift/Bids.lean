import Shift.Priority

/-! # Selecting minimum labels in a prescribed set and across two shores -/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset

abbrev Bid := Edges × Node × Node
def permits (p : Bid) (e : Prim.Pair) := Price.uses p.1 e && between p.2.1 p.2.2 e
def bidders (m : MatrixInput) (p : Bid) :=
  (Prim.pairs (Prim.cities (normalize m))).filter (permits p)
def cheapest (m : MatrixInput) (p : Bid) :=
  ((bidders m p).insertionSort (fun a b => value m a ≤ value m b)).headD (0,0)

variable {n : ℕ} {c : Prices n} {M : Prim.Links n} {es : Edges}

def Names (p : Prim.Pair) (e : Sym2 (Fin n)) : Prop :=
  Join.label p = Sym2.map Fin.val e

def NamesSet (es : Edges) (M : Prim.Links n) : Prop :=
  ∀ u v : Fin n, Price.uses es (u.val,v.val) = true ↔ s(u,v) ∈ M

lemma Names.injective {a b : Sym2 (Fin n)} {p : Prim.Pair}
    (ha : Names p a) (hb : Names p b) : a = b :=
  Sym2.map.injective Fin.val_injective (ha.symm.trans hb)

lemma names_tree (h : Represents es M.val) : NamesSet es M := by
  intro u v
  rw [Price.uses_iff]
  change s(u.val,v.val) ∈ es.map (fun p => s(p.1,p.2)) ↔ _
  rw [← Multiset.mem_coe,h,Multiset.mem_map]
  constructor
  · rintro ⟨e,he,hh⟩
    have heq : e = s(u,v) := Sym2.map.injective Fin.val_injective hh
    exact heq ▸ he
  · exact fun h => ⟨s(u,v),h,rfl⟩

lemma names_all (n : ℕ) : NamesSet (n := n) (Prim.pairs n) univ := by
  intro u v
  have h : (u.val,v.val) ∈ Prim.pairs n := all_pairs_iff.mpr ⟨u.isLt,v.isLt⟩
  simp [Price.uses,h]

lemma bidder_iff (h : NamesSet es M) (c : Prices n) (A B : Node) (u v : Fin n) :
    (u.val,v.val) ∈ bidders (input c) (es,A,B) ↔
      s(u,v) ∈ M ∧ s(u,v) ∈ betweenEdges (decode n A) (decode n B) := by
  rw [bidders,normalize_input,Prim.cities_correct,List.mem_filter,all_pairs_iff,
    and_iff_right ⟨u.isLt,v.isLt⟩,permits,Bool.and_eq_true,h,between_iff]

lemma cheapest_min {m : MatrixInput} {p : Bid} (h : bidders m p ≠ []) :
    cheapest m p ∈ bidders m p ∧
      ∀ a ∈ bidders m p, value m (cheapest m p) ≤ value m a := by
  let r := fun a b => value m a ≤ value m b
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans Prim.Pair r := ⟨fun _ _ _ => le_trans⟩
  have hp := List.perm_insertionSort r (bidders m p)
  have hs := List.pairwise_insertionSort r (bidders m p)
  unfold cheapest
  change ((bidders m p).insertionSort r).headD (0,0) ∈ bidders m p ∧
    ∀ a ∈ bidders m p, value m (((bidders m p).insertionSort r).headD (0,0)) ≤ value m a
  cases he : (bidders m p).insertionSort r with
  | nil =>
    rw [he] at hp
    exact (h hp.symm.eq_nil).elim
  | cons z zs =>
    rw [he] at hp hs
    refine ⟨hp.mem_iff.mp (List.mem_cons_self ..),fun a ha => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mpr ha) with rfl|h
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 a h

theorem cheapest_spec (hc : Metric c) (hs : NamesSet es M) (A B : Node)
    (hne : ∃ e ∈ M, e ∈ betweenEdges (decode n A) (decode n B)) :
    ∃ e ∈ M, e ∈ betweenEdges (decode n A) (decode n B) ∧
      Names (cheapest (input c) (es,A,B)) e ∧
      ∀ f ∈ M, f ∈ betweenEdges (decode n A) (decode n B) → realCost c e ≤ realCost c f := by
  have h : bidders (input c) (es,A,B) ≠ [] := by
    obtain ⟨e,he,hm⟩ := hne
    induction e using Sym2.ind with
    | _ u v => exact List.ne_nil_of_mem ((bidder_iff hs c A B u v).mpr ⟨he,hm⟩)
  obtain ⟨hm,hmin⟩ := cheapest_min h
  generalize hp : cheapest (input c) (es,A,B) = p
  obtain ⟨a,b⟩ := p
  rw [hp] at hm hmin
  have hb := (List.mem_filter.mp hm).1
  rw [normalize_input,Prim.cities_correct,all_pairs_iff] at hb
  let u : Fin n := ⟨a,hb.1⟩
  let v : Fin n := ⟨b,hb.2⟩
  obtain ⟨he,he'⟩ := (bidder_iff hs c A B u v).mp hm
  refine ⟨s(u,v),he,he',rfl,?_⟩
  intro f hf hf'
  induction f using Sym2.ind with
  | _ i j =>
    have hl := hmin _ ((bidder_iff hs c A B i j).mpr ⟨hf,hf'⟩)
    change value (input c) (u.val,v.val) ≤ _ at hl
    rw [value_correct hc,value_correct hc] at hl
    exact Rat.cast_le.mpr hl

end Reservations.ShiftMachine
