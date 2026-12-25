import JoinSlots

/-! # Correctness of the executable parity projection -/

namespace Reservations.Join
open MetricTSP Finset
variable {n : ℕ}

def label (p : Prim.Pair) := s(p.1,p.2)
def down (n : ℕ) := Sym2.map (fun i : ℕ => i / width n)

lemma edge_pairs_repr (n : ℕ) :
    Represents (edgePairs n) (completeEdges (Fin n)).val := by
  let m := (edgePairs n).length
  let f : Fin m ↪ Sym2 (Fin n) := ⟨edgeOfIdx n,edgeOfIdx_injective n⟩
  have him : completeEdges (Fin n) = univ.map f := by
    ext e
    rw [mem_map]
    exact ⟨fun he => by
      obtain ⟨j,rfl⟩ := exists_edgeOfIdx_eq he
      exact ⟨j,mem_univ _,rfl⟩,
      fun ⟨j,_,hj⟩ => hj ▸ edgeOfIdx_mem_completeEdges n j⟩
  have hfin : (univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
    rw [← List.toFinset_finRange,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange _)]
  unfold Represents
  rw [him, Finset.map_val,hfin,Multiset.map_coe,Multiset.map_coe,List.map_map]
  conv_lhs => rw [← List.map_get_finRange (edgePairs n), List.map_map]
  rfl

lemma filtered_repr {es : Edges} {M : Prim.Links n} (hr : Represents es M.val)
    (p : Prim.Pair → Bool) (q : Sym2 ℕ → Prop) [DecidablePred q]
    (r : Sym2 (Fin n) → Prop) [DecidablePred r]
    (hp : ∀ e, p e = true ↔ q (label e))
    (hq : ∀ e, q (Sym2.map Fin.val e) ↔ r e) :
    Represents (es.filter p) (M.filter r).val := by
  have heq : p = fun e => decide (q (label e)) := by
    funext e
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact hp e
  have h := congrArg (Multiset.filter q) hr
  change Multiset.filter q ((es : Multiset Prim.Pair).map label) =
    Multiset.filter q (M.val.map (Sym2.map Fin.val)) at h
  rw [Multiset.filter_map,Multiset.filter_map,
    Multiset.filter_congr (p := q ∘ Sym2.map Fin.val) (q := r) (fun e _ => hq e)] at h
  unfold Represents
  rw [heq, Finset.filter_val]
  exact h

lemma down_eq (e : Sym2 (Fin (dim n))) :
    down n (Sym2.map Fin.val e) = Sym2.map Fin.val (Sym2.map owner e) := by
  induction e using Sym2.ind with
  | _ i j => rfl

lemma same_iff (n : ℕ) (e f : Prim.Pair) :
    same n e f = true ↔ down n (label f) = label e := by
  simp only [same,project,label,down,Sym2.map_mk,Sym2.eq_iff,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]

def testEdge (n : ℕ) (e : Sym2 ℕ) (f : Prim.Pair) : Bool := decide (down n (label f) = e)

def parity (n : ℕ) (es : Edges) (e : Sym2 ℕ) := Odd (es.filter (testEdge n e)).length

instance parityDecidable (n : ℕ) (es : Edges) : DecidablePred (parity n es) :=
  fun e => inferInstanceAs (Decidable (Odd (es.filter (testEdge n e)).length))

lemma keep_iff (n : ℕ) (es : Edges) (e : Prim.Pair) :
    keep n es e = true ↔ parity n es (label e) := by
  have he : same n e = testEdge n (label e) := by
    funext f
    rw [Bool.eq_iff_iff,same_iff,testEdge,decide_eq_true_eq]
  rw [keep,he,beq_iff_eq,parity,Nat.odd_iff]

lemma parity_iff {es : Edges} {M : Prim.Links (dim n)} (h : Represents es M.val)
    (e : Sym2 (Fin n)) :
    parity n es (Sym2.map Fin.val e) ↔ Odd (count owner M e) := by
  have hr := filtered_repr h (testEdge n (Sym2.map Fin.val e))
    (fun f => down n f = Sym2.map Fin.val e) (fun f => Sym2.map owner f = e)
    (fun f => by rw [testEdge,decide_eq_true_eq]) (fun f => by
      rw [down_eq]
      exact (Sym2.map.injective Fin.val_injective).eq_iff)
  have he := congrArg Multiset.card hr
  rw [Multiset.coe_card,List.length_map,Multiset.card_map] at he
  unfold parity count
  rw [he]
  rfl

theorem compress_repr {es : Edges} {M : Prim.Links (dim n)} (h : Represents es M.val) :
    Represents (compress n es) (contract owner M).val :=
  filtered_repr (edge_pairs_repr n) (keep n es) (parity n es)
    (fun e => Odd (count owner M e)) (keep_iff n es) (parity_iff h)

end Reservations.Join
