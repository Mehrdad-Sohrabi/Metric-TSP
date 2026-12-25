import PrimProof
import PrimTime
import MetricTSP.Algorithm.MatchingCorrect
import MetricTSP.Algorithm.MatchingPolyTime
import MetricTSP.Tour.Matching
import MetricTSP.Final.Helpers
import MetricTSP.Final.HelpersPolyTime

/-!
# Minimum metric parity correction with a deterministic machine

An undirected multiset representation preserves parallel edges when a
matching edge repeats a tree edge. For an arbitrary even prescribed set,
the minimum perfect matching solves the metric join problem exactly.

The list decoding argument follows the private filter-map lemma of
MetricTSP.Final.PolyTime. Here decoding is also proved in the reverse
direction, for the new tree algorithm.
-/

namespace Reservations.Parity
open MetricTSP Finset Turing Turing.MultiTapeTM
variable {n : ℕ}

def decode (n : ℕ) (es : Edges) : List (Sym2 (Fin n)) :=
  es.filterMap fun p =>
    if h : p.1 < n ∧ p.2 < n then some s(⟨p.1,h.1⟩,⟨p.2,h.2⟩) else none

lemma decode_map {es : Edges} (h : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    (decode n es).map (Sym2.map Fin.val) = es.map fun e => s(e.1,e.2) := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    simp only [decode, List.filterMap_cons, hp, and_self, ↓reduceDIte, List.map_cons]
    exact congrArg₂ List.cons rfl (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem matchingEdges_of_repr {es : Edges} {F : Prim.Links n}
    (hr : Represents es F.val) (h : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    matchingEdges n es = F := by
  have he : (decode n es : Multiset (Sym2 (Fin n))) = F.val := by
    apply Multiset.map_injective (Sym2.map.injective Fin.val_injective)
    rw [Multiset.map_coe, decode_map h]
    exact hr
  change (decode n es).toFinset = F
  ext e
  rw [List.mem_toFinset, ← Multiset.mem_coe, he, Finset.mem_val]

theorem match_repr {c : Fin n → Fin n → ℕ} {O : Finset (Fin n)}
    (heven : Even O.card) {l : List (Fin n)} (hnd : l.Nodup) (hO : l.toFinset = O) :
    let es := minMatching (instanceList c) (l.map Fin.val)
    Represents es (matchingEdges n es).val := by
  obtain ⟨hvalid,hnodup⟩ := minMatching_pairs_valid c heven hnd hO
  let es := minMatching (instanceList c) (l.map Fin.val)
  have hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n :=
    fun p hp => ⟨(hvalid p hp).1,(hvalid p hp).2.1⟩
  change Represents es (decode n es).toFinset.val
  unfold Represents
  rw [List.toFinset_val, List.Nodup.dedup (show (decode n es).Nodup from hnodup),
    Multiset.map_coe, decode_map hb]

theorem matching_is_join {M : Prim.Links n} {O : Finset (Fin n)}
    (h : IsPerfectMatchingOn O M) : IsOJoin (completeEdges (Fin n)) O M := by
  refine ⟨fun e he => mem_completeEdges.mpr (h.1 e he).1, fun v => ?_⟩
  by_cases hv : v ∈ O
  · rw [h.2 v hv]
    exact iff_of_true odd_one hv
  have he : M.filter (fun e => v ∈ e) = ∅ :=
    filter_eq_empty_iff.mpr fun e hm hin => hv ((h.1 e hm).2 v hin)
  simp [degreeIn,he,hv]

structure Minimum (d : Prim.Cost n) (O : Finset (Fin n)) (es : Edges)
    (M : Prim.Links n) : Prop where
  repr : Represents es M.val
  matching : IsPerfectMatchingOn O M
  join : IsOJoin (completeEdges (Fin n)) O M
  minimal : ∀ J, IsOJoin (completeEdges (Fin n)) O J → ∑ e ∈ M, d e ≤ ∑ e ∈ J, d e

theorem minimum_spec {c : Fin n → Fin n → ℕ} (hc : IsMetric c)
    {O : Finset (Fin n)} (heven : Even O.card) {l : List (Fin n)}
    (hnd : l.Nodup) (hO : l.toFinset = O) :
    let es := minMatching (instanceList c) (l.map Fin.val)
    Minimum (symCost c) O es (matchingEdges n es) := by
  obtain ⟨hm,hcost⟩ := minMatching_spec c heven hnd hO
  refine ⟨match_repr heven hnd hO, hm, matching_is_join hm, ?_⟩
  intro J hJ
  obtain ⟨M',hm',hle⟩ := exists_perfectMatching_le_oJoin (isMetricCost_symCost hc) hJ
  exact hcost.le.trans ((minMatchingCost_le _ hm').trans hle)

def correction (p : List ℕ) (es : Edges) : Edges :=
  minMatching p (oddVerticesList (Prim.cities p) es)

theorem correction_spec {c : Fin n → Fin n → ℕ} (hc : IsMetric c)
    {es : Edges} {F : Prim.Links n} (hr : Represents es F.val)
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) (hF : F ⊆ completeEdges (Fin n)) :
    let ms := correction (instanceList c) es
    Minimum (symCost c) (oddVertices F) ms (matchingEdges n ms) := by
  have hf := matchingEdges_of_repr hr hb
  have hsub : matchingEdges n es ⊆ completeEdges (Fin n) := hf ▸ hF
  obtain ⟨l,hnd,hO,hl⟩ := oddVerticesList_spec hsub
  rw [hf] at hO
  dsimp only [correction]
  rw [Prim.cities_correct, ← hl]
  exact minimum_spec hc (even_card_oddVertices hF) hnd hO

theorem correction_poly :
    ComputableInPolyTime (fun p : List ℕ × Edges => correction p.1 p.2)
      (encPair natEncoding edgesEncoding) edgesEncoding := by
  have hp := ComputableInPolyTime.fst natEncoding edgesEncoding
  have he := ComputableInPolyTime.snd natEncoding edgesEncoding
  have ho := oddVerticesList_polyTime.comp ((Prim.cities_poly.comp hp).prod he)
  exact minMatching_polyTime.comp (hp.prod ho)

end Reservations.Parity
