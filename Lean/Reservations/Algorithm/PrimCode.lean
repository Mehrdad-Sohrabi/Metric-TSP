import Deterministic
import Mathlib.Data.List.Sort

/-!
# Deterministic Prim implementation

The input is a binary integer distance matrix in the encoding of MetricTSP.
The current visited set consists of city zero and the second endpoint of each
chosen edge. The number of iterations and the domain of candidate labels are
capped by the actual length of the input list, including on malformed inputs.
-/

namespace Reservations.Prim
open MetricTSP

abbrev Pair := ℕ × ℕ
def cities (p : List ℕ) : ℕ := min p.length (p.headD 0)
def visited (es : Edges) : List ℕ := 0 :: es.map Prod.snd
def pairs (k : ℕ) : Edges :=
  (List.range k).flatMap (fun i => (List.range k).map fun j => (i,j))
def crosses (es : Edges) (a : Pair) : Bool :=
  (visited es).contains a.1 && !(visited es).contains a.2
def candidates (p : List ℕ) (es : Edges) : Edges :=
  (pairs (cities p)).filter (crosses es)
def pick (p : List ℕ) (es : Edges) : Pair :=
  ((candidates p es).insertionSort (fun a b => lookup p a ≤ lookup p b)).headD (0,0)
def advance (p : List ℕ) (es : Edges) : Edges := pick p es :: es
def tree (p : List ℕ) : Edges :=
  (advance p)^[cities p - 1] []

lemma cities_correct {n : ℕ} (c : Fin n → Fin n → ℕ) : cities (instanceList c) = n := by
  have h := hkNumCities_le_length (instanceList c)
  rw [hkNumCities_instanceList] at h
  exact Nat.min_eq_right h

lemma candidates_iff {p : List ℕ} {es : Edges} {a : Pair} :
    a ∈ candidates p es ↔
      a.1 < cities p ∧ a.2 < cities p ∧ a.1 ∈ visited es ∧ a.2 ∉ visited es := by
  rcases a with ⟨u,v⟩
  simp [candidates, pairs, crosses, List.mem_flatMap, List.mem_map, and_assoc]

lemma pick_min {p : List ℕ} {es : Edges} (hne : candidates p es ≠ []) :
    pick p es ∈ candidates p es ∧
      ∀ a ∈ candidates p es, lookup p (pick p es) ≤ lookup p a := by
  let r := fun a b => lookup p a ≤ lookup p b
  let _ : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans Pair r := ⟨fun _ _ _ => le_trans⟩
  have hp := List.perm_insertionSort r (candidates p es)
  have hs := List.pairwise_insertionSort r (candidates p es)
  change ((candidates p es).insertionSort r).headD (0,0) ∈ candidates p es ∧
    ∀ a ∈ candidates p es,
      lookup p (((candidates p es).insertionSort r).headD (0,0)) ≤ lookup p a
  cases h : (candidates p es).insertionSort r with
  | nil =>
    rw [h] at hp
    exact (hne hp.symm.eq_nil).elim
  | cons x xs =>
    rw [h] at hp hs
    refine ⟨hp.mem_iff.mp (List.mem_cons_self ..), fun a ha => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mpr ha) with rfl | hmem
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 a hmem

lemma pick_bound (p : List ℕ) (es : Edges) :
    (pick p es).1 ≤ cities p ∧ (pick p es).2 ≤ cities p := by
  by_cases h : candidates p es = []
  · simp [pick,h]
  have hx := candidates_iff.mp (pick_min h).1
  exact ⟨hx.1.le, hx.2.1.le⟩

lemma lookup_valid {n : ℕ} (c : Fin n → Fin n → ℕ) (u v : Fin n) :
    lookup (instanceList c) (u.val,v.val) = c u v := getD_instanceList c u v

lemma pick_spec {n : ℕ} (c : Fin n → Fin n → ℕ) (hc : IsMetric c)
    {S : Finset (Fin n)} {es : Edges}
    (hS : ∀ i : Fin n, i.val ∈ visited es ↔ i ∈ S) (hroot : S.Nonempty)
    (hlt : S.card < n) :
    ∃ u ∈ S, ∃ v ∉ S, pick (instanceList c) es = (u.val,v.val) ∧
      ∀ i ∈ S, ∀ j ∉ S, symCost c s(u,v) ≤ symCost c s(i,j) := by
  have hcan (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∉ S) :
      (i.val,j.val) ∈ candidates (instanceList c) es := by
    rw [candidates_iff, cities_correct]
    exact ⟨i.isLt,j.isLt,(hS i).mpr hi, (hS j).not.mpr hj⟩
  obtain ⟨a,ha⟩ := hroot
  obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
    by_contra! h
    have hfull := Finset.eq_univ_of_forall h
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨hm,hmin⟩ := pick_min (List.ne_nil_of_mem (hcan a ha b hb))
  have hpc := candidates_iff.mp hm
  rw [cities_correct] at hpc
  let u : Fin n := ⟨_,hpc.1⟩
  let v : Fin n := ⟨_,hpc.2.1⟩
  have hu := (hS u).mp hpc.2.2.1
  have hv := (hS v).not.mp hpc.2.2.2
  refine ⟨u,hu,v,hv,rfl, fun i hi j hj => ?_⟩
  have hle := hmin _ (hcan i hi j hj)
  change lookup (instanceList c) (u.val,v.val) ≤ _ at hle
  rw [lookup_valid c u v, lookup_valid c i j] at hle
  rw [symCost_mk hc.1 (show u ≠ v from fun h => hv (h ▸ hu)),
      symCost_mk hc.1 (show i ≠ j from fun h => hj (h ▸ hi))]
  exact Nat.cast_le.mpr hle

end Reservations.Prim
