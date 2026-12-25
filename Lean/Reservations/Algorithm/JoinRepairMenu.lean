import JoinRepairLemma

/-!
# Select the cheapest valid tour of a list of reservation trials

Always include the deterministic Christofides–Serdyukov tour. Each
additional candidate undergoes a permutation check before comparison,
so a malformed trial cannot invalidate the fallback guarantee.
-/

namespace Reservations.Price
open MetricTSP Turing Turing.MultiTapeTM

abbrev Trial := Edges × List Source
abbrev Trials := List Trial
abbrev batchEnc := encList (encPair edgesEncoding (encList sourceEnc))

def accepts (n : ℕ) (t : List ℕ) : Bool := t.insertionSort (· ≤ ·) == List.range n

theorem accepts_iff {n : ℕ} {t : List ℕ} : accepts n t = true ↔ IsTour n t := by
  rw [accepts, beq_iff_eq]
  have hp := List.perm_insertionSort (· ≤ ·) t
  constructor
  · intro h
    rw [h] at hp
    exact hp.symm
  · intro h
    exact (hp.trans h).eq_of_pairwise' (List.pairwise_insertionSort _ _)
      (List.pairwise_lt_range.imp (fun h => le_of_lt h))

def approved (p : MatrixInput × Trials) :=
  (p.2.map (fun t => run (p.1,t))).filter (accepts (Prim.cities (normalize p.1)))

def options (p : MatrixInput × Trials) := Christofides.solve p.1 :: approved p

def select (p : MatrixInput × Trials) := choose (normalize p.1) (options p)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encList encPair

theorem accepts_poly :
    ComputableInPolyTime (fun p : ℕ × List ℕ => accepts p.1 p.2)
      (encPair encUnary natEncoding) encBool := by
  let E := encPair encUnary natEncoding
  let r := fun _ : ℕ × List ℕ => fun i j : ℕ => i ≤ j
  have hc : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × ℕ) × ℕ =>
      decide (r p.1.1 p.1.2 p.2)) (encCapturedComparison E encNat) encBool :=
    binary_le' ((fst (encPair E encNat) encNat).snd') (snd (encPair E encNat) encNat)
  have hs := insertionSortWithInput (r := r) (snd encUnary natEncoding) hc
  exact hs.beq (Join.range_poly.comp (fst encUnary natEncoding))

attribute [local irreducible] run accepts

theorem approved_poly :
    ComputableInPolyTime approved (encPair matrixEncoding batchEnc) toursEncoding := by
  have hp := fst matrixEncoding batchEnc
  have ht := mapWith run_poly hp (snd matrixEncoding batchEnc)
  have hn := Prim.cities_poly.comp (normalize_poly.comp hp)
  exact (filterWith accepts_poly hn ht).of_enc_eq fun p => by
    simp only [Function.comp_apply,approved]

attribute [local irreducible] approved

theorem options_poly :
    ComputableInPolyTime options (encPair matrixEncoding batchEnc) toursEncoding := by
  have hc := Christofides.solve_poly.comp (fst matrixEncoding batchEnc)
  exact (ComputableInPolyTime.cons natEncoding).comp (hc.prod approved_poly)

attribute [local irreducible] options

theorem select_poly :
    ComputableInPolyTime select (encPair matrixEncoding batchEnc) natEncoding :=
  choose_poly.comp ((normalize_poly.comp (fst matrixEncoding batchEnc)).prod options_poly)

end

variable {n : ℕ} {d : Prices n} {ts : Trials}

lemma candidate_valid (hn : 3 ≤ n) (hd : Metric d) {t : List ℕ}
    (ht : t ∈ options (input d,ts)) : IsTour n t := by
  rcases List.mem_cons.mp ht with he | hm
  · rw [he]
    exact (Christofides.solve_spec hd hn).choose
  have ha := (List.mem_filter.mp hm).2
  dsimp only at ha
  rw [normalize_input,Prim.cities_correct] at ha
  exact accepts_iff.mp ha

lemma candidate_mem {t : Trial} (ht : t ∈ ts) (hv : IsTour n (run (input d,t))) :
    run (input d,t) ∈ options (input d,ts) := by
  apply List.mem_cons_of_mem
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩
  dsimp only
  rw [normalize_input, Prim.cities_correct]
  exact accepts_iff.mpr hv

theorem select_spec (hn : 3 ≤ n) (hd : Metric d) (ts : Trials) :
    ∃ ht : IsTour n (select (input d,ts)),
      ∀ t ∈ options (input d,ts), ∀ hv : IsTour n t,
        cycleCost d ht ≤ cycleCost d hv := by
  obtain ⟨hm,hmin⟩ := choose_min (normalize (input d)) (options (input d,ts))
    (List.cons_ne_nil _ _)
  have ht : IsTour n (select (input d,ts)) := candidate_valid hn hd hm
  refine ⟨ht,fun t hmem hv => ?_⟩
  have hle : price (normalize (input d)) (select (input d,ts)) ≤ price (normalize (input d)) t :=
    hmin t hmem
  rw [normalize_input,price_correct (getD_instanceList (intMatrix d)) ht,
    price_correct (getD_instanceList (intMatrix d)) hv] at hle
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hle
  rw [tourCost_scaled hn hd ht,tourCost_scaled hn hd hv] at hcast
  exact le_of_mul_le_mul_left hcast (Nat.cast_pos.mpr (multiplier_pos _))

end Reservations.Price
