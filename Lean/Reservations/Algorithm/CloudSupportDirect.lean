import CloudSupportTime
import CloudSupportDot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# A standalone polynomial-time certificate for support spreading

Binary signed integer accumulation with one common denominator handles
arbitrary input fractions, including invalid negative entries. The city
header is clamped to the written table size before any enumeration.
-/
namespace Reservations.Paper.Spread
open Turing Turing.MultiTapeTM ComputableInPolyTime MetricTSP
set_option maxHeartbeats 2100000

def scaledInt (m : ℕ) (q : ℚ) : ℤ := q.num * (↑(m / q.den) : ℤ)

theorem scaledInt_exact {qs : List ℚ} {q : ℚ} (hq : q ∈ qs) :
    (scaledInt (multiplier qs) q : ℚ) = (multiplier qs : ℚ) * q := by
  have hd : q.den ∣ multiplier qs := List.dvd_prod (List.mem_map.mpr ⟨q,hq,rfl⟩)
  have hnum := (div_eq_iff (Nat.cast_ne_zero (R := ℚ) |>.mpr q.den_ne_zero)).mp q.num_div_den
  rw [scaledInt,Int.cast_mul,Int.cast_natCast,hnum,mul_assoc,←Nat.cast_mul,Nat.mul_div_cancel' hd,
      mul_comm]

theorem integer_sum (qs : List ℚ) :
    (((qs.map (scaledInt (multiplier qs))).sum : ℚ) / multiplier qs) = qs.sum := by
  have h (l : List ℚ) (sub : l ⊆ qs) :
      ((l.map (scaledInt (multiplier qs))).sum : ℚ) = (multiplier qs : ℚ)*l.sum := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have ht : l ⊆ qs := fun _ h => sub (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.sum_cons,Int.cast_add,ih ht,List.sum_cons,mul_add,
        scaledInt_exact (sub (List.mem_cons_self ..))]
  rw [h qs (List.Subset.refl _)]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (multiplier_pos qs).ne')

section
attribute [local irreducible] encUnary encNat encRat encIntBin encList encPair

theorem total_poly : ComputableInPolyTime List.sum qsEnc encRat := by
  have hd : ComputableInPolyTime multiplier qsEnc encNat :=
    binary_prod.comp (ComputableInPolyTime.map rat_den)
  have hq := snd encNat encRat
  have hv := binary_div' (fst encNat encRat) (rat_den.comp hq)
  have hu := intBin_mul' (rat_num.comp hq) (intBin_natCast.comp hv)
  have hm := intBin_sum.comp (mapWith hu hd id')
  have hr := rat_div' (rat_intCast.comp hm) (rat_natCast.comp hd)
  exact hr.of_enc_eq fun qs => congrArg encRat (integer_sum qs).symm

theorem width_poly : ComputableInPolyTime width pricesEnc encUnary :=
  binary_min_unary' ((length_list encRat).comp (snd encNat qsEnc)) (fst encNat qsEnc)

theorem cities_poly : ComputableInPolyTime ordered pricesEnc (encList encNat) := by
  have h := (ComputableInPolyTime.map unary_to_binary).comp (range.comp width_poly)
  simp only [Function.comp_def,List.map_id'] at h
  exact h

abbrev cityPairEnc := encPair encUnary encUnary

theorem edgePairs_poly :
    ComputableInPolyTime edgePairs encUnary (encList cityPairEnc) := by
  have hn := fst encUnary encUnary
  have hi := snd encUnary encUnary
  have hl := filterWith (unary_lt' hn hi) hi (range.comp hn)
  have hid : ComputableInPolyTime (fun p : ℕ × ℕ => p) cityPairEnc cityPairEnc := id'
  exact flatMapWith (mapWith hid hi hl) id' range

theorem rowTerm_poly :
    ComputableInPolyTime (fun p : MatrixInput × (ℕ × ℕ) × ℚ => rowTerm p.1 p.2)
      (encPair pricesEnc (encPair cityPairEnc encRat)) encRat := by
  have hm := fst pricesEnc (encPair cityPairEnc encRat)
  have hz := snd pricesEnc (encPair cityPairEnc encRat)
  have hi := unary_to_binary.comp hz.fst'.fst'
  have hj := unary_to_binary.comp hz.fst'.snd'
  have idx := binary_add' (binary_mul.comp (hi.prod hm.fst')) hj
  exact rat_mul' (listGetD_binary 0 hm.snd' idx) hz.snd'

theorem dot_poly : ComputableInPolyTime dot packedEnc encRat := by
  have hm := fst pricesEnc qsEnc
  have he := edgePairs_poly.comp (width_poly.comp hm)
  have hz := (ComputableInPolyTime.zip cityPairEnc encRat).comp
    (he.prod (snd pricesEnc qsEnc))
  exact total_poly.comp (mapWith rowTerm_poly hm hz)

end

theorem direct_preprocessing :
    ComputableInPolyTime (prepare dot) packedEnc packedEnc ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ d : Prices n, Metric d → ∀ a : List ℚ,
      a.length = (edgePairs n).length → IsHeldKarpFeasible (edgeVec n a) →
      0 < TSPGap.lpCost (realCost d) (edgeVec n a) →
      let p := prepare dot (input d,a)
      p.1 = input d ∧ p.2.length = (edgePairs n).length ∧
      IsHeldKarpFeasible (edgeVec n p.2) ∧ (∀ e, ¬ e.IsDiag → 0 < edgeVec n p.2 e) ∧
      0 < TSPGap.lpCost (realCost d) (edgeVec n p.2) ∧
      TSPGap.lpCost (realCost d) (edgeVec n p.2) ≤
        (1+(Manuscript.FullSupport.radius:ℝ))*TSPGap.lpCost (realCost d) (edgeVec n a) := by
  refine ⟨prepare_poly dot_poly,?_⟩
  intro n hn d hd a hl hx hp
  exact ⟨same_matrix _ _,supplied_spec input_cut dot_scores hn hd hl hx hp⟩

theorem direct_machine {next : Packed → List ℕ}
    (time : ComputableInPolyTime next packedEnc (encList encNat))
    (solver : PositiveGuarantee next) :
    ComputableInPolyTime (direct next) packedEnc (encList encNat) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ d : Prices n, Metric d → ∀ a : List ℚ,
      a.length = (edgePairs n).length → IsHeldKarpFeasible (edgeVec n a) →
      Delivers d (edgeVec n a) (direct next (input d,a)) := by
  refine ⟨dispatch_poly dot_poly time cities_poly,?_⟩
  intro n hn d hd a hl hx
  exact direct_delivers solver hn hd hl hx

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.direct_preprocessing
#print axioms Reservations.Paper.Spread.direct_machine
