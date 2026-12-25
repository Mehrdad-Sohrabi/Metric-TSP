import CloudExteriorLaw
import Deterministic.FiniteLaw

/-! The deterministic output of the binary decision procedure. A
scoring implementation supplies mass and weighted sum for every reverse
prefix. The theorem uses only these two identities. In particular the
initial real bound is never rounded or compared by the program. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure
open MetricTSP (edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2200000
variable {n : ℕ} {α : Type}

theorem initial_bits {s : List Bool} {o : Outcome n} (len : s.length ≤ (queries n).length)
    (mem : o ∈ fibre decision s) :
    s.reverse = (responses o).take s.length := by
  induction s with
  | nil => simp
  | cons b s ih =>
    obtain ⟨old,bit⟩ := mem_filter.mp mem
    have less : s.length < (responses o).length := by rw [responses_length]; exact len
    rw [List.reverse_cons,List.length_cons,List.take_succ_eq_append_getElem less]
    unfold decision at bit
    rw [List.getD_eq_getElem _ _ less] at bit
    rw [ih (Nat.le_of_succ_le len) old,bit]

theorem final_bits {s : List Bool} {o : Outcome n} (len : s.length = (queries n).length)
    (mem : o ∈ fibre decision s) :
    s.reverse = responses o ∧ fibre decision s = {o} := by
  have eq (p : Outcome n) (hp : p ∈ fibre decision s) : s.reverse = responses p := by
    rw [initial_bits len.le hp,len,← responses_length p,List.take_length]
  refine ⟨eq o mem,?_⟩
  ext p
  rw [mem_singleton]
  exact ⟨fun hp => responses_injective n ((eq p hp).symm.trans (eq o mem)), fun h => h.symm ▸ mem⟩

def Measures (F : Score α) (p : α) (m : Outcome n → ℚ) (f : Outcome n → ℝ) : Prop :=
  ∀ s : List Bool, s.length ≤ (queries n).length →
    (F (p,s)).1 = ∑ o ∈ fibre decision s, m o ∧
    ((F (p,s)).2:ℝ) = ∑ o ∈ fibre decision s, (m o:ℝ)*f o

theorem measured_choice {F : Score α} {p : α} {count : α → ℕ}
    (length : count p = (queries n).length)
    {m : Outcome n → ℚ} {f : Outcome n → ℝ} (measured : Measures F p m f)
    (nn : ∀ o, 0 ≤ m o) (total : ∑ o, m o = 1) :
    ∃ o, (run F count p).reverse = responses o ∧ 0 < m o ∧
      f o ≤ ∑ t, (m t:ℝ)*f t := by
  have consistent (s : List Bool) (hs : s.length ≤ (queries n).length) :
      Consistent (F (p,s)) := by
    obtain ⟨w,v⟩ := measured s hs
    refine ⟨(sum_nonneg fun i _ => nn i).trans w.ge,fun h => ?_⟩
    have zero := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp (w.symm.trans h)
    apply Rat.cast_injective (α:=ℝ)
    rw [v,Rat.cast_zero]
    exact sum_eq_zero fun i hi => by simp [zero i hi]
  have splits : Splits F p (count p) := by
    intro s hs _
    rw [length] at hs
    have a : (false::s).length ≤ (queries n).length := hs
    have b : (true::s).length ≤ (queries n).length := hs
    refine ⟨consistent _ a,consistent _ b,Prod.ext ?_ ?_⟩
    · dsimp only
      rw [(measured _ hs.le).1,(measured _ a).1,(measured _ b).1]
      exact Exposure.partition decision s m
    · dsimp only
      apply Rat.cast_injective (α:=ℝ)
      rw [Rat.cast_add,(measured _ hs.le).2,(measured _ a).2,(measured _ b).2]
      rw [show fibre decision (false::s) = (fibre decision s).filter
          (fun o => decision s.length o = false) by rfl,
        show fibre decision (true::s) = (fibre decision s).filter
          (fun o => decision s.length o = true) by rfl,sum_filter,sum_filter,←sum_add_distrib]
      exact sum_congr rfl fun o _ => by cases decision s.length o <;> simp
  have start : Meets (F (p, [])) (F (p, [])).2 := by
    have e : (F (p,[])).1 = 1 := (measured [] (Nat.zero_le _)).1.trans total
    simp [Meets,e]
  obtain ⟨len,pos,bound⟩ := run_spec splits start
  let s := run F count p
  have h : s.length = (queries n).length := len.trans length
  obtain ⟨w,v⟩ := measured s h.le
  have mass : 0 < ∑ i ∈ fibre (@decision n) s, m i := lt_of_lt_of_eq pos w
  obtain ⟨o,ho,positive⟩ : ∃ i ∈ fibre (@decision n) s, 0 < m i := by
    by_contra! hx
    exact mass.not_ge (sum_nonpos hx)
  obtain ⟨out,one⟩ := final_bits h ho
  rw [one,sum_singleton] at w v
  refine ⟨o,out,positive,?_⟩
  have real_bound := (Rat.cast_le (K:=ℝ)).mpr bound
  change ((F (p,s)).2:ℝ) ≤ (((F (p,[])).2 * (F (p,s)).1 : ℚ):ℝ) at real_bound
  rw [Rat.cast_mul,v,w,(measured [] (Nat.zero_le _)).2,mul_comm (m o:ℝ)] at real_bound
  exact le_of_mul_le_mul_right real_bound (Rat.cast_pos.mpr positive)

theorem expose {xs : List ℚ} (hn : 2 ≤ n) (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (find : List (Edge n) → Option (Edge n)) (f : Sample n → RootLabel n → RootLabel n → ℝ)
    {F : Score α} {p : α} {count : α → ℕ} (length : count p = (queries n).length)
    (measured : Measures F p (probability (history find) xs)
      (fun o => f o.1 o.2.1 o.2.2)) :
    ∃ o : Outcome n, (run F count p).reverse = responses o ∧
      0 < probability (history find) xs o ∧
      f o.1 o.2.1 o.2.2 ≤ splitMean hx (fitted hn find) f := by
  rw [← expected]
  exact measured_choice length measured (probability_nn hn hx find) (probability_total hn hx find)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.expose
