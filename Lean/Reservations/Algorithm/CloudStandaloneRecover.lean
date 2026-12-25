import CloudCoverFairTrial
import CloudCoverFairReach
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Decode a printed assignment from its singleton ordinary rows.
All occurrences of the same singleton give the same bit. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option linter.unusedSectionVars false

def recoverMask (p : Book) (z : Bits) : Bits :=
  (p.2.1.1.filter fun a => z.contains a.1 && decide (a.2.1.length = 1)).flatMap fun a => a.2.1

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner} {z : Bits} {y : Mask A}

theorem pivot_active {b c : Fin D.n → Bool}
    (h : ∀ k, D.test k.val ≠ 0 → b k = c k) (j : ℕ) :
    pivot D b j = pivot D c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < D.n
    · by_cases hz : D.test j = 0
      · simp [pivot,hj,hz,ih]
      rw [pivot,pivot,dite_eq_left hj,dite_eq_left hj,h ⟨j,hj⟩ hz,ih]
    simp [pivot,hj,ih]

namespace Reads
variable (h : Reads p D e B edge w r row own)
include h

theorem mem_recoverMask (hz : Encoded D row z y) (k : ℕ) :
    k ∈ recoverMask p z ↔ ∃ i, query D i = [k] ∧ y (D.raw i) = 1 := by
  simp only [recoverMask,List.mem_flatMap,List.mem_filter,Bool.and_eq_true,
    List.contains_iff_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨ha,hz',hl⟩,hk⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (h.rows.mem_iff.mp ha)
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp hl
    rw [hv,List.mem_singleton] at hk
    subst v
    exact ⟨i,(h.form i).symm.trans hv,(hz i).mp hz'⟩
  rintro ⟨i,hi,hy⟩
  have eq := (h.form i).trans hi
  exact ⟨row i,⟨h.rows.mem_iff.mpr (List.mem_map.mpr ⟨i,by simp,rfl⟩),
    (hz i).mpr hy,by simp [eq]⟩,by simp [eq]⟩

variable (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    (units : ∀ k, k < D.n → D.test k ≠ 0 → ∃ i, query D i = [k]) (hz : Encoded D row z y)
include g hb units hz

theorem recoverMask_below {a : A} (ha : D.Below D.n a) : mask D (recoverMask p z) a = y a := by
  obtain ⟨b,rep⟩ := pivot_covers g y D.n le_rfl
  have read (k : Fin D.n) (i : I) (hi : query D i = [k.val]) :
      y (D.raw i) = 1 ↔ b k = true := by
    let W := pack e b (fun _ => false)
    have eq : (fun l : Fin D.n => W.contains l.val) = b :=
      funext (pack_pivot e b _)
    have val := pivot_eval D W (D.raw i) D.n le_rfl
    change pivot D _ _ _ = if hit W (query D i) then 1 else 0 at val
    rw [eq,rep _ (hb i),hi,hit_cons,pack_pivot] at val
    rw [val]
    cases e' : b k <;> simp [show hit W [] = false from rfl]
  have bits (k : Fin D.n) (hk : D.test k.val ≠ 0) : (recoverMask p z).contains k.val = b k := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,h.mem_recoverMask hz]
    constructor
    · rintro ⟨i,hi,hy⟩
      exact (read k i hi).mp hy
    intro yes
    obtain ⟨i,hi⟩ := units _ k.isLt hk
    exact ⟨i,hi,(read k i hi).mpr yes⟩
  rw [mask,pivot_active (b:=fun i => (recoverMask p z).contains i.val) (c:=b) bits,rep a ha]

theorem recoverMask_eq (i : I) : mask D (recoverMask p z) (D.raw i) = y (D.raw i) :=
  h.recoverMask_below g hb units hz (hb i)

theorem recoverMask_mark (j : J) : mask D (recoverMask p z) (D.mark j) = y (D.mark j) :=
  h.recoverMask_below g hb units hz (D.mark_below j)

theorem recoverMask_val (u : I → ℝ) (r' t m' : J → ℝ) :
    D.val u r' t m' (mask D (recoverMask p z)) = D.val u r' t m' y := by
  simp only [System.val,System.evaluation,System.value,h.recoverMask_eq g hb units hz,
    h.recoverMask_mark g hb units hz]

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.recoverMask_val
