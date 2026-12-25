import Reservations.ActualTable

/-!
# From the slot entries to the certified conditional totals

The negative slot receives the history increment, if any. The positive
slot receives the fixed type-one saving on panel 55 in the table's
mean convention. The units of this file are the integer table units.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 800000

def lookup (xs : List Cell) (k : ℕ) : Cell :=
  if h : ∃ c ∈ xs, c.key = k then h.choose else ⟨k,0,0,[]⟩

theorem lookup_mem {L : ℕ} {T : Data → List Cell} (h : Checked L T) (u : Data)
    {c : Cell} (hc : c ∈ T u) : lookup (T u) c.key = c := by
  have hit : ∃ z ∈ T u, z.key = c.key := ⟨_,hc,rfl⟩
  rw [lookup,dite_eq_left hit]
  exact List.inj_on_of_nodup_map (h.key_uniq u) hit.choose_spec.1 hc hit.choose_spec.2

def extra (xs : List ℕ) (a b : Fin 3) : ℝ := (xs[3*a.val+b.val]?.getD 0 : ℕ)

theorem history_exact (xs : List ℕ) (length : xs = [] ∨ xs.length = 9) :
    padding2 (extra xs) = (historyTotal xs : ℝ) := by
  rcases length with rfl|hh
  · norm_num [padding2,padding,extra,historyTotal]
  rcases xs with _|⟨a,xs⟩
  · simp at hh
  rcases xs with _|⟨b,xs⟩
  · simp at hh
  rcases xs with _|⟨c,xs⟩
  · simp at hh
  rcases xs with _|⟨d,xs⟩
  · simp at hh
  rcases xs with _|⟨e,xs⟩
  · simp at hh
  rcases xs with _|⟨f,xs⟩
  · simp at hh
  rcases xs with _|⟨g,xs⟩
  · simp at hh
  rcases xs with _|⟨h,xs⟩
  · simp at hh
  rcases xs with _|⟨i,xs⟩
  · simp at hh
  simp only [List.length_cons] at hh
  have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
  subst xs
  norm_num [padding2,padding,extra,historyTotal]
  ring

def savings (L i : ℕ) (n r : Bool) (k : ℕ) : ℝ :=
  if L == 100 && i != 0 && k == 55 && n != r then (2*full : Int) else 0

def amount (L i : ℕ) (n r : Bool) (c : Cell) (a b : Fin 3) : ℝ :=
  ((if r then c.right else c.left : Int) : ℝ) +
  (if n == r then extra c.history a b else 0) - savings L i n r c.key/16

theorem history_shape {L i : ℕ} {n : Bool} {c : Cell} (h : validCell L i n c = true) :
    c.history = [] ∨ c.history.length = 9 := by
  unfold validCell at h
  rw [Bool.and_eq_true] at h
  have hh := h.2
  split at hh
  · simp only [Bool.and_eq_true,List.isEmpty_iff] at hh
    exact .inl hh.2
  unfold validActive at hh
  simp only [Bool.and_eq_true] at hh
  have he := hh.1.1.1.1.1.2
  split at he
  · rw [Bool.and_eq_true] at he
    exact .inr (beq_iff_eq.mp he.1)
  · exact .inl (List.isEmpty_iff.mp he)

theorem weighted_exact {L i : ℕ} {n : Bool} {c : Cell} (h : validCell L i n c = true)
    (r : Bool) :
    (Signed.Table.multiplicity L c.key : ℝ) * padding2 (amount L i n r c) =
      (weighted L i n r c : ℝ) := by
  have he := (history_exact c.history (history_shape h)).symm
  have e1 :
      padding2 (amount L i n r c) =
      16 * ((if r then c.right else c.left : Int) : ℝ) +
        (if n == r then padding2 (extra c.history) else 0) -
        savings L i n r c.key := by
    unfold amount
    by_cases eq : n = r <;> cases r <;> simp [padding2,padding,eq] <;> ring
  rw [e1]
  unfold weighted savings
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,
    Int.cast_ofNat,apply_ite (Int.cast : Int → ℝ),Int.cast_zero,he]
  ring

def entryFee (L : Layout) (r : Bool) (o : Readout) :=
  let u := (encode o).1
  amount (number L) (state u) (rightBit u) r (lookup (table L u) o.key)

def costTotal (L : Layout) (r : Bool) (u : Data) :=
  weightedSum (number L) (state u) (rightBit u) r (table L u)

theorem total_exact (L : Layout) (r : Bool) (u : Data) :
    ∑ k ∈ Checked.keys (table L) u, (Signed.Table.multiplicity (number L) k : ℝ) *
        padding2 (entryFee L r (decode ⟨u,k⟩)) =
    (costTotal L r u : ℝ) := by
  rw [Checked.keys,List.sum_toFinset _ ((actual_checked L).key_uniq _),List.map_map]
  unfold costTotal weightedSum
  rw [Int.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have h := (actual_checked L).cells u
  simp only [validPanel,Bool.and_eq_true] at h
  have hv := List.all_eq_true.mp h.1.2 c hc
  simp only [Function.comp_apply,entryFee,decode,encode,lookup_mem (actual_checked L) u hc]
  exact weighted_exact hv r

theorem actual_average (L : Layout) (r : Bool) :
    average L (fun a => padding2 (entryFee L r a)) =
      (∑ u : Data,(costTotal L r u : ℝ)) / (8 * (assignmentCount (number L) : ℝ)) := by
  unfold average
  rw [sum_congr rfl (fun u _ => total_exact L r u)]
end Reservations.Selection
#print axioms Reservations.Selection.actual_average
