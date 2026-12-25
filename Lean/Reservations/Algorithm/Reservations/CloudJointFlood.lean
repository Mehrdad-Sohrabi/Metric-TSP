import Reservations.CloudJointScan
import Mathlib.Data.Nat.Pairing

/-! # A finite connectivity oracle and deterministic label numbers

Each flood uses exactly m rounds over at most m vertices and their
possible neighbors. The tie index is an injective integer below m². -/
namespace Reservations.Paths.Graphic.Scan
open TSPGap Finset RecursiveTSP RecursiveTSP.Price SimpleGraph Search
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {m : ℕ} (A : Labels m) (x : Fin m)

def grow (S : Finset (Fin m)) :=
  S ∪ S.biUnion (fun u => univ.filter fun v => s(u,v) ∈ A)

def flood : ℕ → Finset (Fin m)
  | 0 => {x}
  | t+1 => grow A (flood t)

theorem grow_iff (S : Finset (Fin m)) (v : Fin m) :
    v ∈ grow A S ↔ v ∈ S ∨ ∃ u ∈ S, s(u,v) ∈ A := by
  simp only [grow,mem_union,mem_biUnion,mem_filter,mem_univ,true_and]

theorem source (t : ℕ) : x ∈ flood A x t := by
  induction t with
  | zero => exact mem_singleton_self _
  | succ t ih => exact (grow_iff A _ _).mpr (.inl ih)

theorem reached (t : ℕ) (v : Fin m) (hv : v ∈ flood A x t) :
    (edgeGraph A).Reachable x v := by
  induction t generalizing v with
  | zero => rw [mem_singleton.mp hv]
  | succ t ih =>
    rcases (grow_iff A _ _).mp hv with h|⟨u,hu,e⟩
    · exact ih v h
    by_cases eq : u = v
    · exact eq ▸ ih u hu
    exact (ih u hu).trans (edgeGraph_adj.mpr ⟨e,eq⟩).reachable

theorem progress (v : Fin m) (hv : (edgeGraph A).Reachable x v)
    (t : ℕ) (miss : v ∉ flood A x t) : t + 1 ≤ (flood A x t).card := by
  induction t with
  | zero => exact card_pos.mpr ⟨_,source A x 0⟩
  | succ t ih =>
    have inc : flood A x t ⊆ flood A x (t+1) := subset_union_left
    have strict : flood A x t ⊂ flood A x (t+1) := by
      refine ⟨inc,fun back => miss (inc ?_)⟩
      apply Bands.propagate_reachable hv (· ∈ flood A x t) (source A x t)
      intro u w hu ew
      exact back ((grow_iff A _ _).mpr (.inr ⟨u,hu,(edgeGraph_adj.mp ew).1⟩))
    exact Nat.succ_le_of_lt ((ih (fun h => miss (inc h))).trans_lt (card_lt_card strict))

theorem flood_iff (v : Fin m) : v ∈ flood A x m ↔ (edgeGraph A).Reachable x v := by
  refine ⟨reached A x m v, fun hv => ?_⟩
  by_contra miss
  have lim := card_le_univ (flood A x m)
  rw [Fintype.card_fin] at lim
  exact (Nat.not_succ_le_self _) ((progress A x v hv m miss).trans lim)

def ask : Label m → Bool :=
  Sym2.lift ⟨fun u v => decide (v ∈ flood A u m) && decide (u ∈ flood A v m),
    fun _ _ => Bool.and_comm _ _⟩

theorem correct (e : Label m) : ask A e = true ↔ joined A e := by
  induction e using Sym2.ind with
  | _ u v =>
    change (decide (v ∈ flood A u m) && decide (u ∈ flood A v m)) = true ↔
      (edgeGraph A).Reachable u v
    simp only [Bool.and_eq_true,decide_eq_true_eq,flood_iff]
    exact ⟨And.left,fun h => ⟨h,h.symm⟩⟩

def number : Label m → ℕ :=
  Sym2.lift ⟨fun u v => Nat.pair (min u.val v.val) (max u.val v.val),
    fun _ _ => by dsimp only; rw [min_comm,max_comm]⟩

theorem number_bound (e : Label m) : number e < m^2 := by
  induction e using Sym2.ind with
  | _ u v =>
    exact (Nat.pair_lt_max_add_one_sq (min u.val v.val) (max u.val v.val)).trans_le
      (Nat.pow_le_pow_left (by omega) _)

theorem number_inj : Function.Injective (number (m:=m)) := by
  intro e f eq
  induction e using Sym2.ind with
  | _ u v =>
    induction f using Sym2.ind with
    | _ a b =>
      change Nat.pair (min u.val v.val) (max u.val v.val) =
        Nat.pair (min a.val b.val) (max a.val b.val) at eq
      obtain ⟨h,k⟩ := Nat.pair_eq_pair.mp eq
      rw [Sym2.eq_iff]
      omega

end Reservations.Paths.Graphic.Scan
#print axioms Reservations.Paths.Graphic.Scan.correct
#print axioms Reservations.Paths.Graphic.Scan.number_inj
