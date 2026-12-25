import Reservations.TailCharges

/-!
# Charging a family of purchases chosen by event

`Scan.cap_for_family` and `Scan.discarded` select the charged purchases by
their atom. The supplementary purchases at one wall are not determined by
their column, since one column can be the cheapest option at rows with
different walls. Here the family is any predicate on events. The proof is
the same last-record argument.
-/
noncomputable section
namespace Reservations.Heads.Scan
open Finset Classical
set_option maxHeartbeats 1700000
variable {T X B V : Type} [LinearOrder T] [Fintype T] [Fintype V] [DecidableEq V]
  (S : Scan T X B) (G : T → Prop) (head : B → V) (W : T → Finset V)

local instance : Fintype (WithBot T) := inferInstanceAs (Fintype (Option T))

omit [LinearOrder T] in
theorem bot_sumOn (f : WithBot T → ℝ) :
    (∑ t, f t) = f ⊥ + ∑ t : T, f t :=
  Fintype.sum_option (show Option T → ℝ from f)

/-- A purchase of the family with positive amount. -/
def picked (t : T) := G t ∧ 0 < S.buy t

/-- Purchases of the events satisfying `p`, up to and including `t`. -/
def amountOn (p : T → Prop) (t : T) := ∑ u, if u ≤ t ∧ p u then S.buy u else 0

/-- Total purchases of the family. -/
def totalOn := ∑ u, if G u then S.buy u else 0

def shoreOn (t : WithBot T) : Finset V :=
  match t with
  | ⊥ => ∅
  | (u : T) => if S.picked G u then W u else ∅

def chargedOn (t : WithBot T) (v : V) : ℝ :=
  match t with
  | ⊥ => 0
  | (u : T) => if G u ∧ head (S.atom u) = v then S.buy u else 0

omit [Fintype V] in
theorem chargedOn_nn (t : WithBot T) (v : V) : 0 ≤ S.chargedOn G head t v := by
  cases t
  · exact le_rfl
  simp only [chargedOn]
  split_ifs <;> first | exact le_rfl | exact S.nonneg _

omit [Fintype V] in
theorem paidOn (W₀ : Finset V) (t : T) :
    (∑ v ∈ W₀, ∑ u : WithBot T, if u ≤ (t : WithBot T) then S.chargedOn G head u v else 0) =
    S.amountOn (fun u => G u ∧ head (S.atom u) ∈ W₀) t := by
  rw [sum_comm,bot_sumOn]
  simp only [amountOn,chargedOn,bot_le,↓reduceIte,sum_const_zero,zero_add,WithBot.coe_le_coe]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u ≤ t <;> by_cases hg : G u <;> simp [h,hg]

omit [Fintype V] in
theorem spareOn {t : T}
    (carries : ∀ u, u ≤ t → S.picked G u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u)) :
    S.amountOn (fun u => G u ∧ head (S.atom u) ∈ W t) t +
    S.amountOn (fun u => ¬ G u ∧ S.enters (S.row t) (S.atom u)) t ≤
      S.through S.buy t (S.enters (S.row t)) := by
  unfold amountOn through
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  by_cases h : u ≤ t
  · by_cases hg : G u
    · by_cases hp : 0 < S.buy u
      · have he := carries u h ⟨hg,hp⟩
        by_cases hx : head (S.atom u) ∈ W t
        · simp [h,hg,hx,he hx]
        simp [h,hg,hx,ite_nonneg (S.nonneg u) (le_refl 0)]
      simp [le_antisymm (le_of_not_gt hp) (S.nonneg u)]
    simp [h,hg]
  simp [h]

/-- The last-record bound for a family of purchases selected by event. -/
theorem cap_on {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {e η : ℝ}
    (hu : ∑ v, ext v ≤ 2 + e)
    (cuts : ∀ R : Finset V, R.Nonempty → 2 ≤ incident R ext + flux x R)
    (twin : V) (anchor : ∀ t, twin ∉ W t)
    (hη : 0 ≤ η) (hη' : η < 2)
    (includes : ∀ t, S.picked G t → head (S.atom t) ∈ W t)
    (carries : ∀ t, S.picked G t → ∀ u, u ≤ t → S.picked G u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u))
    (floor : ∀ t, S.picked G t → 2 / (2-η) * flux x (W t) ≤
       S.initial (S.row t) + S.amountOn (fun u => ¬ G u ∧ S.enters (S.row t) (S.atom u)) t) :
    S.totalOn G ≤ min (e / 2) (max 0 (e-η) / (2-η)) := by
  have ht : S.totalOn G = ∑ t : WithBot T, ∑ v, S.chargedOn G head t v := by
    rw [bot_sumOn]
    simp only [totalOn,chargedOn,sum_const_zero,zero_add]
    apply sum_congr rfl
    intro t _
    by_cases hg : G t <;> simp [hg]
  rw [ht]
  refine restoration_by_last_record hx hs ext hu cuts (⊥ : WithBot T) (fun _ => bot_le)
    (S.shoreOn G W) twin ?_ (S.chargedOn G head) (S.chargedOn_nn G head)
    (fun _ => rfl) ?_ hη hη' ?_
  · intro t
    cases t with
    | bot => exact notMem_empty _
    | coe t =>
      by_cases h : S.picked G t <;> simp [shoreOn,h,anchor]
  · intro a v h
    cases a with
    | bot => rfl
    | coe t =>
      simp only [chargedOn]
      split
      · rename_i hh
        by_contra ne
        have hsel : S.picked G t := ⟨hh.1,lt_of_le_of_ne (S.nonneg t) (Ne.symm ne)⟩
        apply h
        simpa only [shoreOn,ite_eq_left hsel,← hh.2] using includes t hsel
      rfl
  · intro t hn
    cases t with
    | bot => exact (hn rfl).elim
    | coe t =>
      by_cases sel : S.picked G t
      · simp only [shoreOn,ite_eq_left sel,S.paidOn G head]
        linarith only [floor t sel, S.spareOn G head W (carries t sel),S.stop sel.2]
      simp [shoreOn,sel,flux]

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} (U : Finset (Fin n))

/-- `Scan.discarded` for a family selected by event. -/
theorem discarded_on {T X B : Type} [LinearOrder T] [Fintype T]
    (S : Scan T X B) (G : T → Prop) (head : B → Outside U)
    (W : T → Finset (Outside U)) (hx : x ∈ TSPGap.subtourLP n) (hu : U.Nonempty)
    (twin : Outside U) (anchor : ∀ t, twin ∉ W t)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 2)
    (includes : ∀ t, S.picked G t → head (S.atom t) ∈ W t)
    (carries : ∀ t, S.picked G t → ∀ u, u ≤ t → S.picked G u →
        head (S.atom u) ∈ W t → S.enters (S.row t) (S.atom u))
    (floor : ∀ t, S.picked G t →
       2 / (2-η) * TSPGap.pairSum x (ground U (W t)) (ground U (W t)ᶜ) ≤
       S.initial (S.row t) + S.amountOn (fun u => ¬ G u ∧ S.enters (S.row t) (S.atom u)) t) :
    S.totalOn G ≤ min ((TSPGap.cutSum x U-2)/2) (max 0 (TSPGap.cutSum x U-2-η)/(2-η)) := by
  refine S.cap_on G head W (x := flow U x)
    (fun i j => hx.1 _) (fun i j => ?_) (inputs U x) ?_ (cuts_outside U hx hu)
    twin anchor hη hη' includes carries ?_
  · simp only [flow,Sym2.eq_swap]
  · rw [inputs_all]
    exact le_of_eq (by ring)
  · intro t h
    rw [flow_eq]
    exact floor t h

end Reservations.Heads.Scan
