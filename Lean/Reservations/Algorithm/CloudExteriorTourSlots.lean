import CloudExteriorLocalGain

/-! Slot instructions for every permitted edit. The low label is a
least-cost removed crossing. The second label may be any different
removed crossing when at least two are present. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Panel RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 8600

inductive Op where
 | idle
 | hold
 | keep
 | second
 | swap
 deriving DecidableEq

instance : Fintype Op :=
  ⟨{.idle,.hold,.keep,.second,.swap},by intro p; cases p <;> simp⟩

def slot (unit swap : Bool) (V : Pattern) (z : Position) : Op :=
  let w := frame unit swap V
  if z = w.1 then .hold
  else if unit && !swap then .idle
  else if z = w.2.1 then (if !unit && swap then .swap else .hold)
  else if z = w.2.2.1 then .keep
  else if z = w.2.2.2.1 then (if unit then .swap else .second)
  else .idle

variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {P U : Shore n}
    {c x : Vec n} {s ρ : ℝ} {k : ℕ} {V : Pattern}

def useOp (e f g : Label n) : Op → Play n
  | .idle => .idle
  | .hold => .hold e
  | .keep => .keep e
  | .second => .keep f
  | .swap => .swap g

def perform (e f g : Label n) (unit swap : Bool) (V : Pattern) := fun z =>
  useOp e f g (slot unit swap V z)

variable {e f g : Label n} {N : ℕ} {nine swap : Bool} (d : Lottery G W P U c x)

theorem pair_premium (he : e ∈ d.t.L) (low : ∀ a ∈ d.t.L, c e ≤ c a)
    (hf : f ∈ d.t.L) (ne : f ≠ e) :
    (c e - d.s) + (c f - d.s) ≤ d.t.premium ∧ 2 * (c e - d.s) ≤ d.t.premium := by
  have sub : ({e,f} : Finset _) ⊆ d.t.L := insert_subset he (singleton_subset_iff.mpr hf)
  have h := sum_le_sum_of_subset_of_nonneg sub (f := fun a => c a-d.s)
    (fun a ha _ => sub_nonneg.mpr (d.t.floor _ ha))
  rw [sum_pair ne.symm] at h
  exact ⟨h,by unfold premium; linarith only [h,low _ hf]⟩

def twoPart (nine : Bool) (d : Lottery G W P U c x) := if nine then d.pair else 0

theorem layout_paid (valid : permitted nine N d.t.L.card swap = true)
    (ok : Run.enough N (fun p => V p = true))
    (he : e ∈ d.t.L) (low : ∀ a ∈ d.t.L, c e ≤ c a)
    (other : d.t.L.card ≠ 1 → f ∈ d.t.L ∧ f ≠ e) (hg : g ∈ Exchange.inner P U) :
    Played d.t x (fun z => V z = true) (fee d nine swap g - twoPart nine d)
      (addition swap g) (perform e f g (decide (d.t.L.card = 1)) swap V) := by
  obtain ⟨hpq,hp,hq,hpu,hpv,hqu,hqv,huv,hr⟩ := frame_spec valid ok
  have h1 := d.t.paid_hold (x:=x) e
  have h2 := d.t.paid_keep (x:=x) e
  have h3 := d.t.paid_swap (x:=x) g
  have h4 := mul_le_mul_of_nonneg_right (d.t.floor _ he) d.valid
  by_cases unit : d.t.L.card = 1
  · have hk : (d.k:ℝ) = 0 := by exact_mod_cast (d.t.unit unit).2
    have hc := (d.t.unit_cost unit he).1
    have hle : d.t.cap ≤ d.t.premium := min_le_left _ _
    have ht : d.s + d.t.cap ≤ c e := by rw [hc]; exact add_le_add_right hle _
    have h5 := mul_le_mul_of_nonneg_right ht d.valid
    rw [hk,mul_zero] at h1 h2 h3
    simp only [unit,decide_true] at hpq hp hq hpu hpv hqu hqv huv hr ⊢
    cases swap
    · have a := point_play (V:=fun p => V p = true) (x:=x) d.t he unit hp
      unfold perform
      simp only [slot,Bool.not_false,Bool.and_self,ite_true,apply_ite (useOp e f g)]
      simp only [useOp]
      refine a.mono ?_
      cases nine <;> simp only [fee,unit,ite_true,Bool.false_eq_true,ite_false,unitGain,
        twoPart,Exchange.Bid.pair,cap] at h5 ⊢ <;> linarith only [h1,h5,hc]
    have a := four_play (V:=fun p => V p = true) (x:=x) d.t he he hpq hp
      (.hold e) (.swap g) he hg rfl rfl (by simp) (by simp) (fun _ => hq rfl) rfl
      hpu hpv hqu hqv huv hr
    rw [show (Play.hold e).fresh + (Play.swap g).fresh = {g} by simp [Play.fresh]] at a
    unfold perform
    simp only [slot,Bool.not_true,Bool.and_false,Bool.false_and,ite_true,
      Bool.false_eq_true,ite_false,apply_ite (useOp e f g)]
    simp only [useOp]
    refine a.mono ?_
    cases nine <;> simp only [fee,unit,ite_true,Bool.false_eq_true,ite_false,unitGain,
      twoPart,Exchange.Bid.pair,cap] at h5 hle ⊢ <;> linarith only [h1,h2,h3,h4,h5,hc,hle]
  obtain ⟨hf,ne⟩ := other unit
  obtain ⟨hs,hc⟩ := pair_premium d he low hf ne
  have h6 := d.t.paid_keep (x:=x) f
  simp only [unit,decide_false] at hpq hp hq hpu hpv hqu hqv huv hr ⊢
  cases swap
  · have a := four_play (V:=fun p => V p = true) (x:=x) d.t he he hpq hp
      (.hold e) (.keep f) he hf rfl rfl (by simp) (fun h => ne (Play.keep.inj h))
      (fun _ => hq rfl) rfl hpu hpv hqu hqv huv hr
    rw [show (Play.hold e).fresh + (Play.keep f).fresh = 0 by simp [Play.fresh]] at a
    unfold perform
    simp only [slot,Bool.not_false,Bool.and_false,Bool.false_and,ite_true,
      Bool.false_eq_true,ite_false,apply_ite (useOp e f g)]
    simp only [useOp]
    refine a.mono ?_
    cases nine <;> simp only [fee,unit,ite_true,Bool.false_eq_true,ite_false,groupGain,
      twoPart,Exchange.Bid.pair] <;> linarith only [h1,h2,h4,h6,hs,hc]
  have a := four_play (V:=fun p => V p = true) (x:=x) d.t he he hpq hp
    (.swap g) (.keep f) hg hf rfl rfl (by simp) (fun h => ne (Play.keep.inj h))
    (by simp [move]) rfl hpu hpv hqu hqv huv hr
  rw [show (Play.swap g).fresh + (Play.keep f).fresh = {g} by simp [Play.fresh]] at a
  unfold perform
  simp only [slot,Bool.not_false,Bool.not_true,Bool.and_self,Bool.false_and,
    ite_true,Bool.false_eq_true,ite_false,apply_ite (useOp e f g)]
  simp only [useOp]
  refine a.mono ?_
  cases nine <;> simp only [fee,unit,ite_true,Bool.false_eq_true,ite_false,groupGain,
    twoPart,Exchange.Bid.pair] <;> linarith only [h1,h2,h3,h4,h6,hs,hc,d.t.premium_nonneg]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.layout_paid
