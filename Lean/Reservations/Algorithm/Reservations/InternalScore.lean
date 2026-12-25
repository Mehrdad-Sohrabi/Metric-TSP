import Reservations.RegionList

/-!
# Internal data determining a proposal's three scores

All scores here are functions of the original internal tree. They make
no use of the root choices, the exterior sample, or the repair forests.
Thus the height partition may be formed before testing any singleton.
-/
noncomputable section
namespace Reservations.Exterior
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1400000

namespace Exchange
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {P U : Shore n}
    {c x : Vec n} {s ρ lam : ℝ} {k : ℕ}

def internalA (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (c : Vec n)
    (s ρ : ℝ) (P U : Shore n) (W : Finset (Label n)) :=
  let L := inner P U ∩ W
  let k := deficit W (P \ U)
  let w := Panel.weight x P U
  let cap := min (∑ e ∈ L, (c e - s)) (s*ρ)
  let total := ∑ e ∈ L, (units s ρ (c e) : ℝ) * tick s ρ
  let q := alternateLaw (intervalLabels c s ρ) hx hl P U
  q.avg fun outcome =>
    if L.card = 1 then (s + cap) * w +
      match outcome with
      | .none => 0
      | .some e => max 0 (s * w + cap - (c e.val - s))
    else max 0 (2*s*w - 4*s*ρ*k + 2*total)

def internalB (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (c : Vec n)
    (s ρ : ℝ) (P U : Shore n) (W : Finset (Label n)) :=
  let L := inner P U ∩ W
  let k := deficit W (P \ U)
  let w := Panel.weight x P U
  let cap := min (∑ e ∈ L, (c e - s)) (s*ρ)
  let q := alternateLaw (intervalLabels c s ρ) hx hl P U
  q.avg fun outcome =>
    if L.card = 1 then (s + cap) * w
    else match outcome with
         | .none => 0
         | .some e => max 0 (s*w - 4*s*ρ*k - (c e.val - s))

def internal9 (x : Vec n) (s ρ : ℝ) (P U : Shore n) (W : Finset (Label n)) :=
  2 * max 0 (s * (Panel.weight x P U - 2*ρ*deficit W (P \ U)))

theorem Panel.scores (t : Panel G W P U c s ρ k)
    (hx : x ∈ subtourLP n) (hl : 0 ≤ lam)
    (hs : 0 ≤ s) (hr : 0 ≤ ρ) (hw : 0 ≤ Panel.weight x P U)
    (X : Finset (Label n)) (hL : t.L = inner P U ∩ X) (hk : k = deficit X (P \ U)) :
    let d := t.toLottery hx hl (intervalLabels c s ρ) hs hr hw
    d.A = internalA hx hl c s ρ P U X ∧ d.B = internalB hx hl c s ρ P U X ∧
      d.nine = internal9 x s ρ P U X := by
  subst k
  dsimp only [internalA,internalB]
  rw [← hL]
  refine ⟨?_,?_,rfl⟩
  · unfold Lottery.A
    apply congrArg (alternateLaw (intervalLabels c s ρ) hx hl P U).avg
    funext w
    cases w <;> rfl
  · unfold Lottery.B
    apply congrArg (alternateLaw (intervalLabels c s ρ) hx hl P U).avg
    funext w
    cases w <;> rfl

theorem scores_agree (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (c : Vec n) (s ρ : ℝ)
    (P U : Shore n) {X Y : Finset (Label n)} (eq : internalEdges P ∩ X = internalEdges P ∩ Y) :
    internalA hx hl c s ρ P U X = internalA hx hl c s ρ P U Y ∧
    internalB hx hl c s ρ P U X = internalB hx hl c s ρ P U Y ∧
    internal9 x s ρ P U X = internal9 x s ρ P U Y := by
  have same (D : Finset (Label n)) (hd : D ⊆ internalEdges P) : D ∩ X = D ∩ Y := by
    rw [← inter_eq_left.mpr hd,inter_assoc,eq,← inter_assoc,inter_eq_left.mpr hd]
  have hL := same (inner P U) inter_subset_right
  have hk : deficit X (P \ U) = deficit Y (P \ U) := by
    rw [deficit,deficit,same _ (internalEdges_mono sdiff_subset)]
  simp only [internalA,internalB,internal9,hL,hk,and_self]

end Exchange

namespace Trees.RegionList
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore (n+1)} {lam : ℝ}
    (L : RegionList c x D) (T : Sample n) (i j : RootLabel n)

def core (T : Sample n) := T.val.map (liftLabel n)

theorem entry_scores (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)
    (hp : P ∈ D) (hu : U ∈ L.proposals T i j P) :
    let d := (L.make T i j hx hl).entry P hp U hu
    d.A = internalA hx hl c (L.price P) L.ρ P U (core T) ∧
    d.B = internalB hx hl c (L.price P) L.ρ P U (core T) ∧
    d.nine = internal9 x (L.price P) L.ρ P U (core T) := by
  let h := L.candidate_panel T i j hp hu
  let t := h.1.some
  obtain ⟨d,hd,_,_,_⟩ := L.checked P hp U (mem_filter.mp hu).1
  have off (a : RootLabel n) : a.val ∉ internalEdges P := hd.symm ▸ root_outside d.P a
  have eq : t.L = inner P U ∩ core T := by
    ext e
    have hh : e ∈ t.L ↔ e ∈ sampled T i j ∧ e ∈ inner P U := by
      rw [← mem_val,← t.original_labels,Multiset.mem_filter]
    rw [hh,mem_inter,← attached_eq,Multiset.mem_add,Multiset.mem_singleton,mem_val,
      firstAttachment,mem_insert]
    unfold core
    constructor
    · rintro ⟨(hi|h)|hj,hin⟩
      · exact (off i (hi ▸ (mem_inter.mp hin).2)).elim
      · exact ⟨hin,h⟩
      · exact (off j (hj ▸ (mem_inter.mp hin).2)).elim
    · exact fun h => ⟨.inl (.inr h.2),h.1⟩
  have hk : deficit (firstAttachment T i) (P \ U) = deficit (core T) (P \ U) := by
    have ne : i.val ∉ internalEdges (P \ U) := fun h => off i (internalEdges_mono sdiff_subset h)
    rw [deficit,deficit,firstAttachment,core,inter_insert_of_notMem ne]
  exact t.scores hx hl h.2.1 h.2.2.1 h.2.2.2 (core T) eq hk

end Trees.RegionList
end Reservations.Exterior
