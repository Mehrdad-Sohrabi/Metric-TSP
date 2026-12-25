import Reservations.PanelDecode

/-!
# Tables exhaust the local probability space

A checked list is strictly ordered by its keys. The key decoder proves
all listed fibers have the claimed cardinality, and the accepted panel
mass fills the whole sample space. No completeness of lookup is assumed.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 900000

abbrev Data := F × F × Bool
abbrev Address := Σ _ : Data, ℕ

def encode (r : Readout) : Address := ⟨(r.own,r.mark,r.orientation),r.key⟩
def decode (a : Address) : Readout := ⟨a.1.1,a.1.2.1,a.1.2.2,a.2⟩

theorem decode_eq {r : Readout} {a : Address} : encode r = a ↔ r = decode a :=
  ⟨fun h => congrArg decode h, fun h => congrArg encode h⟩

def state (u : Data) : ℕ := if u.2.1 = 1 then 0 else if u.1 = 1 then 1 else 2

def rightBit (u : Data) : Bool := if u.2.1 = 1 then decide (u.1 = 1) else u.2.2

theorem state_mark (u : Data) : (state u == 0) = decide (u.2.1 = 1) := by
  unfold state
  split_ifs <;> simp_all

theorem increasing (t : List Cell) (h : ordered t = true) :
    (t.map Cell.key).Pairwise (· < ·) := by
  induction t with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
      have q := ih h.2
      rw [List.map_cons,List.pairwise_cons] at q
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ih h.2⟩
      intro k hk
      rw [List.map_cons,List.mem_cons] at hk
      rcases hk with rfl|hk
      · exact h.1
      · exact lt_trans h.1 (q.1 k hk)

structure Checked (L : ℕ) (T : Data → List Cell) : Prop where
  cells : ∀ u, validPanel L (state u) (rightBit u) (T u) = true

namespace Checked
variable {L : ℕ} {T : Data → List Cell} (h : Checked L T)

def keys (T : Data → List Cell) := fun u => ((T u).map Cell.key).toFinset

def addresses (T : Data → List Cell) : Finset Address := univ.sigma (keys T)

include h

theorem key_uniq (u : Data) : ((T u).map Cell.key).Nodup := by
  have hh := h.cells u
  simp only [validPanel,Bool.and_eq_true] at hh
  exact (increasing _ hh.1.1.2).imp (fun ht => ne_of_lt ht)

theorem keys_paid (u : Data) :
    ∑ k ∈ keys T u,Signed.Table.multiplicity L k = assignmentCount L := by
  have hh := h.cells u
  simp only [validPanel,Bool.and_eq_true,beq_iff_eq] at hh
  rw [keys,List.sum_toFinset _ (h.key_uniq u),List.map_map]
  exact hh.2

theorem ok {a : Address} (ha : a ∈ addresses T) :
    validKey L (decide ((decode a).mark = 1)) (decode a).key = true := by
  rcases a with ⟨u,k⟩
  have hk : k ∈ ((T u).map Cell.key).toFinset := (mem_sigma.mp ha).2
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  have hh := h.cells u
  simp only [validPanel,Bool.and_eq_true] at hh
  have ok := List.all_eq_true.mp hh.1.2 c hc
  simp only [validCell,Bool.and_eq_true,state_mark] at ok
  exact ok.1

end Checked

structure Model (L : ℕ) (X : Type) [Fintype X] (observe : X → Readout) : Prop where
  size : Fintype.card X = 8 * assignmentCount L
  realized : ∀ r, validKey L (decide (r.mark=1)) r.key = true → ∃ x, observe x = r
  count : ∀ x, Nat.card {v : X // observe v = observe x} =
    Signed.Table.multiplicity L (observe x).key

namespace Model
variable {L : ℕ} {X : Type} [Fintype X] {obs : X → Readout} {T : Data → List Cell}
    (m : Model L X obs) (h : Checked L T)

include m h

theorem fiber {a : Address} (ha : a ∈ Checked.addresses T) :
    (univ.filter fun i => encode (obs i) = a).card = Signed.Table.multiplicity L a.2 := by
  obtain ⟨x,hx⟩ := m.realized _ (h.ok ha)
  have q := m.count x
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at q
  simp only [decode_eq,← hx]
  exact q.trans (by rw [hx]; rfl)

theorem covers : ∀ i : X, encode (obs i) ∈ Checked.addresses T := by
  let Z := Checked.addresses T
  let Y := univ.filter fun i => encode (obs i) ∈ Z
  have hc : Y.card = (univ : Finset X).card := by
    rw [card_eq_sum_card_fiberwise (s := Y) (t := Z) (f := fun i => encode (obs i))
      (fun _ hi => (mem_filter.mp hi).2),card_univ,m.size]
    calc
      _ = ∑ a ∈ Z, Signed.Table.multiplicity L a.2 := by
        refine sum_congr rfl fun a ha => ?_
        have eq : Y.filter (fun i => encode (obs i) = a) =
            univ.filter (fun i => encode (obs i) = a) := by
          ext i
          simp [Y]
          grind
        rw [eq]
        exact m.fiber h ha
      _ = _ := by
        unfold Z Checked.addresses
        rw [sum_sigma]
        simp only [h.keys_paid,sum_const,card_univ,smul_eq_mul]
        norm_num [Data,F,ZMod.card]
  have eq := eq_of_subset_of_card_le (subset_univ Y) hc.ge
  exact fun i => (mem_filter.mp (show i ∈ Y from eq.symm ▸ mem_univ i)).2

theorem weighted (g : Readout → ℝ) :
    ∑ i, g (obs i) =
      ∑ u : Data, ∑ k ∈ Checked.keys T u,
        (Signed.Table.multiplicity L k : ℝ) * g (decode ⟨u,k⟩) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := Checked.addresses T)
    (g := fun i => encode (obs i)) (fun i _ => m.covers h i)]
  rw [← sum_sigma (s := univ) (t := Checked.keys T)
    (f := fun a => (Signed.Table.multiplicity L a.2 : ℝ) * g (decode a))]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_congr rfl (fun i hi => congrArg g (decode_eq.mp (mem_filter.mp hi).2)),
    sum_const,nsmul_eq_mul,m.fiber h ha]


end Model

def singleObs (t : SBits × SCoins) := singleRead t.1 t.2
def doubleObs (t : DBits × DCoins) := doubleRead t.1 t.2

theorem single_model {L : ℕ} (hl : 0 < L) (hs : L < 300) :
    Model L (SBits × SCoins) singleObs := by
  refine ⟨?_,decode_single hl hs,fun x => single_count L hl hs x.1 x.2⟩
  norm_num [SBits,SCoins,F,ZMod.card,assignmentCount,hl.ne',hs]

theorem double_model {L : ℕ} (hl : 300 ≤ L) : Model L (DBits × DCoins) doubleObs := by
  refine ⟨?_,decode_double hl,fun x => double_count L hl x.1 x.2⟩
  have hn : L ≠ 0 := by omega
  norm_num [DBits,DCoins,F,ZMod.card,assignmentCount,hn,hl.not_gt]

theorem zero_model : Model 0 Data (fun u => ⟨u.1,u.2.1,u.2.2,0⟩) := by
  constructor
  · norm_num [Data,F,ZMod.card,assignmentCount]
  · intro r hr
    simp [validKey] at hr
    exact ⟨(r.own,r.mark,r.orientation),read_eq.mpr ⟨rfl,rfl,rfl,hr.symm⟩⟩
  · intro x
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have he : (univ.filter fun t : Data =>
        (⟨t.1,t.2.1,t.2.2,0⟩ : Readout) = ⟨x.1,x.2.1,x.2.2,0⟩) = {x} := by
      ext y
      simp [read_eq,Prod.ext_iff]
    rw [he,card_singleton]
    rfl

end Reservations.Selection
#print axioms Reservations.Selection.Model.weighted
#print axioms Reservations.Selection.double_model
