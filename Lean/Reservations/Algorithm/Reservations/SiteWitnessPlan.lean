import Reservations.SiteContactPlan

/-! # Chosen assignments and the weak secondary witness in a single plan (§12)

A regular request is indexed by its removed source. The optional further
request is an exposure witness. The source of the latter is determined
by the larger of the two contact masses, and may already have a request.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule Bands.Residual
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx)

structure SiteRequests where
  pool : Fin L.m → Piece (n+1) → ℝ
  witness : Fin L.m → ℝ

namespace SiteRequests
variable {L} (Z : SiteRequests L)

def requested (i : Fin L.m) : Option (Piece (n+1)) → Prop
  | some endpoint => endpoint ∈ (L.step i).ends ∧ 0 < Z.pool i endpoint
  | none => 0 < Z.witness i

abbrev At (i : Fin L.m) := {k // Z.requested i k}
abbrev Index := Σ i, Z.At i

def mass (j : Z.Index) := match j.2.val with
  | some endpoint => Z.pool j.1 endpoint
  | none => Z.witness j.1

def correctFor (j : Z.Index) (A : Adjacency D) :=
  A.parent = L.site j.1 ∧ A.U ∈ (L.step j.1).ends ∧
  A.V ∈ (L.localPlan (L.site j.1)).final ∧
  (∀ U, j.2.val = some U → A.U = U ∧ withLargeTarget L j.1 U A.V) ∧
  (j.2.val = none → A.V ∉ (L.step j.1).C ∧
    ∀ U V, withLargeTarget L j.1 U V → V ∈ (L.step j.1).C)

structure Selection where
  A : Z.Index → Adjacency D
  portion : Z.Index → Label (n+1) → ℝ
  valid : ∀ j, Z.correctFor j (A j)
  exactPool : ∀ j, ExactDirection (A j) (Z.mass j) (portion j)

theorem mass_pos (j : Z.Index) : 0 < Z.mass j := by
  rcases j with ⟨i,⟨_|U,h⟩⟩
  · exact h
  exact h.2

variable {Z}

def Selection.plan (H : Z.Selection) : ContactPlan L Z.Index where
  owner := fun j => j.1
  source := fun j => (H.A j).U
  target := fun j => (H.A j).V
  extra := fun j => j.2.val = none
  removed := fun j => (H.valid j).2.1
  remaining := fun j => (L.localPlan _).after _ (L.in_plan j.1) (H.valid j).2.2.1
  adj := fun j => by
    rw [← (H.valid j).1]
    exact (H.A j).adjacent
  regular := by
    rintro ⟨i,⟨a,ha⟩⟩ ⟨j,⟨b,hb⟩⟩ h₁ h₂ he hu
    dsimp only at he h₁ h₂
    subst j
    cases a with
    | none => exact (h₁ rfl).elim
    | some U =>
      cases b with
      | none => exact (h₂ rfl).elim
      | some V =>
        have hh := ((H.valid ⟨i,⟨some U,ha⟩⟩).2.2.2.1 U rfl).1
        have hk := ((H.valid ⟨i,⟨some V,hb⟩⟩).2.2.2.1 V rfl).1
        have huv : U = V := hh.symm.trans (hu.trans hk)
        subst V
        rfl
  separate := by
    rintro ⟨i,⟨a,ha⟩⟩ ⟨j,⟨b,hb⟩⟩ h₁ he hmem
    dsimp only at he h₁
    subst j
    subst a
    cases b with
    | none => rfl
    | some U =>
      have hh := (H.valid ⟨i,⟨none,ha⟩⟩).2.2.2.2 rfl
      have hk := ((H.valid ⟨i,⟨some U,hb⟩⟩).2.2.2.1 U rfl).2
      have hc := hh.2 U _ hk
      have hcluster := Bands.Region.Step.cluster_at (L.avail i).principal hc
      exfalso
      apply hh.1
      rw [hcluster,← cluster_eq hmem]
      exact cluster_self _ ((L.localPlan _).after _ (L.in_plan i)
        (H.valid ⟨i,⟨none,ha⟩⟩).2.2.1)

end SiteRequests

def fundedRequests (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l w : Fin L.m → ℝ) : SiteRequests L :=
  ⟨withLargePool L p q t l,w⟩

variable {L} {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ}

theorem funded_selection (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) : Nonempty (fundedRequests L p q t l w).Selection := by
  let Z := fundedRequests L p q t l w
  have single (j : Z.Index) : ∃ A a, Z.correctFor j A ∧ ExactDirection A (Z.mass j) a := by
    rcases j with ⟨i,⟨k,h⟩⟩
    cases k with
    | none =>
      obtain ⟨A,a,ha,hu,hf,hc,_,hd,hv⟩ := secondary_separated L hw (i := i) h
      exact ⟨A,a,⟨ha,hu,hf,fun _ he => (by cases he),
        fun _ => ⟨hc,fun U V hv' => (hv U V hv').1⟩⟩,hd⟩
    | some U =>
      obtain ⟨A,a,⟨ha,hu,hv⟩,hd⟩ :=
        prescribed_funded full hp hq ht hl (i := i) (U := U) h.1 h.2
      refine ⟨A,a,⟨ha,hu.symm ▸ h.1,withLarge_final hv,?_,fun he => by cases he⟩,hd⟩
      intro V he
      have he' : U = V := Option.some.inj he
      subst V
      exact ⟨hu,hv⟩
  choose A a hh using single
  exact ⟨⟨A,a,fun j => (hh j).1,fun j => (hh j).2⟩⟩

end Reservations.Assembly
