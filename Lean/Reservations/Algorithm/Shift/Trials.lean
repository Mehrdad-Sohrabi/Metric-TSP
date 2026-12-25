import Shift.Triples

/-! # Exact rate, eligibility and priority tests for Section 3 -/

namespace Reservations.ShiftMachine
open MetricTSP Incidence Bands.Region

abbrev Environment := Cells.Query × List ℚ
abbrev Rated := Proposal × Row
abbrev Pool := List Rated

def values (p : Raw) (r : Proposal) : Row :=
  let x := together p r.1.1 r.1.2
  let a := border p r.1.1
  let b := border p r.1.2
  let z := together p r.1.1 r.2.flatten
  (x,a-x-z,a-2,b-2)

def asTrial (w : Row) : Trial := ⟨w.1,w.2.1,w.2.2.1,w.2.2.2⟩

def listing (p : Environment) (L : Nodes) : Pool :=
  (proposals p.1 L).map fun r => (r,values (p.1.1,p.2) r)

def rate (w : Row) := 1-w.1-w.2.1
def excess (w : Row) := max w.2.2.1 w.2.2.2
def cutoff (e : ℚ) := if e ≤ Column.aH then Column.f else
  if e ≤ 1 then Column.k0 else Column.fH

def eligible (r : Rated) :=
  (decide (r.2.2.2.1 ≤ Column.y) || decide (r.2.2.2.2 ≤ Column.y)) &&
  decide (r.2.2.1 ≤ Column.theta) && decide (cutoff (excess r.2) ≤ rate r.2)

def preferred (r : Rated) := decide (excess r.2 ≤ Column.y) && decide (Column.k0 ≤ rate r.2)

def high (r : Rated) := decide (Column.fH ≤ rate r.2)

def special (A : Pool) :=
  existsHit (A.filter eligible) high && existsHit (A.filter eligible) preferred

def restricted (A : Pool) :=
  if special A then (A.filter eligible).filter preferred else A.filter eligible

def winners (A : Pool) :=
  (restricted A).insertionSort (fun r s => rate s.2 ≤ rate r.2)

lemma rate_eq (w : Row) : (rate w : ℝ) = (asTrial w).z := by
  simp [rate,asTrial,Trial.z]

lemma excess_eq (w : Row) : (excess w : ℝ) = (asTrial w).large :=
  Rat.cast_max _ _

lemma cutoff_eq (e : ℚ) : (cutoff e : ℝ) = paperPolicy.threshold e := by
  simp only [cutoff,Policy.threshold,paperPolicy,Rat.cast_le]
  have he : (e:ℝ) ≤ 1 ↔ e ≤ 1 := by norm_cast
  simp only [he]
  split_ifs <;> rfl

lemma eligible_iff (r : Rated) :
    eligible r = true ↔ (asTrial r.2).eligible paperPolicy := by
  rw [Trial.eligible,← excess_eq,← cutoff_eq,← rate_eq]
  simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    asTrial,paperPolicy,Rat.cast_le,and_assoc]

lemma preferred_iff (r : Rated) :
    preferred r = true ↔ (asTrial r.2).preferred paperPolicy := by
  rw [Trial.preferred,← excess_eq,← rate_eq]
  simp only [preferred,Bool.and_eq_true,decide_eq_true_eq,paperPolicy,Rat.cast_le]

lemma high_iff (r : Rated) :
    high r = true ↔ paperPolicy.fH ≤ (asTrial r.2).z := by
  rw [← rate_eq]
  simp only [high,decide_eq_true_eq,paperPolicy,Rat.cast_le]

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {q : Cells.Query}
  {R : Bands.Region d} {L : Nodes}

structure Ready (q : Cells.Query) (R : Bands.Region d) : Prop extends Context q R where
  pos : 0 < n
  len : xs.length = (edgePairs n).length
  feasible : IsHeldKarpFeasible (edgeVec n xs)

lemma values_spec (hq : Ready q R) {p : Proposal}
    (h : (interpret n L p).Available R) :
    asTrial (values (q.1,xs) p) = (interpret n L p).trial (edgeVec n xs) := by
  have huv : Disjoint (decode n p.1.1) (decode n p.1.2) := Step.disjoint_uv h
  have huc : Disjoint (decode n p.1.1) (decode n p.2.flatten) := by
    rw [decode_flatten]
    exact h.leftC
  rw [hq.instance_eq]
  simp only [values,asTrial,Rat.cast_sub,Rat.cast_ofNat,together_eq c hq.len hq.feasible huv,
    together_eq c hq.len hq.feasible huc,border_eq hq.pos c hq.len hq.feasible,decode_flatten]
  rfl

lemma listing_sound (hq : Ready q R) (hL : ValidNodes n L) (hs : family n L ⊆ R.children)
    {r : Rated} (hr : r ∈ listing (q,xs) L) :
    (interpret n L r.1).Available R ∧
      asTrial r.2 = (interpret n L r.1).trial (edgeVec n xs) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have ha := proposals_sound hq.toContext hL hs hp
  exact ⟨ha,values_spec hq ha⟩

def RepresentsPool (A : Pool) (B : Finset Trial) : Prop :=
  ∀ t, t ∈ B ↔ ∃ r ∈ A, asTrial r.2 = t

theorem listing_spec (hq : Ready q R) (hL : ValidNodes n L) (hs : family n L ⊆ R.children) :
    RepresentsPool (listing (q,xs) L) (Step.pool R (family n L)) := by
  intro t
  rw [Step.mem_pool]
  constructor
  · rintro ⟨s,he,ha,rfl⟩
    obtain ⟨p,hp,hp'⟩ := proposals_complete hq.toContext hL he ha
    subst s
    exact ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩,values_spec hq ha⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨h,e⟩ := listing_sound hq hL hs hr
    exact ⟨_,rfl,h,e.symm⟩

end Reservations.ShiftMachine
