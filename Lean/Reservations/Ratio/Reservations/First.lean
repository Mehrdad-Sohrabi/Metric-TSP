import Reservations.Uniform
import Reservations.Bipartite

/-!
# A cut-vector target for signed projection

Both quotient comparisons below produce actual functionals. The remaining
condition is an explicit lower bound on a cut-feasible fractional vector
and a mask. It is kept as a hypothesis throughout this file. The uniform
comparison uses all ordinary exceptions, so its gain is the actual gain of
that scan and need not equal the special-witness estimate of the paper.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000
variable {I J A : Type} [AddCommGroup A] [Module F A]
namespace System
variable (D : System I J A) [Fintype I] [Fintype J]

def ordinary (u : I → ℝ) (r t : J → ℝ) (i : I) := u i + collect D.p r i + collect D.v t i

def evaluation (u : I → ℝ) (r t w : J → ℝ) (f : A → ℝ) :=
  (∑ i, u i*f (D.raw i)) +
  (∑ j, (w j*f (D.mark j) + r j*f (D.value j true) + t j*f (D.value j false)))

def val (u : I → ℝ) (r t w : J → ℝ) (y : Mask A) :=
  D.evaluation u r t w (fun a => bit (y a))

def uniformValue (u : I → ℝ) (r t w : J → ℝ) :=
  (∑ i, u i*(7/12)) +
  (∑ j, (w j*(7/12-D.collapse j/3)+(r j+t j)*(1/2+(2*D.collapse j+D.gain j)/12)))

def third (u : I → ℝ) (r t w : J → ℝ) :=
  (∑ i, u i*(7/12)) + (∑ j, D.thirdPrice j (w j) (r j) (t j))

def pos (σ : J → Bool) (j : J) := D.slot j (σ j)
def neg (σ : J → Bool) (j : J) := D.slot j (!σ j)
def orient (p : I → ℝ) (j : J) : Bool := decide (p (D.v j) ≤ p (D.p j))

def firstValue (u : I → ℝ) (r t w : J → ℝ) (x : Mask A) (p : I → ℝ) :=
  (∑ i, D.ordinary u r t i*maskedValue (x (D.raw i)) (p i)) +
  (∑ j, w j*maskedValue (x (D.mark j)) |p (D.p j)-p (D.v j)|)

def T : ℝ := 11/80
def V : ℝ := 108844/1000000

def required (u : I → ℝ) (r t w : J → ℝ) :=
  (1+T+V)*Cover.pHat*D.evaluation u r t w (fun _ => 1)
    - T*D.uniformValue u r t w - V*D.third u r t w

/-- A concrete mask and cut-vector inequality. It mentions no integral
functional other than the first mask. -/
def PriceVector (u : I → ℝ) (r t w : J → ℝ) : Prop :=
  ∃ (x : Mask A) (p : I → ℝ), CutConstraints D.raw p ∧
    D.required u r t w ≤ D.firstValue u r t w x p

/-- Only unmarked tops are charged via the separate ordinary vector u. -/
def UnmarkedSupport (u : I → ℝ) : Prop :=
  ∀ i, u i ≠ 0 → ∃ k < D.n, D.Top k (D.raw i) ∧ D.owner k = none

def FirstTarget : Prop :=
  ∀ (u : I → ℝ) (r t w : J → ℝ), D.UnmarkedSupport u →
    (∀ j, 0 ≤ w j) → D.PriceVector u r t w

omit [Fintype I] [Fintype J] in
theorem orient_correct (p : I → ℝ) (j : J) :
    p (D.pos (D.orient p) j)-p (D.neg (D.orient p) j) =
      |p (D.p j)-p (D.v j)| := by
  by_cases h : p (D.v j) ≤ p (D.p j)
  · simp [pos,neg,slot,orient,h,abs_of_nonneg (sub_nonneg.mpr h)]
  · simp [pos,neg,slot,orient,h,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]

omit [Fintype I] [Fintype J] in
theorem oriented_mark (σ : J → Bool) : marked D.raw (D.pos σ) (D.neg σ) = D.mark :=
  funext (fun j => D.partner j (σ j))

theorem first_eq (u : I → ℝ) (r t w : J → ℝ) (x : Mask A) (p : I → ℝ) :
    D.firstValue u r t w x p =
      linearPrice D.raw (D.pos (D.orient p)) (D.neg (D.orient p)) x (D.ordinary u r t) w p := by
  simp only [linearPrice,D.oriented_mark,D.orient_correct,firstValue]

theorem val_eq (u : I → ℝ) (r t w : J → ℝ) (σ : J → Bool) (y : Mask A) :
    score (augmented D.raw (D.pos σ) (D.neg σ)) (Sum.elim (D.ordinary u r t) w) y =
      D.val u r t w y := by
  simp only [val,evaluation,score,Fintype.sum_sum_type,augmented,D.oriented_mark,
    Sum.elim_inl,Sum.elim_inr,ordinary,add_mul,sum_add_distrib,collect_sum]
  simp only [value,slot,↓reduceIte,Bool.false_eq_true]
  ring

variable {X E : Type} [Fintype X] [Fintype E] {G : MGraph X E} {edge : E ↪ I}

theorem price_maximize (hg : Cographic G edge D.raw)
    (u : I → ℝ) (r t w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (x : Mask A) (p : I → ℝ) (hp : CutConstraints D.raw p) :
    ∃ y : Mask A, D.firstValue u r t w x p ≤ D.val u r t w y := by
  rw [D.first_eq]
  obtain ⟨y,hy⟩ := first_comparison hg (D.pos (D.orient p)) (D.neg (D.orient p))
    x (D.ordinary u r t) w hw hp
  rw [D.val_eq,D.val_eq] at hy
  rcases le_total (D.val u r t w y) (D.val u r t w (x+y)) with h|h
  · exact ⟨x+y,by linarith only [hy,h]⟩
  · exact ⟨y,by linarith only [hy,h]⟩

theorem projection_of_vector (hg : Cographic G edge D.raw)
    (hh : D.Distinct) (complete : D.Coordinates)
    (u : I → ℝ) (r t w : J → ℝ)
    (hu : D.UnmarkedSupport u) (hw : ∀ j, 0 ≤ w j) (h₁ : D.PriceVector u r t w) :
    ∃ y : Mask A, Cover.pHat*D.evaluation u r t w (fun _ => 1) ≤ D.val u r t w y := by
  obtain ⟨x,p,hp,h₁⟩ := h₁
  obtain ⟨y₁,hy₁⟩ := D.price_maximize hg u r t w hw x p hp
  obtain ⟨y₂,hy₂⟩ := D.second_comparison hg hh complete u r t w hu
  obtain ⟨y₃,hy₃⟩ := D.third_comparison hg hh complete u r t w hu
  change D.uniformValue u r t w ≤ D.val u r t w y₂ at hy₂
  change D.third u r t w ≤ D.val u r t w y₃ at hy₃
  by_contra! h
  unfold required V T at h₁
  linarith only [h₁,hy₁,hy₂,hy₃,h y₁,h y₂,h y₃]

section Cover
omit [Fintype X] [Fintype E]

variable {M K : Type} {R : Cover.Rows M K A}

abbrev Locations (I J : Type) := I ⊕ J ⊕ J ⊕ J

def read : Locations I J → A :=
  Sum.elim D.raw (Sum.elim (fun j => D.value j true) (Sum.elim (fun j => D.value j false) D.mark))

def admissible : Locations I J → Prop
  | .inl i => ∃ k < D.n, D.Top k (D.raw i) ∧ D.owner k = none
  | .inr _ => True

/-- Nonzero ordinary rows have either unmarked top or one of the two
slot values at an owner. Extra marks are precisely represented by the
chosen owners. Repetitions of ordinary rows are allowed. -/
structure Enumerates (R : Cover.Rows M K A) : Prop where
  ordinary : ∀ a, a ≠ 0 → R.Ordinary a →
    (∃ i, D.raw i = a ∧ ∃ k < D.n, D.Top k a ∧ D.owner k = none) ∨
    ∃ j b, D.value j b = a
  marks : ∀ i, R.mark i ≠ 0 → ¬ R.Ordinary (R.mark i) → ∃ j, D.mark j = R.mark i
  extra : ∀ j, ¬ R.Ordinary (D.mark j)

omit [Fintype I] [Fintype J] in
theorem locate (h : D.Enumerates R) (f : A → ℝ)
    (hz : ∀ a, ¬ R.Ordinary a → (∀ i, R.mark i ≠ a) → f a = 0)
    (a : A) (hn : a ≠ 0) (hf : f a ≠ 0) :
    ∃ i : Locations I J, D.read i = a ∧ D.admissible i := by
  by_cases ho : R.Ordinary a
  · rcases h.ordinary a hn ho with ⟨i,hi,ht⟩|⟨j,b,hj⟩
    · subst a; exact ⟨.inl i,rfl,ht⟩
    · cases b
      · exact ⟨.inr (.inr (.inl j)),hj,True.intro⟩
      · exact ⟨.inr (.inl j),hj,True.intro⟩
  · have he : ¬∀ i, R.mark i ≠ a := fun e => hf (hz a ho e)
    push Not at he
    obtain ⟨i,rfl⟩ := he
    obtain ⟨j,hj⟩ := h.marks i hn ho
    exact ⟨.inr (.inr (.inr j)),hj,True.intro⟩

variable [Fintype A] [DecidableEq A]

theorem split_weights (h : D.Enumerates R) (f : A → ℝ)
    (hn : ∀ a, ¬R.Ordinary a → 0 ≤ f a)
    (hz : ∀ a, ¬ R.Ordinary a → (∀ i, R.mark i ≠ a) → f a = 0) :
    ∃ (u : I → ℝ) (r t w : J → ℝ), D.UnmarkedSupport u ∧ (∀ j, 0 ≤ w j) ∧
      ∀ g : A → ℝ, (∑ a ∈ univ.erase 0, f a * g a) = D.evaluation u r t w g := by
  let S := (univ.erase (0:A)).filter (fun a => f a ≠ 0)
  have loc (a : S) := D.locate h f hz a (mem_erase.mp (mem_filter.mp a.2).1).1
    (mem_filter.mp a.2).2
  choose pick hread hvalid using loc
  let W := collect pick (fun a : S => f a)
  refine ⟨fun i => W (.inl i),fun j => W (.inr (.inl j)),
    fun j => W (.inr (.inr (.inl j))),fun j => W (.inr (.inr (.inr j))),?_,?_,?_⟩
  · intro i hu
    change D.admissible (.inl i)
    by_contra bad
    apply hu
    apply sum_eq_zero
    intro a _
    split
    next he => exact (bad (he ▸ hvalid a)).elim
    next => rfl
  · intro j
    apply sum_nonneg
    intro a _
    split
    next he =>
      apply hn
      have e : D.mark j = (a : A) := by
        have eq := hread a
        rw [he] at eq
        exact eq
      rw [← e]
      exact h.extra j
    next => exact le_rfl
  · intro g
    have eq : (∑ a ∈ univ.erase 0, f a * g a) = ∑ a : S, f a * g (D.read (pick a)) := by
      calc
        _ = ∑ a ∈ S, f a*g a := by
          symm
          apply sum_subset (filter_subset _ _)
          intro a ha hb
          have h0 : f a = 0 := by by_contra h'; exact hb (mem_filter.mpr ⟨ha,h'⟩)
          rw [h0,zero_mul]
        _ = ∑ a : S, f a*g a := (Finset.sum_attach S (fun a => f a*g a)).symm
        _ = _ := sum_congr rfl fun a _ => by rw [hread]
    have hc := collect_sum pick (fun a : S => f a) (fun i => g (D.read i))
    rw [eq,← hc]
    simp only [Fintype.sum_sum_type,read,Sum.elim_inl,Sum.elim_inr,evaluation,W,sum_add_distrib]
    ring

end Cover

theorem projection_of_first {M K L : Type} [Fintype L] [DecidableEq L]
    (B : System I J (L → F)) {R : Cover.Rows M K (L → F)}
    (hg : Cographic G edge B.raw) (hh : B.Distinct) (complete : B.Coordinates)
    (hr : B.Enumerates R) (hfirst : B.FirstTarget) :
    Cover.Projection R (Cover.mask Extra.column) := by
  intro f hn hz
  obtain ⟨u,r,t,w,hu,hw,he⟩ := B.split_weights hr f hn hz
  obtain ⟨y,hy⟩ := B.projection_of_vector hg hh complete u r t w hu hw
    (hfirst u r t w hu hw)
  obtain ⟨l,hl⟩ := Extra.realize y
  have htot := he (fun _ => 1)
  simp only [mul_one] at htot
  refine ⟨l,?_⟩
  have ht : (fun a => Cover.bit (Cover.mask Extra.column l a)) = (fun a => bit (y a)) := by
    ext a
    by_cases h : y a = 1 <;> simp [hl,Cover.bit,bit,h]
  rw [htot,he (fun a => Cover.bit (Cover.mask Extra.column l a)),ht]
  exact hy

end System
end Reservations.Selection
