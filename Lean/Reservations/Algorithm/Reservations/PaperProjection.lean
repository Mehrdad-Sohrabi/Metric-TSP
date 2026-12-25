import Reservations.PaperTransfer
import Reservations.SignedInput

/-!
# Three comparisons on the same purchased rows

The second functional now uses the selective deletion tests and their
designation-specific averaged gains. The first functional uses the
matching transfers. The third uses the biased mask. No derandomization
or running time conclusion is made here.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1900000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

def DonorMeans : Prop :=
  ∀ (u : I → ℝ) (r t : J → ℝ), D.UnmarkedSupport u → D.Single u →
    ∃ P : Plan J A, D.Donors P u ∧
      ∀ j, ∃ (p : D.Profile j) (e k : ℝ), M.Seed P j p e k (r j) (t j)

variable [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I}

theorem combine (hg : Cographic G edge D.raw) (hh : D.Distinct) (g : D.Regular)
    (src : M.DonorMeans) (u : I → ℝ) (r t m : J → ℝ)
    (hu : D.UnmarkedSupport u) (hs : D.Single u) (hm : ∀ j, 0 ≤ m j) :
    ∃ y : Mask A, Cover.pHat*D.evaluation u r t m (fun _ => 1) ≤ D.val u r t m y := by
  obtain ⟨P,hP,h₀⟩ := src u r t hu hs
  choose p e k hseed using h₀
  let target := fun j => M.level j (p j).rates (e j) (m j) (r j) (t j)
  have eq (j) : target j = M.level j (p j).rates (e j) (m j) (r j) (t j) := rfl
  let Q := D.enhance P (D.augment P target)
  have hQ : D.Donors Q u := D.enhance_ok hh hu hP
    (fun j b => ((hseed j).adjust (m j) (eq j) b).1)
  have prices (j) := M.paid_owner (p j).calibrated (p j).checked (hseed j).allowance
    (hm j) ((hseed j).lifted hh (m j) (eq j))
  obtain ⟨x,s,hx⟩ := D.mean_max (fun x s => D.firstValue u r t m x ((Q x s).row ∘ D.raw))
  rw [D.donor_means hQ hh g hu] at hx
  obtain ⟨y₁,hy₁⟩ := D.price_maximize hg u r t m hm x _
    ((Q x s).constraints D (hQ.localTests x s) g hh)
  have : Nonempty Ω := by
    by_contra! h
    have h₁ := M.unit
    simp at h₁
  obtain ⟨y₂,hy₂⟩ := D.second_comparisonP hg hh g.complete M.w M.nonnegative M.unit
    (fun ω => D.paperRule (M.tests ω)) M.sound u r t m hu
  obtain ⟨y₃,hy₃⟩ := D.third_comparison hg hh g.complete u r t m hu
  change (∑ i, u i * (7/12)) + (∑ j, M.second j (m j) (r j) (t j)) ≤
    D.val u r t m y₂ at hy₂
  change D.third u r t m ≤ D.val u r t m y₃ at hy₃
  have ordinary := sum_le_sum (s := univ) (fun i _ => ordinary_budget (u i))
  have owners := sum_le_sum (s := univ) (fun j _ => prices j)
  simp only [sum_sub_distrib,← mul_sum] at ordinary owners
  have screen : (1+T+V)*Cover.pHat*D.evaluation u r t m (fun _ => 1) ≤
      D.val u r t m y₁ + T*D.val u r t m y₂ + V*D.val u r t m y₃ := by
    unfold evaluation
    simp only [mul_one]
    unfold third at hy₃
    have hp := hx.trans hy₁
    unfold Q at hp
    linarith only [hp,ordinary,owners,
      mul_le_mul_of_nonneg_left hy₂ (show 0 ≤ T by norm_num [T]),
      mul_le_mul_of_nonneg_left hy₃ (show 0 ≤ V by norm_num [V])]
  by_contra! bad
  unfold T V at screen
  linarith only [screen,bad y₁,bad y₂,bad y₃]

theorem projection {B K L : Type} [Fintype L] [DecidableEq L]
    {S : System I J (L → F)} (N : S.SelectiveScan Ω) {R : Cover.Rows B K (L → F)}
    (hg : Cographic G edge S.raw) (hh : S.Distinct) (g : S.Regular)
    (hr : S.Enumerates R) (src : N.DonorMeans) :
    Cover.Projection R (Cover.mask Extra.column) := by
  intro f hn hz
  obtain ⟨u,r,t,w,hu,hw,he⟩ := S.split_weights hr f hn hz
  obtain ⟨v,hv,hs,ev⟩ := S.coalesce u hu
  obtain ⟨y,hy⟩ := N.combine hg hh g src v r t w hs hv hw
  obtain ⟨l,hl⟩ := Extra.realize y
  have htot := he (fun _ => 1)
  simp only [mul_one] at htot
  refine ⟨l,?_⟩
  have ht : (fun a => Cover.bit (Cover.mask Extra.column l a)) = (fun a => bit (y a)) := by
    ext a
    by_cases h : y a = 1 <;> simp [hl,Cover.bit,bit,h]
  rw [htot,he (fun a => Cover.bit (Cover.mask Extra.column l a)),ht]
  unfold val evaluation at hy
  rwa [ev (fun _ => 1) (fun _ _ _ => rfl),
    ev (fun i => bit (y (S.raw i))) (fun i j e => by rw [e])] at hy

end Reservations.Selection.System.SelectiveScan

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {I K E Ω : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx) [Fintype Ω]

theorem selective_signed (span : Spans G Set.univ) (cut : A.Elementary f)
    (del : A.basis.Deletable) (M : o.system.SelectiveScan Ω) (src : M.DonorMeans) :
    A.SignedOK f := by
  apply A.forget
  rw [← extra_column]
  exact M.projection (A.system_cographic o span cut) (A.system_distinct o del cut)
    (A.regular o span cut) (A.enumerates o span cut) src

end Reservations.Cover.CycleTree.Physical
