import Reservations.Conditioned

/-!
# Conditional separation of internal scores and exterior counts

Factorization for indicator events implies factorization for arbitrary
functions of the two finite edge sets. This version also supports
functions which are given only on samples and are constant on fibers.
-/
noncomputable section
namespace Reservations.Exterior.Trees
open TSPGap Finset Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1500000

variable {n : ℕ} {y : Vec n} {P : Finset (Fin n)}

theorem change_law {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] (p : Law A) (q : Law B) (f : A → C) (g : B → C)
    (h : ∀ v, p.avg (fun i => if f i = v then (1:ℝ) else 0) =
      q.avg (fun i => if g i = v then (1:ℝ) else 0)) (s : C → ℝ) :
    p.avg (fun i => s (f i)) = q.avg (fun i => s (g i)) := by
  have expand {X : Type} [Fintype X] (r : Law X) (u : X → C) :
      r.avg (fun i => s (u i)) =
        ∑ v, s v * r.avg (fun i => if u i = v then (1:ℝ) else 0) := by
    let F := fun (v : C) (i : X) => s v * if u i = v then (1:ℝ) else 0
    have eq (i) : s (u i) = ∑ v, F v i := by simp [F,mul_ite]
    rw [funext eq,r.avg_sum univ F]
    exact sum_congr rfl fun v _ => r.avg_smul _ _
  rw [expand p f,expand q g]
  exact sum_congr rfl fun v _ => by rw [h]

theorem separated (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (hp : 0 < μ.probEvent (InducesTreeOn P))
    (f : Sample n → Sample n → ℝ)
    (hin : ∀ S T, insidePart P S.val = insidePart P T.val → ∀ R, f S R = f T R)
    (hout : ∀ S T, outsidePart P S.val = outsidePart P T.val → ∀ R, f R S = f R T) :
    (onRegion μ P hp).avg (fun T => f T T) =
      (onRegion μ P hp).avg (fun T => (onRegion μ P hp).avg (f T)) := by
  let q := onRegion μ P hp
  let A := Finset (Edge n) × Finset (Edge n)
  let key := fun S : Sample n => fun T : Sample n => (insidePart P S.val,outsidePart P T.val)
  let F := fun u : A => if h : ∃ p : Sample n × Sample n, key p.1 p.2 = u then
    f h.choose.1 h.choose.2 else 0
  have eq (S T) : F (key S T) = f S T := by
    have ex : ∃ p : Sample n × Sample n, key p.1 p.2 = key S T := ⟨(S,T),rfl⟩
    unfold F
    rw [dite_eq_left ex]
    exact (hin _ S (congrArg Prod.fst ex.choose_spec) _).trans
      (hout _ T (congrArg Prod.snd ex.choose_spec) _)
  have dist (u : A) :
      q.avg (fun T => if key T T = u then (1:ℝ) else 0) =
      (joint q q).avg (fun p => if key p.1 p.2 = u then (1:ℝ) else 0) := by
    obtain ⟨a,b⟩ := u
    let X := fun S => insidePart P S = a
    let Y := fun S => outsidePart P S = b
    have hx : InsideDetermined P X := by intro S T h; unfold X; rw [h]
    have hy : OutsideDetermined P Y := by intro S T h; unfold Y; rw [h]
    let I := fun T : Sample n => if X T.val then (1:ℝ) else 0
    let J := fun T : Sample n => if Y T.val then (1:ℝ) else 0
    have h (S T : Sample n) :
        (if key S T = (a,b) then (1:ℝ) else 0) = I S * J T := by
      by_cases hX : X S.val <;> by_cases hY : Y T.val <;>
        simp [I,J,hX,hY,key,X,Y] at *
    have hi : q.avg I = μ.probEvent (fun T => X T ∧ InducesTreeOn P T) /
        μ.probEvent (InducesTreeOn P) := onRegion_event μ P hp X
    have hj : q.avg J = μ.probEvent (fun T => Y T ∧ InducesTreeOn P T) /
        μ.probEvent (InducesTreeOn P) := onRegion_event μ P hp Y
    have hd (T : Sample n) : (if key T T = (a,b) then (1:ℝ) else 0) =
        if X T.val ∧ Y T.val then (1:ℝ) else 0 := by simp [key,X,Y]
    have hleft : q.avg (fun T => if key T T = (a,b) then (1:ℝ) else 0) = q.avg I * q.avg J := by
      rw [funext hd,hi,hj]
      refine (onRegion_event μ P hp (fun T => X T ∧ Y T)).trans ?_
      simp only [and_assoc]
      exact hμ.condIndep P X Y hx hy hp
    rw [hleft,joint_avg]
    simp_rw [h]
    simp only [Law.avg_smul,Law.avg_mul_const]
  have statement := change_law q (joint q q) (fun T => key T T)
    (fun p => key p.1 p.2) dist F
  rw [joint_avg] at statement
  simp only [eq] at statement
  exact statement

end Reservations.Exterior.Trees
