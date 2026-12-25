import Reservations.SiteNextAdmission
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Reversing the tested member only at a specified set of connectors.
The second link and its alternative change places. Every old cut
crossing of a prefix is retained by the triangle at its first crossing. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Rotation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}
section Prefix
variable {N M : ℕ} (P : Plan N M) (S : Finset (Fin M))

def second (i : Fin M) := if i ∈ S then P.alt i else P.b i

theorem preserves (J : Finset (Fin M))
    (closed : ∀ i ∈ J, ∀ j, j < i → j ∈ J) :
    Preserves (P.G + copies J P.a + copies J P.b)
      (P.G + copies J P.a + copies J (second P S)) := by
  intro A miss
  have g : ∀ e ∈ P.G, e ∉ cutEdges A :=
    fun e he => miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl he))))
  have pair : ∀ i ∈ J, P.a i ∉ cutEdges A :=
    fun i hi => miss _ (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,hi,rfl⟩)))))
  have skip : ∀ i ∈ J, second P S i ∉ cutEdges A :=
    fun i hi => miss _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,hi,rfl⟩)))
  intro e he cross
  simp only [Multiset.mem_add,mem_copies] at he
  rcases he with (he|⟨j,hj,rfl⟩)|⟨j,hj,rfl⟩
  · exact g _ he cross
  · exact pair _ hj cross
  let R := J.filter fun i => P.b i ∈ cutEdges A
  have ne : R.Nonempty := ⟨j,mem_filter.mpr ⟨hj,cross⟩⟩
  obtain ⟨i,hi,low⟩ := exists_min_image R id ne
  obtain ⟨inJ,bi⟩ := mem_filter.mp hi
  have prev : ∀ f ∈ before P.G P.a P.b i, f ∉ cutEdges A := by
    intro f hf
    simp only [before,Multiset.mem_add,mem_copies] at hf
    rcases hf with (hf|⟨r,hr,rfl⟩)|⟨r,hr,rfl⟩
    · exact g _ hf
    · exact pair _ (closed i inJ r (mem_Iio.mp hr))
    · exact fun h => not_le.mpr (mem_Iio.mp hr)
        (low _ (mem_filter.mpr ⟨closed i inJ r (mem_Iio.mp hr),h⟩))
  have avoid := skip i inJ
  unfold second at avoid
  split at avoid
  · obtain ⟨a,b,c⟩ := P.parts i
    exact avoid (triangle_test a b c prev (P.pair i) (P.second i)
      (P.allowed i _ (P.cheap i)) (.inr ⟨bi,pair i inJ⟩))
  · exact avoid bi

theorem joined (i : Fin M) :
    Joined (before P.G P.a (second P S) i) (P.U i) ∧
    Joined (before P.G P.a (second P S) i) (P.W i) ∧
    Joined (before P.G P.a (second P S) i) (P.C i) := by
  have h : Preserves (before P.G P.a P.b i) (before P.G P.a (second P S) i) :=
    preserves P S (Iio i) (fun _ h _ lt => mem_Iio.mpr (lt.trans (mem_Iio.mp h)))
  exact ⟨h.joined (P.parts i).1,h.joined (P.parts i).2.1,h.joined (P.parts i).2.2⟩
end Prefix

def plan (W : Realized L T) (F : Finset (Fin L.m)) : Plan (n+1) L.m where
  G := W.plan.G
  a := W.plan.a
  b := second W.plan F
  alt := fun i => if i ∈ F then W.plan.b i else W.plan.alt i
  U := fun i => if i ∈ F then W.plan.W i else W.plan.U i
  W := fun i => if i ∈ F then W.plan.U i else W.plan.W i
  C := W.plan.C
  S := fun i => if i ∈ F then {W.plan.b i} else W.plan.S i
  uv := by
    intro i
    by_cases hi : i ∈ F
    · simpa only [if_pos hi] using (W.plan.uv i).symm
    · simpa only [if_neg hi] using W.plan.uv i
  uc := by intro i; split; exact W.plan.wc i; exact W.plan.uc i
  wc := by intro i; split; exact W.plan.uc i; exact W.plan.wc i
  pair := by
    intro i
    by_cases hi : i ∈ F
    · simp only [if_pos hi]
      obtain ⟨u,hu,v,hv,h⟩ := W.plan.pair i
      exact ⟨v,hv,u,hu,h.trans Sym2.eq_swap⟩
    · simpa only [if_neg hi] using W.plan.pair i
  second := by
    intro i
    by_cases hi : i ∈ F
    · simpa only [second,if_pos hi] using W.plan.allowed i _ (W.plan.cheap i)
    · simpa only [second,if_neg hi] using W.plan.second i
  allowed := by
    intro i e he
    by_cases hi : i ∈ F
    · simp only [if_pos hi,mem_singleton] at he ⊢
      rw [he]
      exact W.plan.second i
    · simp only [if_neg hi] at he ⊢
      exact W.plan.allowed i e he
  cheap := by
    intro i
    by_cases hi : i ∈ F
    · simp only [if_pos hi,mem_singleton]
    · simpa only [if_neg hi] using W.plan.cheap i
  earlier := by
    intro i j h
    have endj : (if j ∈ F then W.plan.W j else W.plan.U j) ∈ (L.step j).ends := by
      split; exact W.W_end j; exact W.U_end j
    obtain ⟨ha,hb,hc⟩ := W.labels_below h endj
    refine ⟨ha,?_⟩
    unfold second
    by_cases hi : i ∈ F
    · rw [ite_eq_left hi]; exact hc
    rw [ite_eq_right hi]; exact hb
  parts := by
    intro i
    obtain ⟨a,b,c⟩ := joined W.plan F i
    by_cases hi : i ∈ F
    · simp only [if_pos hi]
      exact ⟨b,a,c⟩
    · simp only [if_neg hi]
      exact ⟨a,b,c⟩
  loopless := W.plan.loopless
  connected := (preserves W.plan F univ (fun _ _ _ _ => mem_univ _)).connected W.plan.connected

theorem rotated (W : Realized L T) (hi : i ∈ F) :
    (plan W F).U i = L.V i ∧ (plan W F).W i = L.U i ∧
    (plan W F).b i = W.plan.alt i ∧ (plan W F).alt i = W.plan.b i := by
  simp only [plan,second,if_pos hi,W.left,W.right,and_self]

theorem untouched (W : Realized L T) (hi : i ∉ F) (y : Vec (n+1)) :
    (plan W F).b i = W.plan.b i ∧
      (plan W F).oldIncome x y i = W.plan.oldIncome x y i := by
  simp only [plan,second,oldIncome,Plan.rate,if_neg hi,and_self]

end Reservations.Assembly.Discount.Cutoff.Rotation
#print axioms Reservations.Assembly.Discount.Cutoff.Rotation.plan
