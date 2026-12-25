import CloudSecondCross
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

variable {i j k l : J} {a d : A} {n m : ℕ} {f : Mask A → ℝ}

variable {b c e : Bool}

def screen (D : System I J A) (i k l : J) (L : Submodule F A) : ℝ :=
  ind (D.mark i ∉ L ∧ D.mark k ∉ L ∧
    ¬(D.Top (D.ht l) (D.mark i) ∧ D.mark l ∈ L ∧ D.mark i + D.value l true ∈ L))

def low (C : Source D) (k : J) (z : Outcome J A) := D.LR (C.rule z) z.x z.s (D.ht k)

theorem screen_known (C : Source D) (i k l : J) :
    Knows C (D.ht k) 4 (fun z => screen D i k l (low C k z)) := by
  let U := [D.mark i,D.mark k,D.mark l,D.mark i+D.value l true]
  refine ⟨U.map (beforeTest D k),by simp [U],?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have hs : Short D widthLimit a := by
      simp only [U,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact (Short.mark D _).mono (by decide)
      · exact (Short.mark D _).mono (by decide)
      · exact (Short.mark D _).mono (by decide)
      exact ((Short.mark D i).add (Short.value D l true)).mono (by decide)
    unfold beforeTest
    split
    · exact ⟨hs,by assumption⟩
    trivial
  intro x y h
  have same (v : A) (hv : v ∈ U) : v ∈ low C k x ↔ v ∈ low C k y :=
    before_iff (h _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
  simp only [screen,same (D.mark i) (by simp [U]),same (D.mark k) (by simp [U]),
    same (D.mark l) (by simp [U]),same (D.mark i + D.value l true) (by simp [U])]

theorem low_flip (C : Source D) (h : D.ht k ≤ D.ht i) (z : Outcome J A) :
    low C k {z with s := Selection.flip i z.s} = low C k z :=
  D.LR_flip_le (C.rule z) z.x z.s i h

theorem screen_pass (C : Source D) (hki : D.ht k < D.ht i)
    (ht : D.Top (D.ht i) a) (hk : ∀ b, D.Top (D.ht k) (a+D.value i b)) (l : J)
    (z : Outcome J A) (h : C.inSpan z a) :
    screen D i k l (low C k z) = 1 := by
  obtain ⟨⟨_,hi,hR⟩,hr⟩ := (D.entryR _ _ _ i ht).mp h
  have hv := (D.stableR _ _ _ (D.translate i ht (z.s i)) (D.bound i).le).mpr hr
  obtain ⟨⟨_,hk',_⟩,_⟩ := (D.entryR _ _ _ k (hk _)).mp hv
  unfold screen
  apply ite_eq_left
  refine ⟨fun e => hi (D.LR_mono _ _ _ hki.le e),hk',?_⟩
  rintro ⟨htl,hl,ha⟩
  apply hR.1 {D.mark l,D.mark i+D.value l true} (D.mem_common.mpr (.inl ⟨l,htl,rfl⟩))
  intro v hv'
  apply D.LR_mono _ _ _ hki.le
  rcases mem_insert.mp hv' with rfl|h'
  · exact hl
  rw [mem_singleton.mp h'];exact ha

theorem screen_count (C : Source D) (hlk : D.ht l < D.ht k)
    (he : a+D.value i b+D.value k c = D.value l e) (hz : D.mark l = D.mark i + D.mark k)
    (hm : D.Top m (D.mark i)) (z : Outcome J A) :
    screen D i k l (low C k z) * D.cnt (low C k z) a i k ≤
      1 - ind (C.inSpan z (D.mark l)) +
        (if D.ht l < m then 2 * ind (C.inSpan z (D.mark l)) *
          ind (C.inSpan z (D.value l e + D.mark i)) else 0) := by
  let L := low C k z
  have hl : C.inSpan z (D.mark l) ↔ D.mark l ∈ L :=
    D.stableR _ _ _ (fun t ht => D.mark_lower l _ (hlk.le.trans ht)) (D.bound k).le
  rw [screen,ind]
  split
  · next h =>
    rw [one_mul]
    obtain ⟨hi,hk,hbad⟩ := h
    by_cases s : C.inSpan z (D.mark l)
    · have hL := hl.mp s
      have h2 := D.cnt_exc (C.rule z) z.x z.s hlk he hz hL
      rw [show ind (C.inSpan z (D.mark l)) = 1 by simp [ind,s],sub_self,zero_add]
      refine h2.trans ?_
      split
      · rw [mul_one]
        exact mul_le_mul_of_nonneg_left (ind_imp (fun e => D.LR_mono _ _ _ (D.bound k).le e))
          (by norm_num)
      next hge =>
        suffices hq : D.value l e + D.mark i ∉ L by
          change 2 * ind (D.value l e + D.mark i ∈ L) ≤ 0
          simp [ind,hq]
        intro hq
        rcases (le_of_not_gt hge).eq_or_lt with eq|lt
        · apply hbad
          refine ⟨eq ▸ hm,hL,?_⟩
          cases e
          · have hh := L.add_mem hq hL
            rwa [show D.value l false + D.mark i + D.mark l = D.mark i + D.value l true by
              rw [← D.partner l false]
              calc D.value l false + D.mark i + (D.value l false + D.value l (!false))
                  = D.mark i + D.value l (!false) + (D.value l false + D.value l false) := by abel
                _ = D.mark i + D.value l true := by rw [double_zero,add_zero]; rfl] at hh
          rw [add_comm];exact hq
        · have ht : D.Top (D.ht l) (D.value l e + D.mark i) := by
            rw [add_comm];exact D.top_add_lt hm (D.top l e) lt
          exact D.out_of_skippedR _ _ _ l hlk hL ht hq
    have ne : D.mark i + D.mark k ∉ L := by rw [← hz];exact fun h => s (hl.mpr h)
    simpa [ind,s] using D.cnt_le_one L a i k hi hk ne
  · rw [zero_mul]
    apply add_nonneg (sub_nonneg.mpr (ind_le_one _))
    split
    · exact mul_nonneg (mul_nonneg (by norm_num) (ind_nonneg _)) (ind_nonneg _)
    exact le_rfl

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.screen_count
#print axioms Reservations.Paper.Fair.Search.Select.screen_pass
#print axioms Reservations.Paper.Fair.Search.Select.screen_known

