import CloudCoverFairDepends
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The mean of an indicator determined by k responses is a multiple
of 2⁻ᵏ even for dependent responses. The proof expands a character
weighted average one response at a time. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 8500

def Dyadic (k : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (2:ℝ)^k*x = z

namespace Dyadic
variable {k d : ℕ} {x y : ℝ}

theorem zero (k : ℕ) : Dyadic k 0 := ⟨0,by simp⟩

theorem one (k : ℕ) : Dyadic k 1 := ⟨2^k,by simp⟩

theorem add (hx : Dyadic k x) (hy : Dyadic k y) : Dyadic k (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [mul_add,ha,hb,Int.cast_add]⟩

theorem neg (hx : Dyadic k x) : Dyadic k (-x) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨-a,by rw [mul_neg,ha,Int.cast_neg]⟩

theorem half (hx : Dyadic k x) : Dyadic (k+1) (x/2) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,by rw [← ha,pow_succ];ring⟩

theorem mono (hx : Dyadic k x) (le : k ≤ d) : Dyadic d x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨a,ha⟩ := hx
  exact ⟨a*2^m,by rw [pow_add,mul_right_comm,ha];norm_cast⟩

end Dyadic

variable {n k : ℕ} {L : Rows} {E : (Bits → ℝ) → ℝ}

theorem Law.dyadic (h : Law n L k E) (U : Rows) (hU : ∀ r ∈ U, r ∈ L)
    {j : ℕ} (hk : U.length + j ≤ k)
    (t : Bits) (ht : t ∈ combinations n L j) (f : List Bool → ℝ)
    (hf : ∀ z, Dyadic j (f z)) :
    Dyadic k (E (fun x => char n t x * f (answer n U x))) := by
  induction U generalizing j t f with
  | nil =>
    have le : j ≤ k := by simpa using hk
    have eq : (fun x => char n t x * f (answer n [] x)) = (fun x => f [] * char n t x) :=
      funext fun _ => mul_comm _ _
    rw [eq,h.mul,h.fair _ (included_le ht le)]
    split
    · rw [mul_one]
      exact (hf []).mono le
    rw [mul_zero]
    exact Dyadic.zero k
  | cons r T ih =>
    have sub : ∀ a ∈ T, a ∈ L := fun a ha => hU a (by simp [ha])
    have hm : xorBits n r t ∈ combinations n L (j+1) := by
      rw [combinations]
      exact List.mem_flatMap.mpr ⟨r,List.mem_cons_of_mem _ (hU _ List.mem_cons_self),
        List.mem_map.mpr ⟨t,ht,rfl⟩⟩
    simp only [List.length_cons] at hk
    rw [expand,h.add]
    exact (ih sub (j:=j+1) (by omega) _ (included_le ht (Nat.le_succ j))
      (fun a => (f (false::a)+f (true::a))/2) (fun a => ((hf _).add (hf _)).half)).add
      (ih sub (by omega) _ hm (fun a => (f (false::a)-f (true::a))/2)
        (fun a => by rw [sub_eq_add_neg]; exact ((hf _).add (hf _).neg).half))

theorem Law.grid (h : Law n L k E) {f : Bits → ℝ}
    (hf : Local n L k f) (hi : ∀ x, Dyadic 0 (f x)) : Dyadic k (E f) := by
  obtain ⟨U,hU,hk,loc⟩ := hf
  let g := fun z : List Bool => if e : ∃ x, answer n U x = z then f e.choose else 0
  have hg (z) : Dyadic 0 (g z) := by
    unfold g
    split
    · exact hi _
    exact Dyadic.zero _
  have eq : (fun x => char n [] x * g (answer n U x)) = f := by
    funext x
    have hx : ∃ y, answer n U y = answer n U x := ⟨x,rfl⟩
    simp only [char_empty,one_mul,g,dite_eq_left hx]
    exact loc _ _ hx.choose_spec
  have hu := h.dyadic U hU (j:=0) hk [] (by simp [combinations]) g hg
  rwa [eq] at hu

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {p : Mask A → (J → Bool) → Prop}

theorem Depends.dyadic (hp : Depends D k p) : Dyadic k (D.mean (fun x s => ind (p x s))) := by
  obtain ⟨S,U,sz,h⟩ := hp
  let m := Fintype.card J
  let e : J ≃ Fin m := Fintype.equivFin J
  let L := S.toList.map (query D) ++ U.toList.map (fun j => [D.n+(e j).val])
  let f : Draw J A := fun x s => ind (p x s)
  have localf : Local (D.n+m) L k (decode D e f) := by
    refine ⟨L,fun _ hi => hi,by simpa [L] using sz,?_⟩
    intro a b eq
    apply congrArg ind
    apply h
    · intro i hi
      have ha := answer_eq eq (query D i)
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)))
      rw [eval_query D (m:=m),eval_query D (m:=m),ha]
    intro j hj
    rw [eval_coin,eval_coin]
    exact answer_eq eq _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,mem_toList.mpr hj,rfl⟩)))
  rw [mean_full D e]
  apply ((both_symmetric _ e).law L k).grid localf
  intro a
  simp only [decode,f,ind]
  split
  · exact Dyadic.one _
  exact Dyadic.zero _

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.Depends.dyadic
