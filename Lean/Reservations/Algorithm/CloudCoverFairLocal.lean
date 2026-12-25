import CloudCoverFairCharacters
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every local function of at most k listed linear queries has
its true mean on the explicit list, including dependent queries.
Linearity then treats sums over all owners, without a dependence
bound on the total number of queries used in the sum. -/
noncomputable section
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1300000
set_option maxRecDepth 7900

structure Law (n : ℕ) (L : Rows) (k : ℕ) (E : (Bits → ℝ) → ℝ) : Prop where
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ c f, E (fun x => c * f x) = c * E f
  fair : ∀ t ∈ combinations n L k, E (char n t) = if t = [] then 1 else 0

theorem sample_law (n : ℕ) (L : Rows) (k : ℕ) :
    Law n L k (average (sample n L k)) :=
  ⟨average_add _,average_mul _,average_char⟩

def answer (n : ℕ) (U : Rows) (x : Bits) := U.map (eval n x)

def Local (n : ℕ) (L : Rows) (k : ℕ) (f : Bits → ℝ) : Prop :=
  ∃ U : Rows, (∀ t ∈ U, t ∈ L) ∧ U.length ≤ k ∧
    ∀ x y, answer n U x = answer n U y → f x = f y

variable {n k : ℕ} {L : Rows} {E E' : (Bits → ℝ) → ℝ}

theorem expand (n : ℕ) (r t : Bits) (T : Rows) (f : List Bool → ℝ) :
    (fun x => char n t x * f (answer n (r::T) x)) =
    (fun x => char n t x * ((f (false :: answer n T x)+f (true :: answer n T x))/2) +
      char n (xorBits n r t) x * ((f (false :: answer n T x)-f (true :: answer n T x))/2)) := by
  funext x
  rw [char_shift]
  change char n t x * f (eval n x r :: answer n T x) =
    _ + (sign (eval n x r) * char n t x) * _
  cases eval n x r <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring

theorem Law.weighted (h : Law n L k E) (h' : Law n L k E')
    (U : Rows) (hU : ∀ r ∈ U, r ∈ L)
    {j : ℕ} (hk : U.length + j ≤ k)
    (t : Bits) (ht : t ∈ combinations n L j) (f : List Bool → ℝ) :
    E (fun x => char n t x * f (answer n U x)) =
      E' (fun x => char n t x * f (answer n U x)) := by
  induction U generalizing j t f with
  | nil =>
    have incl := included_le ht (show j ≤ k by simpa using hk)
    have eq : (fun x => char n t x * f (answer n [] x)) = (fun x => f [] * char n t x) :=
      funext fun _ => mul_comm _ _
    rw [eq,h.mul,h'.mul,h.fair _ incl,h'.fair _ incl]
  | cons r T ih =>
    have sub : ∀ a ∈ T, a ∈ L := fun a ha => hU a (by simp [ha])
    have hm : xorBits n r t ∈ combinations n L (j+1) := by
      rw [combinations]
      exact List.mem_flatMap.mpr ⟨r,List.mem_cons_of_mem _ (hU _ List.mem_cons_self),
        List.mem_map.mpr ⟨t,ht,rfl⟩⟩
    simp only [List.length_cons] at hk
    rw [expand,h.add,h'.add]
    exact congrArg₂ (· + ·)
      (ih sub (by omega) _ ht (fun a => (f (false::a)+f (true::a))/2))
      (ih sub (by omega) _ hm (fun a => (f (false::a)-f (true::a))/2))

theorem Law.exact {f : Bits → ℝ} (h : Law n L k E) (hf : Local n L k f) :
    E f = average (sample n L k) f := by
  classical
  obtain ⟨U,hU,hk,loc⟩ := hf
  let g := fun z : List Bool => if e : ∃ x, answer n U x = z then f e.choose else 0
  have eq : (fun x => char n [] x * g (answer n U x)) = f := by
    funext x
    have hx : ∃ y, answer n U y = answer n U x := ⟨x,rfl⟩
    simp only [char_empty,one_mul,g,dif_pos hx]
    exact loc _ x hx.choose_spec
  have he := h.weighted (sample_law n L k) U hU (j:=0) (by omega) []
    (by simp [combinations]) g
  rwa [eq] at he

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.Law.exact
