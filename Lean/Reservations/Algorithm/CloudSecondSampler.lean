import CloudSecondAdvance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The retained sample has all the required refresh identities, including those for choices made before a compression. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

namespace Select

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {π : Reduction} {C : Source D} {f : Compression} {L : Pool}

def Past (D : System I J A) (k : ℕ) : Pulse J → Prop
  | .mask i => i < k
  | .coin j => D.ht j < k
  | .flag j _ => D.ht j < k
  | .idle _ => False

theorem past_le {k : ℕ} {u : Pulse J} (h : Past D k u) :
    u.time D ≤ k := by
  cases u <;> simp only [Past,Pulse.time] at h ⊢ <;> omega

structure Recorded (C : Source D) (own : J → Owner) (L : Pool) (k : ℕ) : Prop where
  pos : 0 < mass L
  past : ∀ u, Past D k u → Fresh C u (distribution D own L)

theorem recorded_start (C : Source D) (own : J → Owner) : Recorded C own initial 0 := by
  refine ⟨by simp [initial,mass],?_⟩
  intro u hu
  cases u <;> simp [Past] at hu

variable (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i, D.Below D.n (D.raw i)) (hπ : Reflects π D own C.δ) (hf : CompressionExact f)
include h hc hb hπ hf

theorem owner_step {k : ℕ} (j : J) (hk : D.ht j = k) (hr : Recorded C own L k) :
    let R := (ownerJobs (own j)).foldl (process f p π (catalog p)) L
    Recorded C own R k ∧ Fresh C (.coin j) (distribution D own R) ∧
      ∀ d, Fresh C (.flag j d) (distribution D own R) := by
  obtain ⟨ma,ha⟩ := advance h hc hb hπ hf hr.pos (translates_flag h j false)
  obtain ⟨mb,hb'⟩ := advance h hc hb hπ hf ma (translates_flag h j true)
  obtain ⟨mc,hc'⟩ := advance h hc hb hπ hf mb (translates_coin h j)
  have ht : ∀ b, Timely D (.flag j b) := fun _ => (D.bound _).le
  have ht' : Timely D (.coin j) := (D.bound _).le
  refine ⟨⟨mc,?_⟩,hc'.fresh ht',?_⟩
  · intro u hu
    have a : u.time D ≤ D.ht j := hk.symm ▸ past_le hu
    have t : Timely D u := a.trans (D.bound _).le
    exact hc'.keep t ht' a (hb'.keep t (ht true) a (ha.keep t (ht false) a (hr.past _ hu)))
  intro b
  cases b
  · exact hc'.keep (ht _) ht' le_rfl (hb'.keep (ht _) (ht _) le_rfl (ha.fresh (ht _)))
  exact hc'.keep (ht _) ht' le_rfl (hb'.fresh (ht _))

theorem round_step {k : ℕ} (hk : k < D.n) (hr : Recorded C own L k) :
    Recorded C own ((roundJobs p k).foldl (process f p π (catalog p)) L) (k+1) := by
  let actions := match D.owner k with
    | none => []
    | some j => ownerJobs (own j)
  let R := actions.foldl (process f p π (catalog p)) L
  have prep : Recorded C own R k ∧ ∀ j, D.ht j = k →
      Fresh C (.coin j) (distribution D own R) ∧
        ∀ b, Fresh C (.flag j b) (distribution D own R) := by
    unfold R actions
    cases he : D.owner k with
    | none =>
      refine ⟨hr,fun j hj => ?_⟩
      rw [(D.owner_eq _ _).mpr hj] at he
      contradiction
    | some j =>
      have u := owner_step h hc hb hπ hf j ((D.owner_eq _ _).mp he) hr
      refine ⟨u.1,fun i hi => ?_⟩
      obtain rfl := Option.some.inj (he.symm.trans ((D.owner_eq _ _).mpr hi))
      exact u.2
  obtain ⟨mm,hm⟩ := advance h hc hb hπ hf prep.1.pos (translates_mask k hk)
  have ht : Timely D (.mask k) := hk
  rw [roundJobs_eq h hb,List.foldl_append,List.foldl_cons,List.foldl_nil]
  refine ⟨mm,?_⟩
  intro u hu
  by_cases he : u = .mask k
  · subst u; exact hm.fresh ht
  have le := past_le hu
  apply hm.keep (le.trans hk) ht le
  by_cases old : Past D k u
  · exact prep.1.past _ old
  cases u with
  | idle i => exact hu.elim
  | mask i =>
    change i < k+1 at hu
    change ¬ i < k at old
    exact (he (by rw [show i = k by omega])).elim
  | coin j =>
    change D.ht j < k+1 at hu
    change ¬ D.ht j < k at old
    exact (prep.2 j (by omega)).1
  | flag j b =>
    change D.ht j < k+1 at hu
    change ¬ D.ht j < k at old
    exact (prep.2 j (by omega)).2 b

theorem sampler_recorded : Recorded C own (sampler f p π) D.n := by
  have main (k : ℕ) (hk : k ≤ D.n) :
      Recorded C own (((List.range k).flatMap (roundJobs p)).foldl
        (process f p π (catalog p)) initial) k := by
    induction k with
    | zero => exact recorded_start C own
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,List.foldl_append]
      exact round_step h hc hb hπ hf hk (ih (by omega))
  rw [sampler,jobs,width_jobs h]
  exact main D.n le_rfl

theorem sampler_law : 0 < mass (sampler f p π) ∧
    FairLaw C (distribution D own (sampler f p π)) := by
  have g := sampler_recorded h hc hb hπ hf
  exact ⟨g.pos,fun c => mean_const g.pos c,fun u v => mean_add _ _ _,
    fun c u => mean_mul _ _ _,fun {_ _} h => mean_mono g.pos (fun _ => h _),
    fun k hk => g.past _ hk, fun j => g.past _ (D.bound j),
    fun j _ => g.past _ (D.bound j)⟩

end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.sampler_law
