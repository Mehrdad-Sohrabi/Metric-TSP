import CloudCoverFairDepends
import CloudCoverFairSum
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact sampling for the first comparison. Its only dependence
hypothesis concerns the slot errors. It includes arbitrary signs
on slot coefficients and allows correlations between owners. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 8400

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
   {P : Plan J A} {u : I → ℝ} {k : ℕ}

def ErrorBound (D : System I J A) (P : Plan J A) (k : ℕ) : Prop :=
  ∀ j b, Depends D k (fun x s => (P x s).err (D.value j b))

theorem ordinary_local (h : D.Donors P u) (i : I) :
    Depends D 1 (fun x s => u i * maskedValue (x (D.raw i)) ((P x s).row (D.raw i))) := by
  refine ⟨{i},∅,by simp,?_⟩
  intro x s y t hp _
  dsimp only
  have he := hp i (mem_singleton_self _)
  by_cases hz : u i = 0
  · simp [hz]
  by_cases ht : y (D.raw i) = 0
  · rw [h.ordinary x s i hz (he.trans ht),h.ordinary y t i hz ht,he]
  simp [maskedValue,he,ht]

def ownerTerm (D : System I J A) (P : Plan J A) (r t w : J → ℝ) (j : J) : Draw J A :=
  fun x s => w j*maskedValue (x (D.mark j))
       |(P x s).row (D.value j true)-(P x s).row (D.value j false)| +
      r j*maskedValue (x (D.value j true)) ((P x s).row (D.value j true)) +
      t j*maskedValue (x (D.value j false)) ((P x s).row (D.value j false))

theorem owner_local (h : D.Donors P u) (hb : ErrorBound D P k) (r t w : J → ℝ) (j : J) :
    Depends D (2*k+3) (ownerTerm D P r t w j) := by
  have vals := ((Depends.row D (D.p j)).pair (Depends.row D (D.v j)) Prod.mk).pair
    (Depends.coin D j) Prod.mk
  have errs := (hb j true).pair (hb j false) Prod.mk
  obtain ⟨S,U,sz,val⟩ := vals.pair errs Prod.mk
  refine ⟨S,U,by omega,?_⟩
  intro x s y z hS hU
  have eq := val x s y z hS hU
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨⟨hp,hv⟩,hc⟩,he,hf⟩ := eq
  have hm : x (D.mark j) = y (D.mark j) := by
    simp only [System.mark,marked,map_add,hp,hv]
  have hv₁ : x (D.value j true) = y (D.value j true) := hp
  have hv₂ : x (D.value j false) = y (D.value j false) := hv
  simp only [ownerTerm,D.mark_row h,D.slot_row h]
  simp only [Panel.pairSum,miss,ind,dir,hm,hv₁,hv₂,hc,he,hf]
  congr 15 <;> apply Subsingleton.elim

variable [Fintype I] [Fintype J] {m : ℕ} {L : Rows} (e : J ≃ Fin m)

theorem mean_first (h : D.Donors P u) (hb : ErrorBound D P k)
    (q : ListsQueries D e L) (r t w : J → ℝ) :
    let f := fun x s => D.firstValue u r t w x ((P x s).row ∘ D.raw)
    D.mean f = average (sample (D.n+m) L (2*k+3)) (decode D e f) := by
  let f : I → Draw J A :=
    fun i x s => u i * maskedValue (x (D.raw i)) ((P x s).row (D.raw i))
  let g := ownerTerm D P r t w
  let W := sample (D.n+m) L (2*k+3)
  have ho (i : I) : Depends D (2*k+3) (f i) := (ordinary_local h i).mono (by omega)
  have hc (j : J) : Depends D (2*k+3) (g j) := owner_local h hb r t w j
  simp only [D.first_split]
  change D.mean (fun x s => (∑ i, f i x s) + ∑ j, g j x s) =
    average W (fun v => (∑ i, decode D e (f i) v) + ∑ j, decode D e (g j) v)
  rw [D.mean_add,D.mean_sum univ f,D.mean_sum univ g,average_add,
    average_sum W univ (fun i => decode D e (f i)),average_sum W univ (fun j => decode D e (g j))]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => (ho i).mean e q)
    (sum_congr rfl fun j _ => (hc j).mean e q)

theorem sampled_first (h : D.Donors P u) (hh : D.Distinct) (g : D.Regular)
    (hu : D.UnmarkedSupport u) (hb : ErrorBound D P k) (q : ListsQueries D e L)
    (r t w : J → ℝ) :
    ∃ v ∈ sample (D.n+m) L (2*k+3),
      (∑ i, u i * ordinaryPrice (u i)) + (∑ j, D.donorPrice P j (w j) (r j) (t j)) ≤
      D.firstValue u r t w (mask D v)
        ((P (mask D v) (orientation D.n e v)).row ∘ D.raw) := by
  rw [← D.donor_means h hh g hu,mean_first e h hb q]
  exact average_le_some _ (sample_size _ _ _).1 _

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.sampled_first
