import CloudProjectionEquation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Deciding the existence of a bridge by one affine system -/
namespace Reservations.Paper.Fair.Search.Affine
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500

def oracle (w : ℕ) (c d m : Bits) (lo : Rows) :=
  feasible (block w c m 0 ++ block w c d 1 ++ lo.flatMap fun x => block w c x 2)

noncomputable section
open scoped Classical
variable {A : Type} [AddCommGroup A] [Module F A] {I J : Type} {D : System I J A}
    {x c d : A} {j : J} {w : ℕ} {lo : Rows}

def assign (f : ℕ → ℕ → F) (a b : F) (σ τ : Bits → F) (k : Key) : F :=
  if k.1 = 0 then 1 else if k.1 = 1 then f (k.2.headD 0) (k.2[1]?.getD 0)
  else if k.1 = 2 then σ k.2 else if k.1 = 3 then a else if k.1 = 4 then b else τ k.2

theorem block_read (hw : D.n ≤ w) (hc : D.Below D.n c) (hx : D.Below D.n x)
    {g : (ℕ → F) →ₗ[F] A} (hg : ∀ a, g (wires D a) = a)
    {v : Key → F} (hv : v one = 1) (b : ℕ)
    (h : ∀ r ∈ block w (queryAt D D.n c) (queryAt D D.n x) b, cost v r = 0) :
    Side (g.comp (circuit D w (mat v))) c (weight v b (queryAt D D.n x)) x := by
  refine ⟨v (shift b (queryAt D D.n x)),?_⟩
  have hy : D.Below D.n (weight v b (queryAt D D.n x) • x +
      v (shift b (queryAt D D.n x)) • c) := by
    intro i hi
    rw [map_add,map_smul,map_smul,hx i hi,hc i hi,smul_zero,smul_zero,zero_add]
  have eq := circuit_read (f:=mat v) (x:=x) hw hy (fun i hi =>
    (row_iff v hv hc hx b i).mp (h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))
  rw [LinearMap.comp_apply,eq,hg]

theorem oracle_spec [Fintype J] [Fintype I] (hw : D.n ≤ w) (coord : D.Coordinates)
    (hb : ∀ i, D.Below D.n (D.raw i)) (hc : D.Below D.n c) (hd : D.Below D.n d)
    (hlo : ∀ r, r ∈ lo ↔ ∃ k, D.ht k < D.ht j ∧ ∃ b, r = queryAt D D.n (D.value k b)) :
    oracle w (queryAt D D.n c) (queryAt D D.n d) (queryAt D D.n (D.mark j)) lo = true ↔
      ∃ C : D.BridgeCut j c, d ∈ C.far := by
  have hm : D.Below D.n (D.mark j) :=
    fun i hi => D.mark_lower j i ((D.bound j).le.trans hi)
  rw [← divides_iff,oracle,feasible_spec]
  constructor
  · rintro ⟨v,hv,sol⟩
    obtain ⟨g,hg⟩ := decoder coord
    refine ⟨g.comp (circuit D w (mat v)),block_read hw hc hm hg hv 0 ?_,
      block_read hw hc hd hg hv 1 ?_,?_⟩
    · exact fun r hr => sol _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hr))))
    · exact fun r hr => sol _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hr))))
    intro k hk u
    exact ⟨_,block_read hw hc (below_value hb k u) hg hv 2 fun r hr =>
      sol _ (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨_,(hlo _).mpr ⟨k,hk,u,rfl⟩,hr⟩)))⟩
  rintro ⟨M,⟨a,ha⟩,⟨b,hb'⟩,sides⟩
  obtain ⟨f,hf⟩ := wire_expansion coord M
  have choices : ∀ r : Bits, ∃ s t : F, ∀ k, D.ht k < D.ht j → ∀ u,
      r = queryAt D D.n (D.value k u) → M (D.value k u) = s • D.value k u + t • c := by
    intro r
    by_cases hr : r ∈ lo
    · obtain ⟨k,hk,u,rfl⟩ := (hlo _).mp hr
      obtain ⟨s,t,eq⟩ := sides k hk u
      refine ⟨s,t,fun k' _ u' e => ?_⟩
      rw [← (query_eq_iff coord (below_value hb k u) (below_value hb k' u')).mp e]
      exact eq
    exact ⟨0,0,fun k hk u e => (hr ((hlo _).mpr ⟨k,hk,u,e⟩)).elim⟩
  choose σ τ hστ using choices
  let v := assign f a b σ τ
  have hv : v one = 1 := rfl
  have fill (x : A) (hx : D.Below D.n x) (t : ℕ)
      (eq : M x = weight v t (queryAt D D.n x) • x + v (shift t (queryAt D D.n x)) • c) :
      ∀ r ∈ block w (queryAt D D.n c) (queryAt D D.n x) t, cost v r = 0 := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    rw [row_iff v hv hc hx,← eq]
    exact hf x hx i
  refine ⟨v,hv,fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · exact fill _ hm 0 ha _ hr
    exact fill _ hd 1 hb' _ hr
  obtain ⟨z,hz,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨k,hk,u,rfl⟩ := (hlo _).mp hz
  exact fill _ (below_value hb k u) 2 (hστ _ k hk u rfl) _ hr

end
end Reservations.Paper.Fair.Search.Affine
#print axioms Reservations.Paper.Fair.Search.Affine.oracle_spec
