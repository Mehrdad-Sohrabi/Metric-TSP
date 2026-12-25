import Reservations.RouteSideLinks

/-! # A two-link step and its admissible repair labels -/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {U V W A : Piece n} {D : Finset (Piece n)} {w : Vec n} {G : Edges n}

theorem Available.trial_fields (a : s.Available R) :
    (s.trial x).x = s.z x ∧ (s.trial x).b = s.b x := by
  have ht := a.mass_eq
  rw [forbidden,sum_sdiff_eq_sub (show betweenEdges s.U (s.C.biUnion id) ⊆ cutEdges s.U from
    fun _ he => incident a.leftC he),sum_betweenEdges x a.leftC] at ht
  have hz : s.z x = pairSum x s.U s.V := sum_betweenEdges x (disjoint_uv a)
  refine ⟨hz.symm,?_⟩
  change cutSum x s.U - pairSum x s.U s.V - pairSum x s.U (s.C.biUnion id) = _
  change cutSum x s.U - _ = _ at ht
  linarith only [hz,ht]

theorem Available.C_internal (a : s.Available R) {i} (hu : U ∈ s.ends)
    (hi : i ∈ offers U s.C) : Internal s.live i := by
  obtain ⟨V,hv,hi⟩ := mem_offers.mp hi
  refine ⟨U,ends_sub a hu,V,s.rest_sub (a.C_sub hv),?_,hi⟩
  exact fun eq => disjoint_left.mp s.disjoint_ends (eq ▸ hu) (a.C_sub hv)

theorem Available.uniform (a : s.Available R) (hw : Whole A s.live)
    (hf : Agrees R A s.rest) {e} (hu : U ∈ s.ends) (he : e ∈ offers U s.C)
    (hn : e ∉ cutEdges A) (V) (hv : V ∈ s.C) : See A U = See A V := by
  obtain ⟨W,hW,he⟩ := mem_offers.mp he
  exact ((hw _ (ends_sub a hu)).equal (hw _ (s.rest_sub (a.C_sub hW))) he hn).trans
    (uniform_cluster a.principal hf hW hv)

theorem live_safe (a : s.Available R) {i : Label n} (h : Internal s.live i) : ¬i.IsDiag := by
  obtain ⟨U,hu,V,hv,ne,he⟩ := h
  exact apart_edge (R.children_disjoint (a.sub hu) (a.sub hv) ne) he

structure MainKit {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d) (s : Step n)
    (G : Edges n) (K : Kit n) : Prop where
  clean : Clean K
  odd : OddAfter G K
  location : ∀ i ∈ K.1, Internal s.live i
  witness : ∀ r ∈ K.2, r.shore = s.U
  connect : ∀ A, Passed A K → Whole A s.live → Agrees R A s.rest →
    ∀ U ∈ s.ends, ∀ V ∈ s.C, See A U = See A V

theorem main_kit (a : s.Available R) {k b : Label n} {M : Labels n}
    (hk : Internal s.live k) (hb : Internal s.live b) (hm : b ∈ M)
    (hp : Odd (crossings s.U (G+{k})))
    (hc : ∀ A, Whole A s.live → Agrees R A s.rest → k ∉ cutEdges A →
      ∀ e ∈ M, e ∉ cutEdges A → ∀ U ∈ s.ends, ∀ V ∈ s.C, See A U = See A V) :
    MainKit R s G ({k},{⟨s.U,M,b⟩}) := by
  refine ⟨⟨fun i hi => (Multiset.mem_singleton.mp hi).symm ▸ live_safe a hk,?_⟩,?_,?_,?_,?_⟩
  · intro r hr
    obtain rfl := Multiset.mem_singleton.mp hr
    exact live_safe a hb
  · intro r hr
    obtain rfl := Multiset.mem_singleton.mp hr
    exact hp
  · intro i hi
    obtain rfl := Multiset.mem_singleton.mp hi
    exact hk
  · intro r hr
    obtain rfl := Multiset.mem_singleton.mp hr
    rfl
  intro A hK hw hf
  obtain ⟨i,hi,hn⟩ := (Rule.mk s.U M b).obtains (hK.2 _ (Multiset.mem_singleton_self _)) hm
  exact hc A hw hf (hK.1 _ (Multiset.mem_singleton_self _)) i hi hn

theorem charged_link (w c x : Vec n) (k b : Label n) (U : Piece n) (M : Labels n) :
    Charge w c x ({k},{⟨U,M,b⟩}) = w k + c b*(∑ i ∈ cutEdges U \ M, x i) := by
  simp [Route.charge_eq,cost,Rule.fee]

theorem on_left (s : Step n) : s.U ∈ s.ends := mem_insert_self _ _
theorem on_right (s : Step n) : s.V ∈ s.ends :=
  mem_insert_of_mem (mem_singleton_self _)

theorem hit_once {e : Label n} (he : e ∈ cutEdges U) :
    crossings U {e} = 1 := by
  rw [crossings,Multiset.filter_eq_self.mpr (by simpa using he)]
  rfl

end Reservations.Bands.Region.Step
