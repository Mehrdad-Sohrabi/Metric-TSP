import CloudFlexBPriority
import CloudFlexWiringJob
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Encoding two consecutive capacity filtrations for the physical scan -/

namespace Reservations.Paper.Basis
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Attach Flex Cable
set_option maxHeartbeats 1600000
set_option maxRecDepth 8400

def row (w : Index → ℚ) (I G : Rows) (e : Index) : Rows :=
  I ++ G.filter fun k => decide (w e ≤ w k)

def band (w : Index → ℚ) (F I G : Rows) : Stages :=
  I :: F.map (row w I G)

def packet (K : Cells) (w : Index → ℚ) (F G I : Rows) : Packet :=
  ((K,F),[],band w F I G ++ band w F G F)

noncomputable section
open scoped Classical
variable {m : ℕ} {σ : Equiv.Perm (Fin m)} {F G I : Labels m}
    {z : Vec m} {w : Index → ℚ} {L K M : Rows}

def Priced (σ : Equiv.Perm (Fin m)) (F : Labels m) (z : Vec m) (w : Index → ℚ) : Prop :=
  ∀ i j : Fin m, s(σ i,σ j) ∈ F → (w (i.val,j.val) : ℝ) = z s(σ i,σ j)

def Bounded (m : ℕ) (L : Rows) := ∀ e ∈ L, e.1 < m ∧ e.2 < m

theorem marks_row (h : Priced σ F z w) (sub : G ⊆ F)
    (hi : Records (encoded σ I) M) (hg : Records (encoded σ G) K)
    {i j : Fin m} (he : s(σ i,σ j) ∈ F) :
    Records (encoded σ (I ∪ above G z (z s(σ i,σ j)))) (row w M K (i.val,j.val)) := by
  rw [encoded_union]
  refine hi.append ?_
  intro u v
  rw [List.mem_filter,hg,encoded_edge,encoded_edge,above,mem_filter]
  refine and_congr_right fun hk => ?_
  rw [decide_eq_true_eq,← Rat.cast_le (K:=ℝ),h i j he,h u v (sub hk)]

theorem marks_band (h : Priced σ F z w) (sub : G ⊆ F)
    (hf : Records (encoded σ F) L) (bd : Bounded m L)
    (hi : Records (encoded σ I) M) (hg : Records (encoded σ G) K) :
    (∀ r ∈ band w L M K, ∃ A ∈ levels F I G z, Records (encoded σ A) r) ∧
    (∀ A ∈ levels F I G z, ∃ r ∈ band w L M K, Records (encoded σ A) r) := by
  constructor
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨I,first_level,hi⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    let i : Fin m := ⟨e.1,(bd e he).1⟩
    let j : Fin m := ⟨e.2,(bd e he).2⟩
    have mem := (encoded_edge σ F i j).mp ((hf i j).mp he)
    exact ⟨I ∪ above G z (z s(σ i,σ j)),thresholds sub I z (z s(σ i,σ j)),
      marks_row (i:=i) (j:=j) h sub hi hg mem⟩
  intro A hA
  rcases (levels_mem _).mp hA with rfl|⟨e,he,rfl⟩
  · exact ⟨M,List.mem_cons_self ..,hi⟩
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨i,rfl⟩ := σ.surjective a
    obtain ⟨j,rfl⟩ := σ.surjective b
    have mem := (hf i j).mpr ((encoded_edge σ F i j).mpr he)
    exact ⟨row w M K (i.val,j.val),List.mem_cons_of_mem _ (List.mem_map_of_mem mem),
      marks_row (i:=i) (j:=j) h sub hi hg he⟩

theorem packet_result (h : Priced σ F z w) (wf : F ⊆ TSPGap.edgeFinset m) (sub : G ⊆ F)
    (si : I ⊆ G) (hf : Records (encoded σ F) L) (bd : Bounded m L)
    (hg : Records (encoded σ G) K) (hi : Records (encoded σ I) M)
    {X : Cells} (size : X.length = m) :
    ∃ T, Priority T F G I z ∧ Attach.run (packet X w L K M) = writeRows (encoded σ T) := by
  obtain ⟨lo,cover⟩ := marks_band h sub hf bd hi hg
  obtain ⟨up,complete⟩ := marks_band h Subset.rfl hf bd hg hf
  have d : Instance σ F ∅ (stages F G I z) (packet X w L K M) := by
    refine ⟨size,hf,?_,?_,?_⟩
    · intro i j
      simp [packet,encoded_edge]
    · intro r hr
      rcases List.mem_append.mp hr with hr|hr
      · obtain ⟨A,hm,rep⟩ := lo _ hr
        exact ⟨_,mem_union_left _ hm,rep⟩
      obtain ⟨A,hm,rep⟩ := up _ hr
      exact ⟨_,mem_union_right _ hm,rep⟩
    intro A hA
    rcases mem_union.mp hA with hm|hm
    · obtain ⟨r,hr,rep⟩ := cover _ hm
      exact ⟨r,List.mem_append.mpr (.inl hr),rep⟩
    obtain ⟨r,hr,rep⟩ := complete _ hm
    exact ⟨r,List.mem_append.mpr (.inr hr),rep⟩
  have result := chosen_spec (ordinal σ) (ordinal_inj σ).injOn wf
    (empty_subset _) (by rw [edgeGraph_empty]; exact SimpleGraph.isAcyclic_bot)
    (stages_sub (z:=z) sub si) (stages_chain sub si)
    (fun _ _ _ _ ha _ => by rw [empty_union];exact ha)
  exact ⟨_,from_stages sub result.1 result.2.2,d.output wf⟩

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.packet_result

