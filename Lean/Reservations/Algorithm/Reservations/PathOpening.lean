import Reservations.RouteStepCost

/-! # Accumulating pair reservations in live-set order -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

variable {Y D E : Finset (Piece n)} {s : Step n} {a b : Kit n}

theorem Internal.weaken {e : Label n} (h : Internal Y e) (ht : Y ⊆ D) : Internal D e := by
  obtain ⟨U,hu,V,hv,ne,he⟩ := h
  exact ⟨U,ht hu,V,ht hv,ne,he⟩

theorem Internal.quiet {e : Label n} (h : Internal Y e)
    (hs : Y ⊆ R.children) (hu : U ∈ R.children) (hn : U ∉ Y) : e ∉ cutEdges U := by
  obtain ⟨V,hv,W,hw,_,he⟩ := h
  exact absent (R.children_disjoint hu (hs hv) (fun eq => hn (eq.symm ▸ hv)))
    (R.children_disjoint hu (hs hw) (fun eq => hn (eq.symm ▸ hw))) he

structure Opening {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d)
    (Y D : Finset (Piece n)) (G : Edges n) (K : Kit n) : Prop where
  clean : Clean K
  odd : OddAfter G K
  location : ∀ i ∈ K.1, Internal Y i
  witness : ∀ r ∈ K.2, r.shore ∈ Y \ D
  connect : ∀ A, Passed A K → Whole A Y → Agrees R A D → Agrees R A Y

theorem empty_opening (R : Region d) (Y : Finset (Piece n)) (G : Edges n) :
    Opening R Y Y G 0 :=
  ⟨by simp [Clean],by simp [OddAfter],by simp,by simp,fun _ _ _ h => h⟩

theorem opening_cons (ha : s.Available R) (hD : D ⊆ s.rest)
    (h : Step.StepKit R s G a) (k : Opening R s.rest D (G+a.1) b) :
    Opening R s.live D G (a+b) := by
  have hn : s.U ∉ s.rest := disjoint_left.mp s.disjoint_ends s.on_left
  refine ⟨clean_add.mpr ⟨h.clean,k.clean⟩,h.odd.seq k.odd ?_,?_,?_,?_⟩
  · intro r hr i hi
    rw [h.witness _ hr]
    exact (k.location i hi).quiet (s.rest_sub.trans ha.sub) (ha.sub ha.left) hn
  · intro i hi
    exact (Multiset.mem_add.mp hi).elim (h.location i) (fun h' => (k.location i h').weaken s.rest_sub)
  · intro r hr
    rcases Multiset.mem_add.mp hr with hj|hj
    · rw [h.witness _ hj]
      exact mem_sdiff.mpr ⟨ha.left,fun hh => hn (hD hh)⟩
    exact sdiff_subset_sdiff s.rest_sub Subset.rfl (k.witness _ hj)
  intro A hp hw hf
  obtain ⟨hl,hr⟩ := passed_add.mp hp
  exact h.connect A hl hw (k.connect A hr (hw.mono s.rest_sub) hf)

theorem opening_offer (hx : x ∈ subtourLP n) (hw : Tariff R w)
    (p : Schedule R Y) (G : Edges n) :
    ∃ K : Kit n, Opening R Y p.final G K ∧
      Charge w c x K ≤ ∑ s ∈ p.steps, Step.dueStep R s w := by
  suffices aux : ∀ S : Finset (Step n), ∀ {Z} (q : Schedule R Z), q.steps = S →
      ∀ G : Edges n, ∃ K : Kit n, Opening R Z q.final G K ∧
        Charge w c x K ≤ ∑ s ∈ q.steps, Step.dueStep R s w from aux p.steps p rfl G
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro Z t eq G
    subst S
    by_cases hh : t.steps.Nonempty
    · obtain ⟨s,hs,hZ,u,hf,hsteps⟩ := t.first hh
      subst Z
      have ha := (t.selected s hs).toAvailable
      obtain ⟨a,h,ca⟩ := Step.step_offer ha hx hw G
      obtain ⟨b,k,cb⟩ := ih _ (erase_ssubset hs) u hsteps (G+a.1)
      rw [hf] at k
      rw [hsteps] at cb
      exact ⟨_,opening_cons ha (t.after _ hs) h k,
        by rw [map_add,← add_sum_erase t.steps _ hs]; exact add_le_add ca cb⟩
    have eq : t.final = Z := Subset.antisymm t.final_sub
      (fun _ hz => (t.cover _ hz).resolve_right (fun ⟨s,hs,_⟩ => hh ⟨s,hs⟩))
    rw [eq,not_nonempty_iff_eq_empty.mp hh,sum_empty]
    exact ⟨0,empty_opening R _ _,(map_zero _).le⟩

end Reservations.Bands.Region.Schedule
