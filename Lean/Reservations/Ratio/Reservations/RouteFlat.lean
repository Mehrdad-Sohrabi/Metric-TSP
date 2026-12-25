import Reservations.RouteTour

/-! # Characterizing connectivity by cuts of original cities -/

noncomputable section
namespace Reservations.Route
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x w : Vec n} {G F : Edges n} {A U V : Piece n}

variable {K : Kit n} {e : Label n} {i j : Fin n} {S T : Finset (Piece n)}

def See (A U : Piece n) : Prop := ∃ v ∈ U, v ∈ A

def Whole (A : Piece n) (S : Finset (Piece n)) := ∀ U ∈ S, Flat A U

theorem Flat.see (h : Flat A U) (hi : i ∈ U) : See A U ↔ i ∈ A := by
  exact ⟨fun ⟨v,hv,ha⟩ => (h v hv i hi).mp ha,fun ha => ⟨i,hi,ha⟩⟩

theorem Flat.equal (a : Flat A U) (b : Flat A V) (he : e ∈ betweenEdges U V)
    (h : e ∉ cutEdges A) : See A U = See A V := by
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  exact propext ((a.see hi).trans ((flat_of_no_cross i j h).trans (b.see hj).symm))

theorem Flat.cover (h : Whole A S) (sub : ∀ i ∈ U, ∃ V ∈ S, i ∈ V)
    (eq : ∀ V ∈ S, ∀ W ∈ S, See A V = See A W) : Flat A U := by
  intro i hi j hj
  obtain ⟨V,hv,hi⟩ := sub i hi
  obtain ⟨W,hw,hj⟩ := sub j hj
  exact ((h _ hv).see hi).symm.trans ((iff_of_eq (eq _ hv _ hw)).trans ((h _ hw).see hj))

theorem Whole.mono (h : Whole A S) (sub : T ⊆ S) : Whole A T := fun _ hu => h _ (sub hu)

theorem Whole.union (h : Whole A S) (eq : ∀ V ∈ S, ∀ W ∈ S, See A V = See A W) :
    Flat A (S.biUnion id) := Flat.cover h (fun _ => mem_biUnion.mp) eq

theorem Flat.between (a : Flat A U) (b : Flat A V) (he : e ∈ betweenEdges U V)
    (eq : See A U = See A V) : e ∉ cutEdges A := by
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  exact no_cross_of_flat ((a.see hi).symm.trans ((iff_of_eq eq).trans (b.see hj)))

theorem fixed_flat (h : Flat A U) (he : e ∈ betweenEdges U U) : e ∉ cutEdges A :=
  h.between h he rfl

theorem apart_edge (h : Disjoint U V) (he : e ∈ betweenEdges U V) : ¬e.IsDiag := by
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  rw [Sym2.mk_isDiag_iff]
  exact fun eq => disjoint_left.mp h (eq ▸ hi) hj

theorem incident (h : Disjoint U V) (he : e ∈ betweenEdges U V) : e ∈ cutEdges U := by
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  exact mem_cutEdges_pair.mpr (.inl ⟨hi,disjoint_left.mp h.symm hj⟩)

theorem flat_of_apart (h : Disjoint A U) : Flat A U :=
  fun _ ha _ hb => iff_of_false (disjoint_left.mp h.symm ha) (disjoint_left.mp h.symm hb)

theorem flat_of_in (h : U ⊆ A) : Flat A U :=
  fun _ ha _ hb => iff_of_true (h ha) (h hb)

theorem endpoints (he : e ∈ betweenEdges U V) (ha : i ∈ e) : i ∈ U ∨ i ∈ V := by
  obtain ⟨j,hj,k,hk,rfl⟩ := (mem_filter.mp he).2
  rcases Sym2.mem_iff.mp ha with rfl|rfl
  · exact .inl hj
  exact .inr hk

theorem absent {W : Piece n} (hu : Disjoint W U) (hv : Disjoint W V)
    (he : e ∈ betweenEdges U V) : e ∉ cutEdges W := by
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp he).2
  exact no_cross_of_flat (iff_of_false (disjoint_left.mp hu.symm hi) (disjoint_left.mp hv.symm hj))

theorem Rule.obtains (r : Rule n) (hp : Rule.held A r) (he : r.backup ∈ r.menu) :
    ∃ e ∈ r.menu, e ∉ cutEdges A :=
  hp.elim (fun hh => ⟨_,he,hh⟩) id

theorem charge_indexed {I J : Type} (S : Finset I) (T : Finset J)
    (a : I → Label n) (b : J → Rule n) :
    Charge w c x (copies S a,T.val.map b) = (∑ i ∈ S, w (a i)) + ∑ j ∈ T, Rule.fee c x (b j) := by
  rw [charge_eq,cost_copies,Multiset.map_map,Finset.sum_eq_multiset_sum]
  rfl

theorem clean_no_test (h : ∀ e ∈ F, ¬e.IsDiag) : Clean (F,0) := ⟨h,by simp⟩
theorem no_test (G F : Edges n) : OddAfter G (F,0) := by simp [OddAfter]
theorem quiet_no_test (G F : Edges n) : Silent G (F,0) := by simp [Silent]

theorem charge_no_test (F : Edges n) : Charge w c x (F,0) = cost w F := by simp [charge_eq]

theorem OddAfter.change {G' : Edges n} (h : OddAfter G K)
    (same : ∀ r ∈ K.2, crossings r.shore G = crossings r.shore G') : OddAfter G' K := by
  intro r hr
  rw [crossed,← same _ hr,← crossed]
  exact h _ hr

end Reservations.Route
