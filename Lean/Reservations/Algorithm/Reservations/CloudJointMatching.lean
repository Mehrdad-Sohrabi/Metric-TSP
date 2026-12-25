import Reservations.CloudJointBins
import Reservations.CloudJointMerge
import Reservations.CloudCycleColors
import Reservations.SiteNextReady
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every nonempty subfamily of separated contacts has two more early
components than rows. Merge these components along the final tree.
Hall's theorem assigns a different expensive label to each row except
for a set covered by the component fees, leaving one fee unused. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Residual Assembly Discount.Cutoff Route
set_option maxHeartbeats 1800000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {j : ℤ}
  {i : Fin L.m} {U V X : Piece (n+1)} {u v : Fin (n+1)}
  {S : Finset (Fin L.m)} {R : d.Region}

theorem final_prefix
    (lev : (L.site i).level = j) (hU : U ∈ (L.localPlan (L.site i)).final)
    (hV : V ∈ (L.localPlan (L.site i)).final) (hu : u ∈ U) (hv : v ∈ V)
    (same : cluster (L.site i).graph (L.localPlan (L.site i)).final U =
      cluster (L.site i).graph (L.localPlan (L.site i)).final V) :
    (edgeGraph (L.lowPrefix (d.s (j+1)))).Reachable u v := by
  let w : Band d j (d.s (j+1)) := ⟨d.strict_price (by omega),le_rfl⟩
  have sub := L.lower_prefix (w.active lev)
  let M := edgeGraph (L.lowPrefix (d.s (j+1)))
  have inner {K : Piece (n+1)} (hk : K ∈ (L.localPlan (L.site i)).final)
      {a b : Fin (n+1)} (ha : a ∈ K) (hb : b ∈ K) : M.Reachable a b :=
    (((L.site i).mem_children.mp ((L.localPlan _).final_sub hk)).1.reach ha hb).mono
      (edgeGraph_mono sub)
  have path : M.Reachable u v := by
    have hit : V ∈ cluster (L.site i).graph (L.localPlan (L.site i)).final U :=
      same.symm ▸ cluster_self _ hV
    refine Bands.propagate_reachable (mem_cluster.mp hit).2
      (fun K => ∀ w ∈ K, M.Reachable u w) (fun _ h => inner hU hu h) ?_ v hv
    intro X Y ready run z hz
    obtain ⟨e,he⟩ := run.1.2
    obtain ⟨he,hf⟩ := mem_inter.mp he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    have nd := (mem_filter.mp (mem_filter.mp hf).1).2
    have edge : s(a,b) ∈ L.lowPrefix (d.s (j+1)) := by
      rcases lt_or_ge (c s(a,b)) (d.s (L.site i).level) with low|ge
      · exact sub (mem_filter.mpr ⟨(mem_filter.mp hf).1,low⟩)
      have age := d.band_eq.mpr ⟨ge,(mem_filter.mp hf).2⟩
      rw [lev] at hf age
      refine mem_filter.mpr ⟨hf,.inl ?_⟩
      rcases L.stage_cases s(a,b) with zero|⟨r,st⟩
      · exact zero
      obtain ⟨level,cut⟩ := (L.stage_spec st).1
      have act := w.active (L:=L) (i:=r) (d.strict_price.injective (level.symm.trans age))
      have left := active_separate w lev run.2.1 act
      have right := active_separate w lev run.2.2 act
      have aux {K : Piece (n+1)} (incl : K ⊆ L.U r ∪ L.V r) (cross : s(a,b) ∈ cutEdges K) : False := by
        rcases mem_cutEdges_pair.mp cross with p|p
        · exact disjoint_left.mp left (incl p.1) ha
        exact disjoint_left.mp right (incl p.1) hb
      exact ((mem_union.mp cut).elim (aux subset_union_left) (aux subset_union_right)).elim
    exact ((ready a ha).trans (edgeGraph_adj.mpr ⟨edge,mt Sym2.mk_isDiag_iff.mpr nd⟩).reachable).trans
      (inner run.2.2 hb hz)
  exact path

def candidates (W : Realized L T) (i : Fin L.m) :=
  (contacts L i).biUnion fun X => eligible W i 0.025 (part L (Route.top L i) X)

theorem candidates_spec {e : Label (n+1)} (he : e ∈ candidates W i) :
    Realized.FinalLabel (P:=L) i e ∧ e ∈ W.plan.G ∧
      L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d e := by
  obtain ⟨U,hU,mem⟩ := mem_biUnion.mp he
  exact ⟨eligible_final (i:=i) (stays hU) rfl mem,
    Multiset.mem_toFinset.mp (mem_inter.mp (mem_inter.mp (mem_filter.mp mem).1).1).1,
    eligible_price mem⟩

theorem labels_reach (hT : Bands.Greedy L.priorityKey T)
    (reg : ∀ j ∈ S, L.site j = R) (hi : i ∈ S)
    (hX : X ∈ contacts L i) (hu : u ∈ X)
    (path : (edgeGraph (L.lowPrefix (Route.top L i))).Reachable u v) :
    (edgeGraph (L.lowPrefix (Bands.Schedules.ceiling d R.level 0.025) ∪
      S.biUnion (candidates W))).Reachable u v := by
  have hf := stays hX
  have band : Band d (L.site i).level (splitAt L i 0.025) :=
    window _ _ (by constructor <;> norm_num)
  have partX := part_eq (top_band L i) (i:=i) rfl (final_cell hf).1 hu
  let B := T ∩ L.lowPrefix (Route.top L i)
  rw [← hT.prefix_reach _ (L.lowPrefix_down (top_band L i).pos)] at path
  have start : u ∈ spanAt B u := spanAt_mem.mpr (.refl _)
  have inside := closed_tree (spanAt_closed B u) start path
  refine inside.mono (edgeGraph_mono ?_)
  intro e he
  obtain ⟨he,hint⟩ := mem_inter.mp he
  obtain ⟨tree,low⟩ := mem_inter.mp he
  rcases lt_or_ge (c e) (splitAt L i 0.025) with cheap|high
  · exact mem_union_left _ (by
      rw [← reg i hi]
      exact cheap_sub (band) low cheap)
  have age := d.band_eq.mpr ⟨(band).1.le.trans high,
    (mem_filter.mp (mem_filter.mp low).1).2⟩
  have zero : L.stage e = 0 := (mem_filter.mp low).2.resolve_right
    (by rw [age,←d.succ]; exact lt_irrefl _)
  refine mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨X,hX,?_⟩⟩)
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨Multiset.mem_toFinset.mpr
    (base_edge W tree zero),low⟩,?_⟩,high⟩
  rw [partX]
  refine mem_insideEdges.mpr ⟨(mem_insideEdges.mp hint).1,?_⟩
  intro a ha
  exact spanAt_mem.mpr ((spanAt_mem.mp ((mem_insideEdges.mp hint).2 a ha)).mono
    (edgeGraph_mono inter_subset_right))


private def chosen (X : Piece (n+1)) := if h : X.Nonempty then h.choose else 0

theorem matching_bound (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (reg : ∀ i ∈ S, L.site i = R)
    (far : ∀ i ∈ S, farClass L i)
    (third : ∀ i ∈ S, Exceptional L i (part L (splitAt L i 0.025))) (ne : S.Nonempty) :
    S.card + 2 ≤ (L.localPlan R).pieces.card + (S.biUnion (candidates W)).card := by
  let t := Bands.Schedules.ceiling d R.level 0.025
  have w : Band d R.level t := window _ _ (by constructor <;> norm_num)
  have glue (i) (hi : i ∈ S) : Connected L i (part L t) :=
    prefix_connected (by rw [reg i hi];exact w)
  have tr (i) (hi : i ∈ S) : Exceptional L i (part L t) := by
    unfold t
    rw [←reg i hi]
    exact third _ hi
  let A := S.biUnion (contacts L)
  have fin : A ⊆ (L.localPlan R).final := by
    intro X hX
    obtain ⟨i,hi,hX⟩ := mem_biUnion.mp hX
    rw [← reg i hi]
    exact stays hX
  have valid (X) (hX : X ∈ A) : chosen X ∈ X := by
    have nx := (R.mem_children.mp ((L.localPlan _).final_sub (fin hX))).1.nonempty
    rw [chosen,dite_eq_left nx]
    exact nx.choose_spec
  let F := L.lowPrefix t
  let G := F ∪ S.biUnion (candidates W)
  let V := A.image chosen
  have sub : ∀ i ∈ S, (contacts L i).image (part L t) ⊆ V.image (spanAt F) := by
    intro i hi K hK
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hK
    have h : X ∈ A := mem_biUnion.mpr ⟨i,hi,hX⟩
    exact mem_image.mpr ⟨chosen X,mem_image_of_mem _ h,
      (part_eq w (i:=i) (congrArg Bands.Region.level (reg i hi)) ((R.mem_children.mp ((L.localPlan R).final_sub (fin h))).1) (valid X h)).symm⟩
  have compare : (V.image (spanAt G)).card ≤ (L.localPlan R).pieces.card := by
    let classOf := cluster R.graph (L.localPlan R).final
    have hs : A.image classOf ⊆ (L.localPlan R).pieces := image_mono (f:=classOf) fin
    rw [show V = A.image chosen from rfl,image_image]
    refine le_trans (image_rank A (fun X => spanAt G (chosen X)) classOf ?_) (card_le_card hs)
    intro X hx Y hy same
    obtain ⟨i,hi,p⟩ := mem_biUnion.mp hx
    have eq := reg i hi
    have fx := fin hx
    have fy := fin hy
    dsimp only [classOf] at same
    rw [←eq] at fx fy same
    exact span_eq_iff.mpr (labels_reach hT reg hi p (valid X hx)
      (final_prefix rfl fx fy (valid X hx) (valid Y hy) same))
  exact (exceptional_count (colors full reg far glue tr) sub ne).trans
    ((span_add V F (S.biUnion (candidates W))).trans (Nat.add_le_add_right compare _))

theorem distinct_offers (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (reg : ∀ i ∈ S, L.site i = R)
    (far : ∀ i ∈ S, farClass L i)
    (third : ∀ i ∈ S, Exceptional L i (part L (splitAt L i 0.025))) :
    ∃ f : S → Fin ((L.localPlan R).pieces.card - 2) ⊕ Label (n+1), Function.Injective f ∧
      ∀ i e, f i = Sum.inr e → e ∈ candidates W i.val := by
  apply assign_with_fees
  intro A sub ne
  have le := matching_bound W hT full (fun i hi => reg i (sub hi))
    (fun i hi => far i (sub hi)) (fun i hi => third i (sub hi)) ne
  exact (show ∀ a k b : ℕ, a + 2 ≤ k + b → a ≤ k - 2 + b by omega) _ _ _ le

end Reservations.Manuscript.Sparse.Triangle
