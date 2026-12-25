import Shift.Retained

/-!
# Reoptimizing the orientation and principal component after skipping

Keep exactly the old unordered pair of children. Consider every newly
available component in both orientations. The maximum has rate at least
as high as the old choice, which implies the required eligibility.
-/
namespace Reservations.ShiftMachine
open MetricTSP Bands Region Finset

def sameEnds (p q : Node × Node) := (p == q) || ((p.2,p.1) == q)
def contenders (A : Pool) (p : Node × Node) := A.filter fun q => sameEnds p q.1.1
def lead (A : Pool) := (A.insertionSort (fun a b => rate b.2 ≤ rate a.2)).headD default
def refit (p : Environment) (L : Nodes) (e : Node × Node) :=
  (lead (contenders (listing p L) e)).1

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {R : Bands.Region d} {s t : Step n}
  {a : Event} {q : Cells.Query} {L : Nodes} {r : Rated}

lemma lead_spec {A : Pool} (hne : A ≠ []) :
    lead A ∈ A ∧ ∀ b ∈ A, rate b.2 ≤ rate (lead A).2 := by
  let rel := fun a b : Rated => rate b.2 ≤ rate a.2
  let _ : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans Rated rel := ⟨fun _ _ _ huv hvw => le_trans hvw huv⟩
  have hp := List.perm_insertionSort rel A
  have hs := List.pairwise_insertionSort rel A
  unfold lead
  change (A.insertionSort rel).headD default ∈ A ∧
    ∀ b ∈ A, rate b.2 ≤ rate ((A.insertionSort rel).headD default).2
  cases he : A.insertionSort rel with
  | nil =>
    rw [he] at hp
    exact (hne hp.symm.eq_nil).elim
  | cons z zs =>
    rw [he] at hp hs
    refine ⟨hp.mem_iff.mp (List.mem_cons_self ..),fun b hb => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mpr hb) with h|h
    · rw [h]; exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 b h

lemma sameEnds_iff (ha : Carries R s a) {p : Proposal} (L : Nodes)
    (hU : Valid n p.1.1) (hV : Valid n p.1.2) :
    sameEnds (ends n a) p.1 = true ↔ (interpret n L p).ends = s.ends := by
  rw [sameEnds,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  constructor
  · rintro (he|he)
    · simp only [Step.ends,interpret,← he,ha.left,ha.right]
    · simp only [Step.ends,interpret,← he,ha.left,ha.right,Finset.pair_comm]
  · intro h
    rcases Step.alternatives h with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact .inl (Prod.ext (decode_inj (city_valid ..) hU (ha.left.trans hu.symm))
        (decode_inj (city_valid ..) hV (ha.right.trans hv.symm)))
    · exact .inr (Prod.ext (decode_inj (city_valid ..) hU (ha.right.trans hu.symm))
        (decode_inj (city_valid ..) hV (ha.left.trans hv.symm)))

lemma contenders_iff (ha : Carries R s a) (hL : ValidNodes n L) :
    r ∈ contenders (listing (q,xs) L) (ends n a) ↔
      r ∈ listing (q,xs) L ∧ (interpret n L r.1).ends = s.ends := by
  rw [contenders,List.mem_filter]
  apply and_congr_right
  intro h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨hu,hv,_⟩ := triples_iff.mp (List.mem_filter.mp hp).1
  exact sameEnds_iff ha _ (hL _ hu) (hL _ hv)

lemma contender (hq : Ready q R) (ha : Carries R s a) (hL : ValidNodes n L)
    (hl : t.live = family n L) (ht : t.Available R) (he : t.ends = s.ends) :
    ∃ r ∈ contenders (listing (q,xs) L) (ends n a),
      (rate r.2 : ℝ) = (t.trial (edgeVec n xs)).z := by
  obtain ⟨p,hp,rfl⟩ := proposals_complete hq.toContext hL hl ht
  let r : Rated := (p,values (q.1,xs) p)
  have hm : r ∈ listing (q,xs) L := List.mem_map.mpr ⟨p,hp,rfl⟩
  refine ⟨r,(contenders_iff ha hL).mpr ⟨hm,he⟩,?_⟩
  rw [rate_eq]
  exact congrArg Incidence.Trial.z (values_spec hq ht)

theorem refit_spec (hq : Ready q R) (ha : Carries R s a) (hs : s.Choice R)
    (hv : ValidNodes n L) (hl : s.live ⊆ family n L) (hr : family n L ⊆ R.children) :
    let t := interpret n L (refit (q,xs) L (ends n a))
    t.Choice R ∧ t.ends = s.ends ∧
      (s.trial (edgeVec n xs)).z ≤ (t.trial (edgeVec n xs)).z := by
  let A := contenders (listing (q,xs) L) (ends n a)
  obtain ⟨u,hu,hu',he,hz⟩ := hs.enlarge (Near.feasible_gap hq.feasible) hl hr
  obtain ⟨r,hr',_⟩ := contender hq ha hv hu hu' he
  obtain ⟨hm,hmax⟩ := lead_spec (A := A) (List.ne_nil_of_mem hr')
  obtain ⟨hh,he'⟩ := (contenders_iff ha hv).mp hm
  obtain ⟨ht,het⟩ := listing_sound hq hv hr hh
  have better (v : Step n) (hl' : v.live = family n L) (hv' : v.Available R)
      (he'' : v.ends = s.ends) :
      (v.trial (edgeVec n xs)).z ≤ ((interpret n L (lead A).1).trial (edgeVec n xs)).z := by
    obtain ⟨w,hw,hw'⟩ := contender hq ha hv hl' hv' he''
    rw [← hw',← het,← rate_eq]
    exact Rat.cast_le.mpr (hmax w hw)
  have hz' := hz.trans (better u hu hu' he)
  exact ⟨⟨ht,hs.inherit_eligibility he' hz',
    fun v h h' h'' => better v h h' (h''.trans he')⟩,he',hz'⟩

end Reservations.ShiftMachine
