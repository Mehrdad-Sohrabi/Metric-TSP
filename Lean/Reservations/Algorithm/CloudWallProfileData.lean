import CloudWallActivate
import CloudWallScanTime
import CloudKeepEntries
import CloudKeepEdgeTime
import CloudKeepEntriesTime
import CloudWallTrace
import CloudKeepAssemblyTime
import CloudWallActivateTime
import CloudWallCutoffTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# A finite list of active sets for arbitrary retention predicates

Among arriving directions, the origin sides that contain a fixed cell
are nested. A retained strict ancestor therefore deletes a suffix in
order of their sizes. This holds even when the predicate depends on
the complete history of the retention procedure.
-/
noncomputable section
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
set_option quotPrecheck false
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
    (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
    (r : Fin n) (P : d.Region)
local notation "ℱ" => portionAt (T:=T) C L hc hK
local notation "seen" => HeadTripod.active (T:=T) hn C L hc hK r
local notation "hits" => Flex.reaching hn C (ℱ) r P.P
local notation "origin" => fun i : Rows C => sideOf (paidAdj C i.1) i.2
local notation "ℒ" => ofBands d hn

def rankGate (n k : ℕ) (A : Finset (Fin n)) := k < A.card

theorem seen_iff (K : Finset (Fin n) → Prop) (i : Rows C) :
    i ∈ seen K P ↔ i ∈ (hits) ∧
      ∀ E ∈ (ℒ).sets, P.P ⊂ E → E ⊆ (origin) i → ¬ K E := by
  simp only [HeadTripod.active,Flex.reaching,mem_filter,mem_univ,true_and]
  have ne := P.upper.nonempty
  rw [arrival_iff hn _ _ _ _ (aboveKeep_single K P.P) (aboveKeep_self _ _) ne]
  exact and_congr Iff.rfl (forall_congr' fun E => forall_congr' fun _ =>
    forall_congr' fun he => forall_congr' fun _ => not_congr (aboveKeep_above ne he))

theorem hits_sub {i : Rows C} (hit : i ∈ (hits)) : P.P ⊆ (origin) i := by
  have h := (mem_filter.mp hit).2
  unfold arrives at h
  rw [← h]
  exact starOf_sub hn (hsingle:=onlyAt_single (D:=P.P)) _ _ _ _

theorem rank_iff (k : ℕ) (i : Rows C) :
    i ∈ seen (rankGate n k) P ↔ i ∈ (hits) ∧
      (((origin) i).card ≤ k ∨ ((origin) i).card ≤ P.P.card) := by
  rw [seen_iff]
  refine and_congr_right fun hi => ?_
  constructor
  · intro small
    by_cases hle : ((origin) i).card ≤ P.P.card
    · exact .inr hle
    have sub := hits_sub hn C L hc hK r P hi
    have lt : P.P ⊂ (origin) i := ⟨sub,fun h => hle (card_le_card h)⟩
    exact .inl (le_of_not_gt (small _ (sideOf_mem hn _ _) lt le_rfl))
  intro size E _ sub hsup he
  have lb := card_lt_card sub
  have ub := card_le_card hsup
  unfold rankGate at he
  omega

theorem rank_represents (K : Finset (Fin n) → Prop) :
    ∃ k ∈ List.range (n+1), seen K P = seen (rankGate n k) P := by
  by_cases nonempty : (seen K P).Nonempty
  · obtain ⟨j,hj,longest⟩ := (seen K P).exists_max_image (fun i => ((origin) i).card) nonempty
    have sub := (seen_iff hn C L hc hK r P K j (T:=T)).mp hj
    have start := hits_sub hn C L hc hK r P sub.1
    refine ⟨((origin) j).card,List.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa using card_le_univ ((origin) j))),?_⟩
    ext i
    rw [rank_iff]
    constructor
    · intro hi
      exact ⟨((seen_iff hn C L hc hK r P K i (T:=T)).mp hi).1,.inl (longest i hi)⟩
    rintro ⟨hi,le⟩
    have sub' := hits_sub hn C L hc hK r P hi
    have le' : ((origin) i).card ≤ ((origin) j).card :=
      le.elim id (fun h => h.trans (card_le_card start))
    have small : (origin) i ⊆ (origin) j := by
      rcases (ℒ).laminar _ (sideOf_mem hn (paidAdj C i.1) i.2)
          _ (sideOf_mem hn (paidAdj C j.1) j.2) with h|h|h
      · exact h
      · exact (eq_of_subset_of_card_le h le').symm.le
      obtain ⟨a,ha⟩ := P.upper.nonempty
      exact (disjoint_left.mp h (sub' ha) (start ha)).elim
    exact (seen_iff hn C L hc hK r P K i (T:=T)).mpr
      ⟨hi,fun E he hE hu => sub.2 E he hE (hu.trans small)⟩
  refine ⟨0,List.mem_range.mpr (Nat.succ_pos _),?_⟩
  ext i
  rw [rank_iff]
  constructor
  · exact fun hi => (nonempty ⟨i,hi⟩).elim
  rintro ⟨hi,le⟩
  have bound : ((origin) i).card ≤ P.P.card :=
    le.elim (fun h => h.trans (Nat.zero_le _)) id
  refine (seen_iff hn C L hc hK r P K i (T:=T)).mpr ⟨hi,?_⟩
  intro E _ sub hs
  exact ((card_lt_card sub).not_ge ((card_le_card hs).trans bound)).elim

end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.rank_represents
end

/-! Identify precisely the two prominent remaining children. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 MetricTSP Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300

def prominent (G : Graph) (Z : Cells) (D A : Cell) :=
  !(Flex.omitted G.1 Z A) && decide (1 / 2 ≤ crossing G.1 G.2 A (minus G.1 D))

def wrong (G : Graph) (Z : Cells) (D U V A : Cell) :=
  prominent G Z D A != (equalCity G.1 A U || equalCity G.1 A V)

def paired (G : Graph) (Z : Cells) (D U V : Cell) (H : Cells) :=
  (H.filter (wrong G Z D U V)).isEmpty

def others (n : ℕ) (H : Cells) (U : Cell) :=
  (H.filter fun V => !(equalCity n U V)).map (Prod.mk U)

def orders (n : ℕ) (H : Cells) := H.flatMap (others n H)

theorem mem_orders_iff (n : ℕ) (H : Cells) (U V : Cell) :
    (U,V) ∈ orders n H ↔ U ∈ H ∧ V ∈ H ∧ members n U ≠ members n V := by
  simp only [orders,List.mem_flatMap,others,List.mem_map,List.mem_filter,
    Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,⟨hb,ne⟩,rfl,rfl⟩
    exact ⟨ha,hb,ne⟩
  rintro ⟨ha,hb,ne⟩
  exact ⟨_,ha,_,⟨hb,ne⟩,rfl,rfl⟩

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
    {hn : 0 < n+1} {C : ChildTrees d} {hx : x ∈ subtourLP (n+1)} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label (n+1))} {hK : IsKruskal (-c) K₀}
    {Z H : Cells} {D U V A : Cell} {P : d.Region}
    {u v i : Fin P.children.card} {en : Finset (Fin (n+1)) → Prop} {xs : List ℚ}
local notation "zone" => HeadSite.Access.actual hn C L hc hK (T:=T) en P

structure KidList (P : d.Region) (H : Cells) : Prop where
  kids : ∀ A ∈ H, ∃ i, members (n+1) A = P.kid i
  covers : ∀ i, ∃ A ∈ H, members (n+1) A = P.kid i

variable (hz : ∀ B, B ∈ L.removals ↔ ∃ q ∈ Z, members (n+1) q = B)
    (data : edgeVec (n+1) xs = x) (hd : members (n+1) D = P.P)
    (hu : members (n+1) U = P.kid u) (hv : members (n+1) V = P.kid v)

include hz data hd

theorem prominent_iff (hi : members (n+1) A = P.kid i) :
    prominent (n+1,xs) Z D A = true ↔ i ∈ (zone).large := by
  have share :
      (1 / 2 ≤ crossing (n+1) xs A (minus (n+1) D)) ↔ 1/2 ≤ P.outer (P.kid i) := by
    rw [← Rat.cast_le (K:=ℝ),Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
      crossing_eq,minus_eq,data,hd,hi]
    rfl
  have same : i ∈ (zone).large ↔ i ∈ HeadTripod.remaining L P ∧ 1/2 ≤ P.outer (P.kid i) := by
    rw [HeadTripod.Cell.large,mem_filter]
    unfold HeadSite.Access.actual
    split <;> rfl
  simp only [prominent,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    Flex.omitted_iff,← hz,hi,decide_eq_true_eq,share,same,HeadTripod.remaining,
    mem_filter,mem_univ,true_and]

include hu hv

theorem wrong_iff (hi : members (n+1) A = P.kid i) :
    wrong (n+1,xs) Z D U V A ≠ true ↔
      (i ∈ (zone).large ↔ i ∈ ({u,v} : Finset (Fin P.children.card))) := by
  have kp (p q : Fin P.children.card) : P.kid p = P.kid q ↔ p = q :=
    ⟨fun h => P.kid_inj h,congrArg _⟩
  have neq (a b : Bool) : (a != b) ≠ true ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  simp only [wrong,neq,prominent_iff (T:=T) (hn:=hn) (C:=C) (hc:=hc) (hK:=hK)
    (en:=en) hz data hd hi,Bool.or_eq_true,equalCity_iff,hi,hu,hv,kp,mem_insert,mem_singleton]

theorem paired_iff (list : KidList P H) :
    paired (n+1,xs) Z D U V H = true ↔ (zone).large = {u,v} := by
  simp only [paired,List.isEmpty_iff,List.filter_eq_nil_iff]
  have test := fun {i : Fin P.children.card} {A : Cell} (hi : members (n+1) A = P.kid i) =>
    wrong_iff (T:=T) (hn:=hn) (C:=C) (hc:=hc) (hK:=hK) (en:=en) hz data hd hu hv hi
  constructor
  · intro all
    ext i
    obtain ⟨A,hA,hi⟩ := list.covers i
    exact (test hi).mp (all _ hA)
  intro eq A hA
  obtain ⟨i,hi⟩ := list.kids A hA
  exact (test hi).mpr (by rw [eq])

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.paired_iff

/-! Exactly one record per original region, independent of repeated
occurrences in the hierarchy, and all original nodes used in side tests. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar MetricTSP Bands
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 6600

def allNodes (n : ℕ) (B : List Cluster) :=
  List.range n :: B.flatMap (fun b => b.2.1 :: b.2.2)

def recordAt (n : ℕ) (B : List Cluster) (D : Cell) :=
  (B.filter fun b => equalCity n D b.2.1).headD (0,[],[])

def uniqueRecords (n : ℕ) (B : List Cluster) :=
  (distinctCells n (B.map fun b => b.2.1)).map (recordAt n B)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {B : List Cluster}
    {b : Cluster} {P : d.Region} {D : Cell}

theorem node_iff (h : Clusters d B) (A : Piece n) :
    A ∈ d.nodes ↔ ∃ U ∈ allNodes n B, members n U = A := by
  constructor
  · intro ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨_,List.mem_cons_self,members_all n⟩
    obtain ⟨P,_,hp⟩ := mem_biUnion.mp ha
    obtain ⟨b,hb,ok⟩ := h.complete P
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b,hb,List.mem_cons_self⟩),
        ok.parent⟩
    rw [← ok.child,List.mem_toFinset] at hp
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hp
    exact ⟨U,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨b,hb,List.mem_cons_of_mem _ hU⟩),rfl⟩
  rintro ⟨U,hU,rfl⟩
  rcases List.mem_cons.mp hU with rfl|hU
  · rw [members_all]
    exact mem_insert_self ..
  obtain ⟨b,hb,hU⟩ := List.mem_flatMap.mp hU
  obtain ⟨P,ok⟩ := h.sound b hb
  rcases List.mem_cons.mp hU with rfl|hU
  · rw [ok.parent]
    exact node_region P
  exact node_child P (by rw [← ok.child,List.mem_toFinset]; exact List.mem_map.mpr ⟨_,hU,rfl⟩)

theorem recordAt_spec (h : Clusters d B) (hd : members n D = P.P) :
    ClusterFor P (recordAt n B D) := by
  obtain ⟨b,hb,ok⟩ := h.complete P
  let Q := B.filter fun b => equalCity n D b.2.1
  have mem : b ∈ Q := List.mem_filter.mpr ⟨hb,(equalCity_iff ..).mpr
    (hd.trans ok.parent.symm)⟩
  have hit : recordAt n B D ∈ Q := by
    change Q.headD (0,[],[]) ∈ Q
    cases e : Q with
    | nil => rw [e] at mem; exact (List.not_mem_nil mem).elim
    | cons => exact List.mem_cons_self
  obtain ⟨here,eq⟩ := List.mem_filter.mp hit
  obtain ⟨R,good⟩ := h.sound _ here
  have hP : P = R := Region.P_injective
    (hd.symm.trans (((equalCity_iff ..).mp eq).trans good.parent))
  exact hP.symm ▸ good

theorem recordAt_congr {E : Cell} (he : members n D = members n E) :
    recordAt n B D = recordAt n B E := by
  unfold recordAt
  congr 1
  refine List.filter_congr ?_
  intro b _
  exact Bool.eq_iff_iff.mpr (by simp only [equalCity_iff,he])

theorem uniqueRecords_spec (h : Clusters d B) :
    ∃ (I : List d.Region) (f : d.Region → Cluster), I.Nodup ∧
      (∀ P, P ∈ I) ∧ uniqueRecords n B = I.map f ∧ ∀ P, ClusterFor P (f P) := by
  choose g _hg good using h.complete
  let f := fun P => recordAt n B (g P).2.1
  let Q := distinctCells n (B.map fun b => b.2.1)
  have spec : (Q.map (members n)).Nodup ∧ ∀ A, A ∈ Q.map (members n) ↔
      ∃ b ∈ B, members n b.2.1 = A := by
    have hh := distinct_spec n (B.map fun b => b.2.1) [] (by simp)
    refine ⟨hh.1,fun A => ?_⟩
    simpa only [Q,distinctCells,List.map_nil,List.not_mem_nil,or_false,List.map_map,
      List.mem_map,Function.comp_def] using hh.2 A
  have align (L : Cells) (ok : ∀ U ∈ L, ∃ P : d.Region, members n U = P.P) :
      ∃ I : List d.Region, I.map Region.P = L.map (members n) ∧
        L.map (recordAt n B) = I.map f := by
    induction L with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons A L ih =>
      obtain ⟨P,hP⟩ := ok A List.mem_cons_self
      obtain ⟨I,e,key⟩ := ih (fun U hu => ok U (List.mem_cons_of_mem _ hu))
      have eq : recordAt n B A = f P := recordAt_congr (hP.trans (good P).parent.symm)
      exact ⟨P::I,by simp only [List.map_cons,e,hP],by simp only [List.map_cons,key,eq]⟩
  have present : ∀ U ∈ Q, ∃ P : d.Region, members n U = P.P := by
    intro U hu
    obtain ⟨b,hb,e⟩ := (spec.2 _).mp (List.mem_map.mpr ⟨U,hu,rfl⟩)
    obtain ⟨P,ok⟩ := h.sound b hb
    exact ⟨P,e.symm.trans ok.parent⟩
  obtain ⟨I,e,key⟩ := align Q present
  refine ⟨I,f,List.Nodup.of_map _ (e.symm ▸ spec.1),?_,key,
    fun P => recordAt_spec h (good P).parent⟩
  intro P
  obtain ⟨b,hb,ok⟩ := h.complete P
  have m : P.P ∈ I.map Region.P := e.symm ▸ (spec.2 _).mpr ⟨b,hb,ok.parent⟩
  obtain ⟨R,hR,eq⟩ := List.mem_map.mp m
  exact (Region.P_injective eq) ▸ hR

theorem kidList_of_cluster {c' x' : Vec (n+1)} {d' : Bands c' x'} {R : d'.Region}
    (h : ClusterFor R b) : KidList R b.2.2 := by
  constructor
  · intro U hu
    have kid : members (n+1) U ∈ R.children := by
      rw [← h.child,List.mem_toFinset]
      exact List.mem_map.mpr ⟨_,hu,rfl⟩
    obtain ⟨i,hi⟩ := R.kid_onto kid
    exact ⟨i,hi.symm⟩
  intro i
  have hi := R.kid_mem i
  rw [← h.child,List.mem_toFinset] at hi
  exact List.mem_map.mp hi

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.uniqueRecords_spec
#print axioms Reservations.Paper.Proposals.Site.node_iff

/-! Cost of region enumeration and detecting the two prominent children. -/
namespace Reservations.Paper.Proposals.Site
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
abbrev publicCode := encPair graphCode nodesCode
abbrev poleCode := encPair publicCode nodeCode
abbrev pairCode := encPair poleCode sidesCode
abbrev catalogCode := encPair encUnary (encList clusterCode)

section
attribute [local irreducible] encRat encNat encUnary encPair encList minus crossing
  equalCity Flex.omitted distinctCells

theorem prominent_poly :
    ComputableInPolyTime
      (fun p : ((Graph × Cells) × Cell) × Cell => prominent p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair poleCode nodeCode) encBool := by
  have p := fst poleCode nodeCode
  have a := snd poleCode nodeCode
  have g := p.fst'.fst'
  have rem := Flex.omitted_poly.comp ((g.fst'.prod a).prod p.fst'.snd')
  have out := minus_poly.comp (g.fst'.prod p.snd')
  have b := crossing_poly.comp (g.prod (a.prod out))
  exact bool_and' (bool_not.comp rem) (rat_le' (const (1/2)) b)

attribute [local irreducible] prominent

theorem wrong_poly :
    ComputableInPolyTime
      (fun p : (((Graph × Cells) × Cell) × Cell × Cell) × Cell =>
        wrong p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair pairCode nodeCode) encBool := by
  have p := fst pairCode nodeCode
  have a := snd pairCode nodeCode
  have pre := prominent_poly.comp (p.fst'.prod a)
  have u := p.fst'.fst'.fst'.fst'.prod a
  exact pre.bne (bool_or' (equalCity_poly.comp (u.prod p.snd'.fst'))
    (equalCity_poly.comp (u.prod p.snd'.snd')))

attribute [local irreducible] wrong

theorem paired_poly :
    ComputableInPolyTime
      (fun p : (((Graph × Cells) × Cell) × Cell × Cell) × Cells =>
        paired p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair pairCode nodesCode) encBool :=
  (listIsEmpty' nodeCode).comp (filterWith wrong_poly
    (fst pairCode nodesCode) (snd pairCode nodesCode))

theorem others_poly :
    ComputableInPolyTime (fun p : (ℕ × Cells) × Cell => others p.1.1 p.1.2 p.2)
      (encPair bookCode nodeCode) (encList sidesCode) := by
  have p := fst bookCode nodeCode
  have u := snd bookCode nodeCode
  have l := filterWith (bool_not.comp equalCity_poly) (p.fst'.prod u) p.snd'
  exact mapWith (id' (encIn:=sidesCode)) u l

attribute [local irreducible] others

theorem orders_poly :
    ComputableInPolyTime (fun p : ℕ × Cells => orders p.1 p.2)
      bookCode (encList sidesCode) :=
  flatMapWith others_poly id' (snd encUnary nodesCode)

theorem allNodes_poly :
    ComputableInPolyTime (fun p : ℕ × List Cluster => allNodes p.1 p.2)
      catalogCode nodesCode := by
  have u := (snd encBool clusterCode).snd'
  have l := flatMapWith ((cons nodeCode).comp u) (const true)
    (snd encUnary (encList clusterCode))
  exact (cons nodeCode).comp ((binary_range.comp (fst encUnary (encList clusterCode))).prod l)

theorem recordAt_poly :
    ComputableInPolyTime (fun p : (ℕ × List Cluster) × Cell => recordAt p.1.1 p.1.2 p.2)
      (encPair catalogCode nodeCode) clusterCode := by
  have p := fst catalogCode nodeCode
  have u := snd catalogCode nodeCode
  have eq := equalCity_poly.comp ((fst inclusionCode clusterCode).prod
    (snd inclusionCode clusterCode).snd'.fst')
  exact listHeadDWithInput (filterWith eq (p.fst'.prod u) p.snd') (const (0,[],[]))

attribute [local irreducible] recordAt

theorem uniqueRecords_poly :
    ComputableInPolyTime (fun p : ℕ × List Cluster => uniqueRecords p.1 p.2)
      catalogCode (encList clusterCode) := by
  have list := mapWith (snd encBool clusterCode).snd'.fst' (const true)
    (snd encUnary (encList clusterCode))
  exact mapWith recordAt_poly id' (distinctCells_poly.comp
    ((fst encUnary (encList clusterCode)).prod list))

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.paired_poly
#print axioms Reservations.Paper.Proposals.Site.orders_poly
#print axioms Reservations.Paper.Proposals.Site.uniqueRecords_poly

/-! Both walks consume precisely the same original edge portions.
Each original edge has two orientations, irrespective of the order of
the endpoints stored in the child tree input. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 MetricTSP Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6900

def inputs (n r : ℕ) (X : Cells) (J : List Link) :=
  (oriented (J.map (clearRoot r))).map (attachAtlas (atlas n (byCity n X)))

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
    {hn : 0 < n} {C : ChildTrees d} {hx : x ∈ subtourLP n} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label n)} {hK : IsKruskal (-c) K₀}
    {r : Fin n} {M : Priority} {J : List Link} {X : Cells}
local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK
local notation "ℒ" => ofBands d hn

def Enumerated (hn : 0 < n) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (hK : IsKruskal (-c) K₀) (T : Finset (Label n))
    (r : Fin n) (M : Priority) (U : List InputRow) : Prop :=
  ∃ (I : List (Rows C)) (f : Rows C → InputRow), I.Nodup ∧ I.toFinset = univ ∧
    U = I.map f ∧ ∀ i, Frames hn C L hc hK T r M i (f i)

local notation "ready" => Enumerated hn C L hc hK T r M

theorem Enumerated.perm {U V : List InputRow} (h : ready U) (he : V.Perm U) :
    ready V := by
  obtain ⟨I,f,hi,hfull,rfl,hf⟩ := h
  have hp : Relation.Comp (· = List.map f ·) List.Perm V I := by
    rw [List.eq_map_comp_perm]
    exact he
  obtain ⟨I',e,hp⟩ := hp
  refine ⟨I',f,hp.nodup_iff.mpr hi,?_,e,hf⟩
  ext i
  rw [List.mem_toFinset,hp.mem_iff,← List.mem_toFinset,hfull]

theorem inputs_spec (hj : OriginalsEither C J)
    (list : ListsFamily (ℒ) X) (hr : FirstRule (ℒ)) :
    ready (inputs n r.val X J) := by
  obtain ⟨J',horig,perm⟩ := hj.direct
  have eq : (inputs n r.val X J).Perm (inputs n r.val X J') := by
    unfold inputs
    rw [clear_oriented,clear_oriented]
    exact (perm.map _).map _
  refine Enumerated.perm ?_ eq
  have hh : ListsLinks C (ℱ) r (J'.map (clearRoot r.val)) := horig.clear r
  unfold inputs
  obtain ⟨I,f,hi,hall,he,hf⟩ := hh
  have hi' : (I ×ˢ [false,true]).Nodup := hi.product (by simp)
  have ha : (I ×ˢ [false,true]).toFinset = univ := by
    ext ⟨j,b⟩
    have h : j ∈ I := List.mem_toFinset.mp (by rw [hall]; exact mem_univ _)
    cases b <;> simp [h]
  rw [he,oriented_map,List.map_map]
  refine ⟨_,_,hi',ha,rfl,?_⟩
  intro i
  have ho : FamilyOrder hn C (ℱ) r M L.removals (byCity n X) :=
    fun _ => first_order list hr _ _
  refine ⟨attachAtlas_spec hn C (ℱ) r M L.removals (byCity_lists list) ho (hf i.1) i.2,?_⟩
  exact first_order list hr _ _

end

open Turing Turing.MultiTapeTM ComputableInPolyTime
abbrev inputsCode := encPair (encPair (encPair encUnary encNat) nodesCode) wholeLinksCode
section
attribute [local irreducible] encNat encRat encList encPair encUnary byCity oriented atlas attachAtlas
  clearRoot

theorem inputs_poly : ComputableInPolyTime
    (fun p : ((ℕ × ℕ) × Cells) × List Link => inputs p.1.1.1 p.1.1.2 p.1.2 p.2)
      inputsCode inputRowsCode := by
  have p := fst (encPair (encPair encUnary encNat) nodesCode) wholeLinksCode
  have j := snd (encPair (encPair encUnary encNat) nodesCode) wholeLinksCode
  have x := byCity_poly.comp (p.fst'.fst'.prod p.snd')
  have a := atlas_poly.comp (p.fst'.fst'.prod x)
  have c := clearRoots_poly.comp (p.fst'.snd'.prod j)
  exact mapWith attachAtlas_poly a (oriented_poly.comp c)

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.inputs_spec
#print axioms Reservations.Paper.Proposals.Site.inputs_poly

/-! Exhausting the live row profiles by a single unary size parameter. -/
namespace Reservations.Paper.Proposals.Site
open Flex Finset SmallCut TSPGap Laminar Laminar.HeadT1 Laminar.HeadSite
  Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 6300
set_option quotPrecheck false

abbrev Mode := Bool × ℕ

def modes (n : ℕ) : List Mode :=
  (true,0) :: (List.range (n+1)).map (Prod.mk false)

def closeEnough (n k : ℕ) (D A : Cell) :=
  (List.range (k+1)).contains (depth n A) ||
    (List.range (depth n D + 1)).contains (depth n A)

def chooseRow (n r : ℕ) (M : Priority) (Y : Cells) (D : Cell) (m : Mode) (v : InputRow) :=
  admitted n r M Y D v && (m.1 ||
    (atWall n D (routeOf n (seed n r M v)) && closeEnough n m.2 D v.1.1))

def useRows (n r : ℕ) (M : Priority) (Y : Cells) (D : Cell) (m : Mode) (I : List InputRow) :=
  I.filter (chooseRow n r M Y D m)

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
    {hn : 0 < n+1} {C : ChildTrees d} {hx : x ∈ subtourLP (n+1)} {L : d.Schedules hx}
    {hc : IsMetric c} {K₀ : Finset (Label (n+1))} {hK : IsKruskal (-c) K₀}
    {M : Priority} {i : Rows C} {v : InputRow} {D : Cell} {P : d.Region}
    {Y : Cells} {en : Finset (Fin (n+1)) → Prop}
local notation "ℱ" => portionAt (T:=T) C (everyEdge d hx) hc hK
local notation "r₀" => Fin.last n
local notation "zone" => HeadSite.Access.actual hn C L hc hK (T:=T) en P
local notation "seen" => HeadTripod.active (T:=T) hn C (everyEdge d hx) hc hK r₀
variable (hz : ∀ B, B ∈ L.removals ↔ ∃ q ∈ M.2, members (n+1) q = B)
    (hd : members (n+1) D = P.P)
    (hy : ∀ B ∈ L.removals, en B ↔ ∃ q ∈ Y, members (n+1) q = B)
    (ordering : Convention hn C (portionAt (T:=T) C (everyEdge d hx) hc hK)
      (Fin.last n) M L.removals)

def mask (hn : 0 < n+1) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (hK : IsKruskal (-c) K₀)
    (en : Finset (Fin (n+1)) → Prop) (P : d.Region) (m : Mode) : Finset (Rows C) :=
  (HeadSite.Access.actual hn C L hc hK (T:=T) en P).live.filter fun i =>
    m.1 = true ∨ i ∈ HeadTripod.active (T:=T) hn C (everyEdge d hx) hc hK
      (Fin.last n) (rankGate (n+1) m.2) P

local notation "rowsAt" => mask hn C L hc hK (T:=T) en P

include hz hd hy ordering

theorem chooseRow_iff (h : Frames hn C L hc hK T r₀ M i v) (m : Mode) :
    chooseRow (n+1) n M Y D m v = true ↔ i ∈ rowsAt m := by
  have ne : P.P.Nonempty := P.upper.nonempty
  have row := (seed_spec hn C (ℱ) r₀ M L.removals hz ordering h.input).route hn C (ℱ) r₀
  have hit := atWall_iff hn C (ℱ) r₀ row (D:=D) (hd.symm ▸ ne)
  rw [hd,Fin.val_last] at hit
  have close : closeEnough (n+1) m.2 D v.1.1 = true ↔
      ((sideOf (paidAdj C i.1) i.2).card ≤ m.2 ∨
       (sideOf (paidAdj C i.1) i.2).card ≤ P.P.card) := by
    simp only [closeEnough,Bool.or_eq_true,List.contains_iff_mem,List.mem_range,
      Nat.lt_succ_iff,depth_eq,h.input.start,hd]
  simp only [chooseRow,Bool.and_eq_true,Bool.or_eq_true,admitted_iff hz hd h.input hy,
    hit,close,mask,mem_filter,rank_iff]

theorem useRows_eq {I : List (Rows C)} {f : Rows C → InputRow}
    (nd : I.Nodup) (all : I.toFinset = univ)
    (fr : ∀ j, Frames hn C L hc hK T r₀ M j (f j)) (m : Mode) :
    ∃ J : List (Rows C), J.Nodup ∧ J.toFinset = rowsAt m ∧
      useRows (n+1) n M Y D m (I.map f) = J.map f := by
  refine ⟨I.filter (chooseRow (n+1) n M Y D m ∘ f),nd.filter _,?_,List.filter_map⟩
  ext j
  rw [List.mem_toFinset,List.mem_filter,← List.mem_toFinset,all,and_iff_right (mem_univ _)]
  exact chooseRow_iff hz hd hy ordering (fr j) m

omit hz hd hy ordering in
theorem mask_eq (m : Mode) :
    rowsAt m = (zone).live ∨ ∃ K, rowsAt m = (zone).live.filter (· ∈ seen K P) := by
  rcases m with ⟨b,k⟩
  cases b
  · exact .inr ⟨rankGate (n+1) k,by simp [mask]⟩
  exact .inl (by simp [mask])

omit hz hd hy ordering in
theorem mask_covers {S : Finset (Rows C)}
    (h : S = (zone).live ∨ ∃ K, S = (zone).live.filter (· ∈ seen K P)) :
    ∃ m ∈ modes (n+1), rowsAt m = S := by
  rcases h with rfl|⟨K,rfl⟩
  · exact ⟨(true,0),List.mem_cons_self,by simp [mask]⟩
  obtain ⟨k,hk,eq⟩ := rank_represents hn C (everyEdge d hx) hc hK r₀ P K (T:=T)
  exact ⟨(false,k),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,hk,rfl⟩),by
    rw [eq]
    simp [mask]⟩

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.mask_covers
#print axioms Reservations.Paper.Proposals.Site.useRows_eq

/-! Polynomial time for the full list of arrival prefixes. -/
namespace Reservations.Paper.Proposals.Site
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 6600
abbrev maskCode := encPair encBool encUnary
abbrev sizesCode := encPair (encPair encUnary encUnary) sidesCode
abbrev rankCode := encPair gateCode maskCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair admitted atWall seed
  routeOf depth

theorem modes_poly : ComputableInPolyTime modes encUnary (encList maskCode) := by
  exact (cons maskCode).comp ((const (true,0)).prod
    (mapWith ((fst encBool encUnary).prod (snd encBool encUnary))
      (const false) (range.comp (unary_add' id' (const 1)))))

theorem closeEnough_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Cell × Cell =>
      closeEnough p.1.1 p.1.2 p.2.1 p.2.2) sizesCode encBool := by
  have p := fst (encPair encUnary encUnary) sidesCode
  have q := snd (encPair encUnary encUnary) sidesCode
  have a := depth_poly.comp (p.fst'.prod q.snd')
  have d := depth_poly.comp (p.fst'.prod q.fst')
  exact bool_or' (contains (range.comp (unary_add' p.snd' (const 1))) a)
    (contains (range.comp (unary_add' d (const 1))) a)

attribute [local irreducible] closeEnough

theorem chooseRow_poly :
    ComputableInPolyTime
      (fun p : (Gate × Mode) × InputRow =>
        chooseRow p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair rankCode inputRowCode) encBool := by
  have g := (fst rankCode inputRowCode).fst'
  have m := (fst rankCode inputRowCode).snd'
  have q := snd rankCode inputRowCode
  have n := g.fst'.fst'.fst'
  have d := g.snd'.snd'
  have h := admitted_poly.comp (g.prod q)
  have t := seed_poly.comp (g.fst'.prod q)
  have a := atWall_poly.comp ((n.prod d).prod (routeOf_poly.comp (n.prod t)))
  have e := closeEnough_poly.comp ((n.prod m.snd').prod (d.prod q.fst'.fst'))
  exact bool_and' h (bool_or' m.fst' (bool_and' a e))

attribute [local irreducible] chooseRow

theorem useRows_poly :
    ComputableInPolyTime
      (fun p : (Gate × Mode) × List InputRow =>
        useRows p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair rankCode inputRowsCode) inputRowsCode :=
  filterWith chooseRow_poly (fst rankCode inputRowsCode) (snd rankCode inputRowsCode)

end
end Reservations.Paper.Proposals.Site
#print axioms Reservations.Paper.Proposals.Site.modes_poly
#print axioms Reservations.Paper.Proposals.Site.useRows_poly
