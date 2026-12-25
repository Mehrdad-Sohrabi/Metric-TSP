import CloudKeepDistrict
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Filtering a price run into blocks, without repeating any block -/
noncomputable section
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Classical Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 2500000
set_option maxRecDepth 8500

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F K : Cells} {a : Arc} {X : Cell}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {e : Label q.final.card}
    {r : Row} {rows : List Row}

local notation "g₀" => (((n,cs,xs),s),F)

def Plan (P : PriceRun S B) (J : Finset (Piece n)) (T : List Row) : Prop :=
  ∃ (I : List (Label q.final.card)) (f : Label q.final.card → Row),
    I.Nodup ∧ I.toFinset = q.portion P.tree J ∧ T = I.map f ∧
      ∀ e ∈ q.portion P.tree J, RowFor P e (f e)

def Assigned (P : PriceRun S B) (J : Finset (Piece n)) (r : Row) :=
  ∃ e ∈ q.portion P.tree J, RowFor P e r

theorem plan (h : Describes P rows) (hk : reads n K = J) :
    Plan P J (branches n K rows) := by
  obtain ⟨I,f,nd,eq,rfl,ok⟩ := h
  refine ⟨I.filter (within n K ∘ f),f,nd.filter _,?_,
    List.filter_map ..,fun e he => ok e (mem_inter.mp he).1⟩
  ext e
  rw [List.mem_toFinset,List.mem_filter,Region.Schedule.portion,mem_inter,← eq,List.mem_toFinset]
  exact and_congr_right (fun he => within_iff (ok _ (eq ▸ List.mem_toFinset.mpr he))
    (eq ▸ List.mem_toFinset.mpr he) hk)

theorem Plan.nonempty (hj : J ∈ q.blocks.blocks) (h : Plan P J rows) : rows ≠ [] := by
  obtain ⟨I,f,_,eq,rfl,_⟩ := h
  have hT : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
  have size := q.basis_card hj (q.portion_forest hT hj)
  have two : 2 ≤ J.card := (q.blocks.cases _ hj).elim (fun he => he.1.ge)
    (fun he => le_trans (by decide) he.size)
  intro nil
  rw [List.map_eq_nil_iff.mp nil,List.toFinset_nil] at eq
  rw [← eq,card_empty] at size
  omega

theorem Plan.sound (h : Plan P J rows) (hr : r ∈ rows) : Assigned P J r := by
  obtain ⟨I,f,nd,eq,rfl,ok⟩ := h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  have ht : e ∈ q.portion P.tree J := eq ▸ List.mem_toFinset.mpr he
  exact ⟨e,ht,ok _ ht⟩

theorem Assigned.district_eq (h : Context R cs xs s) (hf : reads n F = q.final)
    (hj : J ∈ q.blocks.blocks) (hr : Assigned P J r) :
    reads n (district g₀ r.1.1) = J := by
  obtain ⟨e,he,ok⟩ := hr
  exact (location_spec h hf ok hj (mem_inter.mp he).2).2

theorem branches_unique {A B : Cells} (eq : reads n A = reads n B) :
    branches n A rows = branches n B rows := by
  have same : within n A = within n B := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [within,Bool.and_eq_true,listedIn_iff,← reads_iff,eq]
  rw [branches,branches,same]

theorem rows_clean (h : Describes P rows) : rows.Nodup := by
  obtain ⟨I,f,nd,eq,rfl,ok⟩ := h
  apply List.Nodup.map_on _ nd
  intro e he g hg same
  have a := (ok e (eq ▸ List.mem_toFinset.mpr he)).ends
  have b := (ok g (eq ▸ List.mem_toFinset.mpr hg)).ends
  rw [same] at a
  obtain ⟨i,j,rfl,hi,hj⟩ := a
  obtain ⟨x,y,rfl,hx,hy⟩ := b
  rw [q.U_inj (hi.symm.trans hx),q.U_inj (hj.symm.trans hy)]

theorem delegates_spec (h : Context R cs xs s) (hf : reads n F = q.final)
    (hT : Describes P rows) :
    ∃ (I : List (Finset (Piece n))) (f : Finset (Piece n) → Row),
      I.Nodup ∧ I.toFinset = q.blocks.blocks ∧ delegates g₀ rows = I.map f ∧
      ∀ J ∈ q.blocks.blocks, Assigned P J (f J) := by
  let key := fun r : Row => reads n (district g₀ r.1.1)
  have cover (r) (hr : r ∈ rows) : key r ∈ q.blocks.blocks ∧ Assigned P (key r) r := by
    obtain ⟨I,f,_,eq,lab,ok⟩ := hT
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (lab ▸ hr)
    have ht : e ∈ P.tree := eq ▸ List.mem_toFinset.mpr he
    obtain ⟨J,hj,hJ⟩ := mem_biUnion.mp ((q.portion_all P.search.sub).symm ▸ ht :
      e ∈ q.blocks.blocks.biUnion (q.portion P.tree))
    have a : Assigned P J (f e) := ⟨e,hJ,ok _ ht⟩
    rw [show key (f e) = J from a.district_eq h hf hj]
    exact ⟨hj,a⟩
  have inj (r) (hr : r ∈ delegates g₀ rows) (t) (ht : t ∈ delegates g₀ rows)
      (same : key r = key t) : r = t := by
    have a := of_decide_eq_true (List.mem_filter.mp hr).2
    have b := of_decide_eq_true (List.mem_filter.mp ht).2
    have hh := branches_unique (rows:=rows) (A:=district g₀ r.1.1) (B:=district g₀ t.1.1) same
    rw [hh] at a
    have hp := plan hT (K:=district g₀ t.1.1) rfl
    have ne := hp.nonempty (cover t (List.mem_filter.mp ht).1).1
    cases eq : branches n (district g₀ t.1.1) rows with
    | nil => exact (ne eq).elim
    | cons => rw [eq,List.headD_cons] at a b; exact a.trans b.symm
  have ex (J) (hj : J ∈ q.blocks.blocks) :
      ∃ r ∈ delegates g₀ rows, key r = J ∧ Assigned P J r := by
    have hs : (q.portion P.tree J).Nonempty := by
      have tree : Forest P.tree q.F := ⟨P.search.sub,P.search.forest,P.search.complete⟩
      have size := q.basis_card hj (q.portion_forest tree hj)
      rcases q.blocks.cases _ hj with b|b
      · exact card_pos.mp (by omega)
      have := b.size
      exact card_pos.mp (by omega)
    obtain ⟨e,he⟩ := hs
    obtain ⟨I,f,nd,eq,out,ok⟩ := hT
    have a : Assigned P J (f e) := ⟨e,he,ok e (mem_inter.mp he).1⟩
    have hp := plan (P:=P) (rows:=rows) ⟨I,f,nd,eq,out,ok⟩ (a.district_eq h hf hj)
    have ne := hp.nonempty hj
    cases lab : branches n (district g₀ (f e).1.1) rows with
    | nil => exact (ne lab).elim
    | cons t ts =>
      have hit : t ∈ branches n (district g₀ (f e).1.1) rows := by rw [lab]; simp
      have ht := hp.sound hit
      have eqk : key t = J := ht.district_eq h hf hj
      have same := branches_unique (rows:=rows) (A:=district g₀ t.1.1) (B:=district g₀ (f e).1.1)
        (eqk.trans (a.district_eq h hf hj).symm)
      refine ⟨t,List.mem_filter.mpr ⟨(List.mem_filter.mp hit).1,?_⟩,eqk,ht⟩
      rw [leads,same,lab,List.headD_cons]
      simp
  choose! f mem matchKey ass using ex
  refine ⟨(delegates g₀ rows).map key,f,List.Nodup.map_on inj ((rows_clean hT).filter _),
    ?_,?_,ass⟩
  · ext J
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact (cover r (List.mem_filter.mp hr).1).1
    exact fun hj => ⟨_,mem _ hj,matchKey _ hj⟩
  rw [List.map_map]
  symm
  refine Eq.trans ?_ (List.map_id _)
  apply List.map_congr_left
  intro r hr
  have hk := (cover r (List.mem_filter.mp hr).1).1
  exact inj _ (mem _ hk) _ hr (matchKey _ hk)

end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.delegates_spec
