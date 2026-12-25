import CloudKeepSectionList
import CloudSoftAccess
import Reservations.PathParallelReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Both orientations of the test at a heavy edge

For an ordinary child the two usable neighbors are known from the
regional history. The residual tree after removing that child gives
both the separation test and the side on which each chord lands.
-/
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 9400

abbrev Block := Cells × List Row × List Arc
abbrev Panel := History × Cells × List Arc
abbrev Try := Panel × Arc

def highDegree (b : Try) (s w : Cell) :=
  let n := b.1.1.1.1.1.1
  Ribbon.adjacent n b.1.2.2 (b.2.1,w) && (!(equalCity n w b.2.2) && !(equalCity n w s))

def misses (b : Try) (T : Cells) (w : Cell) :=
  let v := b.1.1.1.1
  adjacent v (b.2.1,w) && (!(equalCity v.1.1 w b.2.2) && !(listedIn v.1.1 T w))

def admits (b : Try) (S : Cell) :=
  let v := b.1.1.1.1
  let n := v.1.1
  let J := b.1.2.1
  let a := b.2
  let T := Ribbon.access n b.1.2.2 (avoids n a.1 J) S
  passes v b.1.1.1.2 (a.1,S) &&
    (!(equalCity n a.2 S) && (!(sees J (highDegree b S)) &&
      (!(listedIn n T a.2) && !(sees J (misses b T)))))

def aim (b : Try) :=
  ordinary b.1.1 b.2.1 && (passes b.1.1.1.1 b.1.1.1.2 b.2 &&
    sees b.1.2.1 (admits b))

def fired (z : Panel) (r : Row) :=
  r.2.1.1 && (aim (z,r.1.1) || aim (z,r.1.1.swap))

def direction (z : Panel) (r : Row) :=
  if aim (z,r.1.1) then r.1.1 else r.1.1.swap

def links (T : List Row) := T.map fun r => r.1.1

def tests (H : History) (K : Cells) (T : List Row) :=
  let z := (H,K,links T)
  (T.filter (fired z)).map (direction z)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F K : Cells} {a : Arc} {E : List Arc} {L : List Location}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {T : Labels q.final.card}
    {r : Row} {rows : List Row}

local notation "v₀" => ((n,cs,xs),s)
local notation "h₀" => ((v₀,F),L)
local notation "z₀" => (h₀,K,E)
local notation "u₀" => (members n (Prod.fst a))
local notation "v₁" => (members n (Prod.snd a))

theorem use_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hj : J ∈ q.cyclic) (hu : u₀ ∈ J) (hv : v₁ ∈ J) (ho : u₀ ∈ q.ordinary) :
    passes v₀ F a = true ↔ v₁ ∈ Residual.usable R.graph J u₀ := by
  obtain ⟨hb,bic⟩ := mem_filter.mp hj
  rw [passes_iff h hf,← neighborhood q (mem_filter.mp ho).1 hb bic hu,nextTo,
    mem_filter,and_iff_right (q.blocks.sub _ hb hv)]

theorem limited_iff (hk : reads n K = J) (he : Ribbon.Presents n E (q.indexed T))
    (W : Cell) :
    (!(sees K (highDegree (z₀,a) W))) = true ↔
      ∀ B ∈ J, (q.indexed T).Adj u₀ B → B = v₁ ∨ B = members n W := by
  rw [all_pass]
  simp only [highDegree,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff]
  constructor
  · intro ok B hb edge
    obtain ⟨V,hv,rfl⟩ := reads_iff.mp (hk.symm ▸ hb)
    exact by_contra fun bad => ok V hv ⟨(he _ _).mpr edge,not_or.mp bad⟩
  rintro ok B hb ⟨adj,bad⟩
  exact (not_or.mpr bad) (ok _ (hk ▸ reads_iff.mpr ⟨B,hb,rfl⟩) ((he _ _).mp adj))

theorem testable_iff (h : Context R cs xs s) (hk : reads n K = J)
    (Y : Cells) (Z : Piece n)
    (reach : ∀ X, X ∈ reads n Y ↔ (remaining (q.indexed T) (J.erase u₀)).Reachable Z X) :
    (!(sees K (misses (z₀,a) Y))) = true ↔ Residual.Testable R.graph (q.indexed T) J u₀ v₁ Z := by
  rw [all_pass]
  simp only [misses,Bool.and_eq_true,h.adjacent_iff,Bool.not_eq_true',← Bool.not_eq_true,
    equalCity_iff,listedIn_iff,← reads_iff,reach]
  constructor
  · intro ok B hb edge ne
    obtain ⟨V,hv,rfl⟩ := reads_iff.mp (hk.symm ▸ hb)
    exact by_contra fun bad => ok V hv ⟨edge,ne,bad⟩
  rintro ok B hb ⟨edge,ne,bad⟩
  exact bad (ok _ (hk ▸ reads_iff.mpr ⟨B,hb,rfl⟩) edge ne)

theorem admits_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hk : reads n K = J) (he : Ribbon.Presents n E (q.indexed T))
    (hj : J ∈ q.cyclic) (hu : u₀ ∈ J) (hv : v₁ ∈ J) (ho : u₀ ∈ q.ordinary)
    (pass : v₁ ∈ Residual.usable R.graph J u₀) {W : Cell} (hw : members n W ∈ J) :
    admits (z₀,a) W = true ↔ Interior R.graph (q.indexed T) J u₀ v₁ (members n W) ∧
      Residual.Testable R.graph (q.indexed T) J u₀ v₁ (members n W) := by
  have side := use_iff (a:=(a.1,W)) h hf hj hu hw ho
  by_cases hit : members n W ∈ Residual.usable R.graph J u₀
  · have wt : members n W ∈ reads n (avoids n a.1 K) := by
      rw [avoided,hk]
      exact mem_erase.mpr ⟨(mem_usable.mp hit).2.1.ne.symm,hw⟩
    let Y := Ribbon.access n E (avoids n a.1 K) W
    have reach (X) : X ∈ reads n Y ↔
        (remaining (q.indexed T) (J.erase u₀)).Reachable (members n W) X := by
      unfold Y
      rw [Ribbon.access_iff he wt,avoided,hk]
    have tested := testable_iff (F:=F) (L:=L) (E:=E) (a:=a) h hk Y _ reach
    unfold Y at tested reach
    simp only [admits,Bool.and_eq_true,side.mpr hit,true_and,
      limited_iff (cs:=cs) (xs:=xs) (s:=s) (F:=F) (L:=L) (a:=a) hk he W,
      tested]
    simp only [Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff,listedIn_iff,← reads_iff,reach]
    constructor
    · rintro ⟨ne,lim,sep,test⟩
      have cnt := ((ordinary_iff q (mem_filter.mp ho).1).mp ho).2
      obtain ⟨hb,bic⟩ := mem_filter.mp hj
      rw [neighborhood q (mem_filter.mp ho).1 hb bic hu] at cnt
      have both : {v₁,members n W} ⊆ Residual.usable R.graph J u₀ := by
        intro X hx
        rcases mem_insert.mp hx with rfl|hx
        · exact pass
        exact mem_singleton.mp hx ▸ hit
      have eq := eq_of_subset_of_card_le both (show _ ≤ ({v₁,members n W} : Finset _).card by
        rw [cnt,card_pair ne])
      exact ⟨⟨hu,eq.symm,ne,lim,fun r => sep r.symm⟩,test⟩
    rintro ⟨t,test⟩
    exact ⟨t.different,t.limited,fun r => t.separated r.symm,test⟩
  apply iff_of_false
  · intro good
    rw [admits,Bool.and_eq_true] at good
    exact hit (side.mp good.1)
  rintro ⟨t,_⟩
  apply hit
  rw [t.full]
  simp

theorem aim_iff (h : Context R cs xs s) (hf : reads n F = q.final) (hl : StepsFor q L)
    (hk : reads n K = J) (he : Ribbon.Presents n E (q.indexed T))
    (hj : J ∈ q.cyclic) (hu : u₀ ∈ J) (hv : v₁ ∈ J) :
    aim (z₀,a) = true ↔ v₁ ∈ q.options T J u₀ := by
  simp only [aim,Bool.and_eq_true,ordinary_test h hf hl,sees_iff]
  constructor
  · rintro ⟨ho,p,W,hw,hW⟩
    exact q.options_mem.mpr ⟨hv,ho,_,(admits_iff h hf hk he hj hu hv ho
      ((use_iff h hf hj hu hv ho).mp p) (hk ▸ reads_iff.mpr ⟨W,hw,rfl⟩)).mp hW⟩
  intro good
  obtain ⟨_,ho,w,t,test⟩ := q.options_mem.mp good
  have p := q.options_sub good
  have hw : w ∈ J := (mem_erase.mp t.right.1).2
  obtain ⟨W,hW,rfl⟩ := reads_iff.mp (hk.symm ▸ hw)
  exact ⟨ho,(use_iff h hf hj hu hv ho).mpr p,W,hW,(admits_iff h hf hk he hj hu hv ho p hw).mpr
    ⟨t,test⟩⟩

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.aim_iff
