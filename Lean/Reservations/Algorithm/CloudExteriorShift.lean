import CloudExteriorReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Finite tables turn the seven explicit parity computations into a
pattern. The stock bounds the whole output of a step, independently
of any properties of the graph or lists supplied to the machine. -/
noncomputable section
namespace Reservations.Exterior.Code
open Exchange Turing Turing.MultiTapeTM ComputableInPolyTime Paper.Flex Paper.SmallCut
set_option maxHeartbeats 1600000
set_option maxRecDepth 9300

abbrev SevenBits := Bool × Bool × Bool × Bool × Bool × Bool × Bool
abbrev sevenEnc := encPair encBool (encPair encBool (encPair encBool (encPair encBool
  (encPair encBool (encPair encBool encBool)))))

def expand (w : SevenBits) : Pattern
  | .a => w.1
  | .b => w.2.1
  | .c => w.2.2.1
  | .d => w.2.2.2.1
  | .e => w.2.2.2.2.1
  | .f => w.2.2.2.2.2.1
  | .g => w.2.2.2.2.2.2

def allOrders (m : ℕ) (r : Line) :=
  skipEdit :: r.2.2.flatMap fun U => menu m r.2.1 U false ++ menu m r.2.1 U true

def stock (m : ℕ) (r : Line) : List Bundle :=
  (allOrders m r).flatMap fun a =>
    (Finset.univ : Finset Pattern).toList.map fun V => (r,a,V)

theorem stocked (counter : Counter) (nine : Bool) (g : Single) (s : List Bool)
    (F : List Pair) (R : List Line) (r : Line) (V : Pattern) :
    (r,preferred counter nine g s F R r,V) ∈ stock (g.1.1+1) r := by
  let active := (orders nine (g.1.1+1) (decode g.1.1 s) F r)
  have idle : skipEdit ∈ active := List.mem_cons_self ..
  have mem := (choose_spec (profit counter nine g s F R r) active skipEdit
    (List.ne_nil_of_mem idle)).1
  refine List.mem_flatMap.mpr ⟨_,?_,List.mem_map.mpr ⟨V,by simp,rfl⟩⟩
  rcases List.mem_cons.mp mem with stop|doEdit
  · exact List.mem_cons.mpr (.inl stop)
  obtain ⟨U,hU,ha⟩ := List.mem_flatMap.mp doEdit
  refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨U,hU,?_⟩))
  simp only [ordersFor] at ha
  split at ha
  · rcases List.mem_append.mp ha with h|h
    · exact List.mem_append.mpr (.inl (by split at h <;> first | exact h | contradiction))
    exact List.mem_append.mpr (.inr (by split at h <;> first | exact h | contradiction))
  contradiction

attribute [local irreducible] encRat encUnary encList encPair encBool encNat encBits
  inward entry slot repairs sideRepair choose emit script revised preferred menu
variable {α : Type} {src : α ↪ List Bool} {n : α → ℕ} {costs : α → List ℚ}
  {P U : α → Cell} {book : α → List Pair} {B : α → List Bundle} {r : α → Line}

theorem pattern_time {w : α → Pattern} (h : ∀ z, ComputableInPolyTime (fun p => w p z) src encBool) :
    ComputableInPolyTime w src patternEnc := by
  have he : ComputableInPolyTime expand sevenEnc patternEnc := finite_time _ (fun _ => false)
  have packed := (h .a).prod ((h .b).prod ((h .c).prod ((h .d).prod
    ((h .e).prod ((h .f).prod (h .g))))))
  refine (he.comp packed).of_enc_eq ?_
  intro p
  apply congrArg patternEnc
  funext z
  cases z <;> rfl

theorem replay_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime costs src (encList encRat)) (hl : ComputableInPolyTime book src bookEnc)
    (hb : ComputableInPolyTime B src (encList bundleEnc))
    (hp : ComputableInPolyTime P src nodeCode) (hu : ComputableInPolyTime U src nodeCode) :
    ComputableInPolyTime (fun w => replay (n w) (costs w) (book w) (B w) (P w) (U w))
      src patternEnc := by
  apply pattern_time
  intro z
  have H := revised_time hl (script_time hn hc hl (const z) hb)
  have L := (length_list pairEnc).comp (outer_time H hp hu)
  exact decide_eq' (unary_mod' L (const 2)) (const 1)

theorem freshList_time (hb : ComputableInPolyTime B src (encList bundleEnc)) :
    ComputableInPolyTime (fun w => freshList (B w)) src bookEnc :=
  (flatten pairEnc).comp ((ComputableInPolyTime.map (freshEdges_time
    (id' (encIn:=bundleEnc)).snd'.fst')).comp hb)

theorem allOrders_time (hn : ComputableInPolyTime n src encUnary)
    (hr : ComputableInPolyTime r src lineEnc) :
    ComputableInPolyTime (fun w => allOrders (n w) (r w)) src (encList editEnc) := by
  have j := fst src nodeCode
  have d := fun b => menu_time b (hn.comp j) (hr.snd'.fst'.comp j) (snd src nodeCode)
  have stack := flatMapWith ((listAppend editEnc).comp ((d false).prod (d true))) id' hr.snd'.snd'
  exact (cons editEnc).comp ((const skipEdit).prod stack)

attribute [local irreducible] allOrders
theorem stock_time (hn : ComputableInPolyTime n src encUnary)
    (hr : ComputableInPolyTime r src lineEnc) :
    ComputableInPolyTime (fun w => stock (n w) (r w)) src (encList bundleEnc) := by
  let tag := encPair lineEnc editEnc
  have p := fst tag patternEnc
  have h := p.fst'.prod (p.snd'.prod (snd tag patternEnc))
  have V : ComputableInPolyTime (fun _ : Line × Edit => (Finset.univ : Finset Pattern).toList)
    tag (encList patternEnc) := const _
  exact flatMapWith (mapWith h id' V) hr (allOrders_time hn hr)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.stocked
#print axioms Reservations.Exterior.Code.replay_time
#print axioms Reservations.Exterior.Code.stock_time
