import CloudExteriorModes

/-! A fixed finite table determines the frame. Labels used on a frame
are subsequently chosen by rational minimization. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Panel RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 8200

abbrev Frame := Position × Position × Position × Position × Position
abbrev Pattern := Position → Bool

def Suitable (unit swap : Bool) (V : Pattern) (w : Frame) : Prop :=
  let p := w.1
  let q := w.2.1
  let u := w.2.2.1
  let v := w.2.2.2.1
  let r := w.2.2.2.2
  p ≠ q ∧ V p = true ∧ (unit = swap → V q = true) ∧ p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v ∧ u ≠ v ∧
    ∀ z, Exterior.support r z = true ↔ z = p ∨ z = q ∨ z = u ∨ z = v

def frame (unit swap : Bool) (V : Pattern) : Frame :=
  if h : ∃ w, Suitable unit swap V w then h.choose else (.a,.b,.c,.d,.e)

theorem frame_spec {N k : ℕ} {nine swap : Bool} {V : Pattern}
    (valid : permitted nine N k swap = true) (ok : Run.enough N (fun p => V p = true)) :
    Suitable (decide (k = 1)) swap V (frame (decide (k = 1)) swap V) := by
  have h : N ≤ 1 ∧ (decide (k = 1) = swap → N = 0) := by
    by_cases one : k = 1 <;> cases nine <;> cases swap <;>
      simp [permitted,one] at valid ⊢ <;> omega
  have two : ∃ p q, p ≠ q ∧ V p = true ∧ (decide (k = 1) = swap → V q = true) := by
    by_cases z : N = 0
    · obtain ⟨p,q,hpq,hp,hq⟩ := ok.1 z
      exact ⟨p,q,hpq,hp,fun _ => hq⟩
    obtain ⟨p,hp⟩ := ok.2 h.1
    have hex : ∃ q, p ≠ q := by cases p <;> first | exact ⟨.a,by decide⟩ | exact ⟨.b,by decide⟩
    obtain ⟨q,hpq⟩ := hex
    exact ⟨p,q,hpq,hp,fun hh => (z (h.2 hh)).elim⟩
  obtain ⟨p,q,hpq,hp,hq⟩ := two
  obtain ⟨r,u,v,hf⟩ := complete_frame hpq
  have hex : ∃ w, Suitable (decide (k = 1)) swap V w := ⟨(p,q,u,v,r),hpq,hp,hq,hf⟩
  rw [frame,dite_eq_left hex]
  exact hex.choose_spec

variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {P U : Shore n}
    {c x : Vec n} {s ρ : ℝ} {k : ℕ} {V : Position → Prop}

def Played (t : Panel G W P U c s ρ k) (x : Vec n) (V : Position → Prop)
    (z : ℝ) (new : Edges n) (a : Position → Play n) : Prop :=
  Traffic G P U (fun p => t.move (a p)) (fun p => (a p).fresh) ∧
  (∀ p, (t.move (a p)).hold → V p) ∧
  (∀ p, ∀ Q ⊆ P, (Q ⊆ U ∨ Disjoint Q U) → InducesTreeOn Q W →
    ∀ f ∈ (t.move (a p)).add, f ∉ internalEdges Q) ∧
  z ≤ ∑ p, (t.move (a p)).gain c x P U ∧ (∑ p, (a p).fresh) = new

theorem Played.mono {t : Panel G W P U c s ρ k} {z y : ℝ} {new : Edges n}
    {a : Position → Play n} (h : Played t x V z new a) (le : y ≤ z) : Played t x V y new a :=
  ⟨h.1,h.2.1,h.2.2.1,le.trans h.2.2.2.1,h.2.2.2.2⟩

variable (t : Panel G W P U c s ρ k)
theorem point_play {e : Label n} (he : e ∈ t.L) (hu : t.L.card = 1)
    {p : Position} (hp : V p) :
    Played t x V ((t.move (.hold e)).gain c x P U) 0 (fun z => if z = p then .hold e else .idle) := by
  let a : Position → Play n := fun z => if z = p then .hold e else .idle
  have hg (z) : Play.Good t.L P U (a z) := by
    unfold a; split <;> simp [Play.Good,he]
  have hs : Shape t.A a :=
    .inr ⟨(t.unit hu).1,p,by intro z; by_cases h : z = p <;> simp [h,a,Play.active]⟩
  have hn : Unique a := by
    intro z w f hz
    unfold a at hz; split at hz <;> contradiction
  change Played t x V _ _ a
  refine ⟨t.traffic hg hs hn,?_,
    fun z _ hq hside ht => t.protected_move (hg z) hq hside ht,?_,?_⟩
  · intro z hz
    by_cases h : z = p
    · rwa [h]
    · simp [a,h,move] at hz
  · rw [sum_eq_single p]
    · simp [a]
    · intro z _ hz; simp [a,hz,move,Move.gain,Move.held,cost]
    · simp
  · exact sum_eq_zero fun z _ => by unfold a; split <;> rfl

theorem four_play {e f : Label n} (he : e ∈ t.L) (hf : f ∈ t.L)
    {p q : Position} (hpq : p ≠ q) (hp : V p)
    (b d : Play n) (gb : Play.Good t.L P U b) (gd : Play.Good t.L P U d)
    (ab : b.active = true) (ad : d.active = true)
    (nb : ∀ g, b ≠ .keep g) (nd : d ≠ .keep f)
    (hb : (t.move b).hold → V q) (hd : (t.move d).hold = false)
    {r u v : Position} (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v)
    (hr : ∀ z, Exterior.support r z = true ↔ z = p ∨ z = q ∨ z = u ∨ z = v) :
    Played t x V
      ((t.move (.hold e)).gain c x P U + (t.move b).gain c x P U +
        (t.move (.keep f)).gain c x P U + (t.move d).gain c x P U)
      (b.fresh + d.fresh) (fun z =>
        if z = p then .hold e else if z = q then b else if z = u then .keep f else
          if z = v then d else .idle) := by
  let a : Position → Play n := fun z =>
    if z = p then .hold e else if z = q then b else if z = u then .keep f else
      if z = v then d else .idle
  have ap : a p = .hold e := by simp [a]
  have aq : a q = b := by simp [a,hpq.symm]
  have au : a u = .keep f := by simp [a,hpu.symm,hqu.symm]
  have av : a v = d := by simp [a,hpv.symm,hqv.symm,huv.symm]
  have off (z) (hz : z ∉ ({p,q,u,v} : Finset Position)) : a z = .idle := by
    simp only [mem_insert,mem_singleton,not_or] at hz
    simp [a,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  have good (z) : Play.Good t.L P U (a z) := by
    unfold a
    split_ifs <;> first | exact gb | exact gd | exact he | exact hf | trivial
  have hs : Shape t.A a := by
    refine .inl ⟨r,fun z => Bool.eq_iff_iff.mpr ?_⟩
    rw [hr]
    by_cases hz : z ∈ ({p,q,u,v} : Finset Position)
    · simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> simp [ap,aq,au,av,ab,ad] <;> rfl
    · rw [off z hz]; simpa [Play.active] using hz
  have hu : Unique a := by
    have loc (z : Position) (g : Label n) (hz : a z = .keep g) :
        z = u ∧ f = g ∨ z = v ∧ f ≠ g := by
      by_cases hx : z ∈ ({p,q,u,v} : Finset Position)
      · simp only [mem_insert,mem_singleton] at hx
        rcases hx with h|h|h|h <;> subst z
        · rw [ap] at hz; contradiction
        · rw [aq] at hz; exact (nb g hz).elim
        · rw [au] at hz; exact .inl ⟨rfl,Play.keep.inj hz⟩
        · rw [av] at hz; exact .inr ⟨rfl,fun h => nd (h.symm ▸ hz)⟩
      · rw [off z hx] at hz; contradiction
    intro z w g hz hw
    rcases loc z g hz with ⟨hz,h1⟩|⟨hz,h1⟩ <;>
      rcases loc w g hw with ⟨hw,h2⟩|⟨hw,h2⟩ <;>
        first | exact hz.trans hw.symm | contradiction
  have four {M : Type} [AddCommMonoid M] (F : Play n → M) (h : F .idle = 0) :
      ∑ z, F (a z) = F (.hold e) + F b + F (.keep f) + F d := by
    rw [← sum_subset (subset_univ ({p,q,u,v} : Finset Position))
      (fun z _ hz => by rw [off z hz,h])]
    rw [sum_insert (by simp [hpq,hpu,hpv]),sum_insert (by simp [hqu,hqv]),
      sum_pair huv,ap,aq,au,av]
    simp only [add_assoc]
  change Played t x V _ _ a
  refine ⟨t.traffic good hs hu,?_,
    fun z _ hq hside ht => t.protected_move (good z) hq hside ht,?_,?_⟩
  · intro z hz
    by_cases hx : z ∈ ({p,q,u,v} : Finset Position)
    · simp only [mem_insert,mem_singleton] at hx
      rcases hx with h|h|h|h <;> subst z
      · exact hp
      · apply hb; simpa only [aq] using hz
      · simp [au,move] at hz
      · simp [av,hd] at hz
    · simp [off z hx,move] at hz
  · exact (four (fun a => (t.move a).gain c x P U)
      (by simp [move,Move.gain,Move.held,cost])).symm.le
  · simpa only [show Play.fresh (Play.hold e) = 0 from rfl,
      show Play.fresh (Play.keep f) = 0 from rfl,zero_add,add_zero] using
      four Play.fresh rfl

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.four_play
#print axioms Reservations.Exterior.Code.frame_spec
