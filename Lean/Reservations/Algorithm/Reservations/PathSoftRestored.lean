import Reservations.PathSoftExchanges

/-! # Hard-independent restoration for ordinary and edited blocks -/
noncomputable section
namespace Reservations.Bands.Residual.Soft
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph
set_option maxHeartbeats 3700000
variable {V Y : Type*} [DecidableEq V] {G H : SimpleGraph V}
    {B J W F : Finset V} {u v w p q s t o : V} {f : V → Y}
    {M : V → V → Prop} {P Q : V → V}


def Kept (H : SimpleGraph V) (F W : Finset V) (Q : V → V) (f : V → Y) :=
  ∀ i ∈ F, ∀ j ∈ F, H.Adj i j → (i ∈ W → Q i ≠ j) → (j ∈ W → Q j ≠ i) → f i = f j

def Hits (G : SimpleGraph V) (F W : Finset V) (P : V → V) (M : V → V → Prop) (f : V → Y) :=
  ∀ w ∈ W, ∃ t ∈ F, G.Adj w t ∧ t ≠ P w ∧ M w t ∧ f w = f t

theorem solve (c : Candidates G H J W P Q) (hc : connectedOn H J)
    (sub : F ⊆ J) (kept : Kept H F W Q f) (hits : Hits G F W P M f) :
    Resolves G H J W F M f := by
  have step (x y : V) (hne : f x ≠ f y) (hx : x ∈ W) (eq : Q x = y) :
      ∃ p t, Move G H J W M f x p y t := by
    subst y
    obtain ⟨t,ht,he,hp,hm,hf⟩ := hits _ hx
    exact ⟨_,_,(c.interior _ hx).resolve (c.direction _ hx) hx hne
      (sub ht) he hp hf,(c.interior _ hx).matched hc,hm⟩
  intro i hi j hj he hn
  by_cases left : i ∈ W → Q i ≠ j
  · exact .inr (by_contra fun h => hn (kept i hi j hj he left
      (fun hw eq => h (step j i hn.symm hw eq))))
  push Not at left
  exact .inl (step i j hn left.1 left.2)

theorem connected (h : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J)
    (c : Candidates G H J W P Q) (sp : Sparse H W) (safe : Aligned H W M)
    (kept : Kept H J W Q f) (hits : Hits G J W P M f) :
    ∀ x ∈ J, ∀ y ∈ J, f x = f y := by
  have res := solve c hc Subset.rfl kept hits
  have repair (u p q v) (e : Move G H J W M f u p q v) : False := by
    have hq := mem_erase.mpr ⟨e.1.succ_adj.ne.symm,(mem_usable.mp e.1.succ_mem).1⟩
    have hv := mem_erase.mpr ⟨e.1.contact.ne.symm,e.1.destination⟩
    obtain ⟨B,hb,sg⟩ := segment_of_reachable hq hv e.1.reach
    exact success h le sp safe res ⟨u,p,q,v,e,hb,sg⟩ (hb.trans (erase_subset _ _))
  intro i hi j hj
  refine propagate_reachable (hc i hi j hj) (fun v => f i = f v) rfl ?_
  intro u v ih he
  apply ih.trans
  by_contra hn
  rcases res _ he.2.1 _ he.2.2 he.1 hn with ⟨p,v,e⟩|⟨p,v,e⟩ <;> exact repair _ _ _ _ e

theorem same_side (a : Move G H J W M f w p q t) (h : Biconnected G J)
    (le : H ≤ G) (sp : Sparse H W) (safe : Aligned H W M)
    (res : Resolves G H J W (J.erase o) M f)
    (hq : q ∈ J.erase o) (ht : t ∈ J.erase o)
    (reach : (remaining H (J.erase o)).Reachable w t) : False := by
  have ht' := mem_erase.mpr ⟨a.1.contact.ne.symm,ht⟩
  have hq' := mem_erase.mpr ⟨a.1.succ_adj.ne.symm,hq⟩
  obtain ⟨X,hx,he,hr⟩ := neighbor_of_reachable H (J.erase o) ht' reach.symm
  have sub : (J.erase o).erase w ⊆ J.erase w := erase_subset_erase _ (erase_subset _ _)
  have eq := (a.1.limited X (mem_erase.mp (sub hx)).2 he).resolve_left (fun e =>
    a.1.separated ((e ▸ (hr.symm.mono (remaining_mono _ sub))).trans a.1.reach.symm))
  subst X
  obtain ⟨B,hb,sg⟩ := segment_of_reachable hq' ht' hr.symm
  exact success h le sp safe res ⟨w,p,q,t,a,hb.trans sub,sg⟩ (hb.trans (erase_subset _ _))

variable (s : Shortest G H J u)

theorem path_agree (h : Biconnected G J) (le : H ≤ G) (sp : Sparse H W)
    (safe : Aligned H W M) (omitU : ∀ w ∈ W, ∀ t, M w t → t ≠ u)
    (off : ∀ w ∈ W, w ≠ s.a ∧ w ≠ s.b) (res : Resolves G H J W (J.erase u) M f)
    {x y} (hx : x ∈ s.path.erase u) (hy : y ∈ s.path.erase u) (he : H.Adj x y) :
    f x = f y := by
  have sub := erase_subset_erase u s.sub
  have step (w z p t : V) (hw : w ∈ s.path.erase u) (hz : z ∈ s.path.erase u)
      (m : Move G H J W M f w p z t) : False := by
    have a := m.1
    have ht := omitU w a.center t m.2.2
    obtain ⟨h₁,h₂⟩ := off _ a.center
    have hv := s.confine h le (mem_erase.mp hw).2 h₁ h₂ a.full a.different a.limited
      a.destination a.contact
    exact same_side m h le sp safe res (sub hz) (mem_erase.mpr ⟨ht,a.destination⟩)
      (s.avoid_cross hw h₁ h₂ (mem_erase.mpr ⟨ht,hv⟩) a.contact)
  by_contra hn
  rcases res _ (sub hx) _ (sub hy) he hn with ⟨a,b,d⟩|⟨a,b,d⟩
  · exact step _ _ _ _ hx hy d
  exact step _ _ _ _ hy hx d

theorem restored (h : Biconnected G J) (le : H ≤ G) (hc : connectedOn H J)
    (a : Interior G H J u p q) (c : Candidates G H J W P Q) (sp : Sparse H W)
    (safe : Aligned H W M) (omitU : ∀ w ∈ W, ∀ t, M w t → t ≠ u)
    (off : ∀ w ∈ W, w ≠ u ∧ w ≠ s.a ∧ w ≠ s.b)
    (link : f s.a = f s.b) (kept : Kept H (J.erase u) W Q f)
    (hits : Hits G (J.erase u) W P M f) :
    ∀ x ∈ J.erase u, ∀ y ∈ J.erase u, f x = f y := by
  have res := solve c hc (erase_subset _ _) kept hits
  have bridge (v) (hv : v ∈ J) (he : H.Adj u v) : f v = f s.a := by
    have hs := s.seg.split_pair s.link.ne s.center (mem_erase.mp s.left).1
      (mem_erase.mp s.right).1 (fun x hx => a.limited x (s.sub hx))
    have hm : v ∈ s.path.erase u := mem_erase.mpr ⟨he.ne.symm,
      (a.limited _ hv he).elim (fun h => h.symm ▸ hs.1) (fun h => h.symm ▸ hs.2.1)⟩
    have go (w) (hr : (remaining H (s.path.erase u)).Reachable v w) : f v = f w :=
      propagate_reachable hr (fun y => f v = f y) rfl fun _ _ ih adj =>
        ih.trans (path_agree s h le sp safe omitU (fun _ hw => (off _ hw).2)
          res adj.2.1 adj.2.2 adj.1)
    exact (hs.2.2.1 v hm).elim (go _) (fun hr => (go _ hr).trans link.symm)
  let g := fun x => if x = u then f s.a else f x
  have k : Kept H J W Q g := by
    intro i hi j hj he keep₁ keep₂
    unfold g
    by_cases h₁ : i = u
    · subst i
      rw [ite_eq_left rfl,ite_eq_right he.ne.symm]
      exact (bridge _ hj he).symm
    by_cases h₂ : j = u
    · subst j
      rw [ite_eq_right he.ne,ite_eq_left rfl]
      exact bridge _ hi he.symm
    rw [ite_eq_right h₁,ite_eq_right h₂]
    exact kept i (mem_erase.mpr ⟨h₁,hi⟩) j (mem_erase.mpr ⟨h₂,hj⟩) he keep₁ keep₂
  have test : Hits G J W P M g := by
    intro w hw
    obtain ⟨t,ht,he,hp,hm,hf⟩ := hits _ hw
    refine ⟨_,(mem_erase.mp ht).2,he,hp,hm,?_⟩
    simp only [g,ite_eq_right (off _ hw).1,ite_eq_right (mem_erase.mp ht).1,hf]
  intro x hx y hy
  have he := connected h le hc c sp safe k test _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2
  simpa only [g,ite_eq_right (mem_erase.mp hx).1,ite_eq_right (mem_erase.mp hy).1] using he

end Reservations.Bands.Residual.Soft
#print axioms Reservations.Bands.Residual.Soft.connected
#print axioms Reservations.Bands.Residual.Soft.restored
