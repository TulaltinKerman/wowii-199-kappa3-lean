import NarrowPath
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def UniformSingle (B : V → V → Bool) (a b d : V) :=
  ∀ p, Gate B a b d p → B p a = true ∧ B p b = false ∧ B p d = false

def ThreeSingle (B : V → V → Bool) (a b d : V) :=
  UniformSingle B a b d ∨ UniformSingle B b d a ∨ UniformSingle B d a b

theorem Docks.one [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (h : UniformSingle (adjBool G) a b d) : Traceable G := by
  apply Narrow.path (c := c) (a := a) (b := b) (d := d)
  refine ⟨m,?_⟩
  intro p e
  obtain ⟨pa,pb,pd⟩ := h p e
  obtain ⟨q,k⟩ := e
  exact ⟨pa,pb,m.g.oneAt m.f k pa pb pd,pd⟩

theorem single_sub (G : SimpleGraph V) {K : Set V} {i j k : K}
    (h : UniformSingle (adjBool G) i.val j.val k.val) :
    UniformSingle (adjBool (G.induce K)) i j k := by
  intro x e
  simp only [subedge]
  exact h _ (subgate G e)

theorem single_lift [Fintype V] [DecidableEq V] (g : Ground (adjBool G))
    (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : ThreeSingle (adjBool G) a b d) : Traceable G := by
  classical
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  apply traceable_of_retained G g reg K k.1
  rcases h with h|h|h
  · exact m.one (single_sub G h)
  · exact m.spin.one (single_sub G h)
  · exact m.spin.spin.one (single_sub G h)

theorem oneChoice
    (h : OneMask B a b d) (fail : ¬ ThreeSingle B a b d) :
    ∀ p, Gate B a b d p → rankTwo B a b d p = true := by
  intro p gp
  have eq (x) (gx : Gate B a b d x) : B x a = B p a ∧ B x b = B p b ∧ B x d = B p d := by
    obtain ⟨u,hx⟩ := gx
    obtain ⟨q,hp⟩ := gp
    have k := h _ _ _ _ hx hp
    exact ⟨k _ (by simp),k _ (by simp),k _ (by simp)⟩
  obtain ⟨q,_,near,_⟩ := gp
  have notA (pa : B p a = true) (pb : B p b = false) (pd : B p d = false) : False :=
    fail (.inl (fun x h => ⟨(eq _ h).1.trans pa,(eq _ h).2.1.trans pb,(eq _ h).2.2.trans pd⟩))
  have notB (pa : B p a = false) (pb : B p b = true) (pd : B p d = false) : False :=
    fail (.inr (.inl (fun x h => by
      have v := eq x (turnG (turnG h))
      exact ⟨v.2.1.trans pb,v.2.2.trans pd,v.1.trans pa⟩)))
  have notD (pa : B p a = false) (pb : B p b = false) (pd : B p d = true) : False :=
    fail (.inr (.inr (fun x h => by
      have v := eq x (turnG h)
      exact ⟨v.2.2.trans pd,v.1.trans pa,v.2.1.trans pb⟩)))
  unfold rankTwo
  cases pa : B p a <;> cases pb : B p b <;> cases pd : B p d <;>
    first | rfl | exact (notA pa pb pd).elim | exact (notB pa pb pd).elim |
      exact (notD pa pb pd).elim | simp [Hits,pa,pb,pd] at near

#print axioms single_lift
#print axioms oneChoice
end Wow199.Isle
