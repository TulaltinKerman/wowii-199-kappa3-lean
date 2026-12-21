import NarrowDocks
import DarkPath
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000

namespace Narrow
variable (m : Narrow B c a b d)
include m

theorem bothLeaf (e : Resting B c a b d x) (xc : B x c = false) :
    B x b = true ∧ B x d = true := by
  obtain ⟨p,⟨q,k⟩,px⟩ := e.1.2.2
  have g := m.g
  have f := m.f
  obtain ⟨_,pb,pc,pd⟩ := m.mask p ⟨q,k⟩
  have run {i j} (ci : B c i = true) (cj : B c j = true)
      (ij : B i j = false) (iq : B i q = false) (jq : B j q = false)
      (pi : B p i = false) (pj : B p j = false) (xi : B x i = true) : B x j = true := by
    cases xj : B x j
    · exact False.elim (Wow199.Five.twigs g.sym g.loop g.free (g.flip cj) (g.flip pj)
        (g.flip ij) jq (g.flip xj) (g.flip pc) ci (g.silent f k.1) (g.flip xc) pi
        k.2.2 px iq (g.flip xi) (g.flip (g.external k.1 e.1)))
    · rfl
  rcases m.domin e with eq|eq|xb|xd
  · exact False.elim (Bool.eq_false_iff.mp xc (eq.symm ▸ g.flip f.cb))
  · exact False.elim (Bool.eq_false_iff.mp xc (eq.symm ▸ g.flip f.cd))
  · exact ⟨xb,run f.cb f.cd f.bd.2 k.1.2.1.2 k.1.2.2.2 pb pd xb⟩
  · exact ⟨run f.cd f.cb (g.flip f.bd.2) k.1.2.2.2 k.1.2.1.2 pd pb xd,xd⟩

theorem softPair (e : Resting B c a b d x) (h : Resting B c a b d y)
    (xy : Apart B x y) (xc : B x c = false) : B y c = true := by
  cases yc : B y c
  case true => rfl
  obtain ⟨p,q,k⟩ := m.hasGate
  have g := m.g
  have f := m.f
  have hp : Gate B a b d p := ⟨q,k⟩
  obtain ⟨_,pb,pc,_⟩ := m.mask p hp
  exact False.elim (Wow199.Multi.broom g.sym g.loop g.free xy.1 (g.flip f.cb) (g.flip pb)
    k.1.2.1.2 (g.flip (m.bothLeaf e xc).1) (g.flip (m.bothLeaf h yc).1)
    (g.flip pc) (g.silent f k.1) (g.flip xc) (g.flip yc) k.2.2
    (m.missed e.1 hp) (m.missed h.1 hp) (g.flip (g.external k.1 e.1))
    (g.flip (g.external k.1 h.1)) xy.2)

theorem hardThree (e : Resting B c a b d x) (h : Resting B c a b d y) (k : Resting B c a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (xc : B x c = true) (yc : B y c = true) (zc : B z c = true) : False := by
  obtain ⟨p,hp⟩ := m.hasGate
  have away {v} (u : Resting B c a b d v) : Apart B p v :=
    ⟨fun r => u.1.2.1 (r ▸ hp),m.missed u.1 hp⟩
  have g := m.g
  exact g.noStar ⟨away e,away h,away k,xy,xz,yz⟩
    (g.flip (m.mask p hp).2.2.1) (g.flip xc) (g.flip yc) (g.flip zc)

theorem width (e : Resting B c a b d x) (h : Resting B c a b d y)
    (k : Resting B c a b d z) (l : Resting B c a b d w) (u : Four B x y z w) : False := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := u
  cases xa : B x c
  · exact m.hardThree h k l yz yw zw (m.softPair e h xy xa)
      (m.softPair e k xz xa) (m.softPair e l xw xa)
  cases ya : B y c
  · exact m.hardThree e k l xz xw zw xa (m.softPair h k yz ya) (m.softPair h l yw ya)
  cases za : B z c
  · exact m.hardThree e h l xy xw yw xa ya (m.softPair k l zw za)
  · exact m.hardThree e h k xy xz yz xa ya za


theorem apartPocket (e : Pocket B c a b d x) (h : Resting B c a b d y)
    (xy : B x y = true) : False := by
  obtain ⟨p,q,k⟩ := m.hasGate
  have g := m.g
  have f := m.f
  have hp : Gate B a b d p := ⟨q,k⟩
  obtain ⟨pa,pb,pc,pd⟩ := m.mask p hp
  have px := m.missed e.1 hp
  have py := m.missed h.1 hp
  have xa := m.bladeHit e
  have xq := g.external k.1 e.1
  have yq := g.external k.1 h.1
  have nb : b ≠ x := fun i => m.leafB.2 (i.symm ▸ e)
  have nd : d ≠ x := fun i => m.leafD.2 (i.symm ▸ e)
  have meet {i} (ai : B a i = false) (iq : B i q = false) (pi : B p i = false)
      (xi : B x i = false) (yi : B y i = true) : B y a = true := by
    cases ya : B y a
    · exact False.elim (Wow199.Claw.chordless g.sym g.loop g.free (g.flip k.2.2)
        (g.flip k.1.1.2) (g.flip xq) (g.flip yq) (g.flip iq) pa px py pi (g.flip xa)
        (g.flip ya) ai xy xi yi)
    · rfl
  have ya : B y a = true := by
    rcases m.domin h with s|s|v|v
    · exact (Bool.eq_false_iff.mp e.2.2.1 (s ▸ xy)).elim
    · exact (Bool.eq_false_iff.mp e.2.2.2 (s ▸ xy)).elim
    · exact meet f.ab.2 k.1.2.1.2 pb e.2.2.1 v
    · exact meet f.ad.2 k.1.2.2.2 pd e.2.2.2 v
  have yc : B y c = true := by
    cases yc : B y c
    · obtain ⟨yb,yd⟩ := m.bothLeaf h yc
      exact False.elim (Wow199.Multi.broom g.sym g.loop g.free f.bd.1 ya (g.flip py)
        yq yb yd (g.flip pa) k.1.1.2 f.ab.2 f.ad.2 k.2.2 pb pd
        (g.flip k.1.2.1.2) (g.flip k.1.2.2.2) f.bd.2)
    · rfl
  have all {i} (ci : B c i = true) (iq : B i q = false) (pi : B p i = false)
      (xi : B x i = false) : B y i = true := by
    cases yi : B y i
    · exact False.elim (Wow199.Five.twigs g.sym g.loop g.free (g.flip ci) (g.flip pi)
        (g.flip yi) iq (g.flip xi) (g.flip pc) (g.flip yc) (g.silent f k.1) (g.flip e.2.1)
        py k.2.2 px yq (g.flip xy) (g.flip xq))
    · rfl
  have yb := all f.cb k.1.2.1.2 pb e.2.2.1
  have yd := all f.cd k.1.2.2.2 pd e.2.2.2
  exact Wow199.Multi.broom g.sym g.loop g.free f.bd.1 ya (g.flip py)
    yq yb yd (g.flip pa) k.1.1.2 f.ab.2 f.ad.2 k.2.2 pb pd
    (g.flip k.1.2.1.2) (g.flip k.1.2.2.2) f.bd.2

theorem near (e : Pocket B c a b d x) (h : ¬ Pocket B c a b d y)
    (xy : B x y = true) : Full B a b d y := by
  have u : ¬ Quiet B a b d y := fun z => Bool.eq_false_iff.mp (m.g.external z e.1) xy
  have o : ¬ Gate B a b d y := fun k => Bool.eq_false_iff.mp (m.missed e.1 k) (m.g.flip xy)
  refine ⟨u,o,?_⟩
  intro p pg
  cases py : B p y
  · exact (m.apartPocket e ⟨⟨u,o,p,pg,py⟩,h⟩ xy).elim
  · rfl

end Narrow

theorem Narrow.path [Fintype V] [DecidableEq V] (m : Narrow (adjBool G) c a b d) : Traceable G :=
  m.crowned (fun e k n => m.cross e k n) (fun i j k => m.small i j k)
    (D := Pocket (adjBool G) c a b d) (fun _ h => h.1) (fun _ _ => m.pocketClique)
    (fun _ _ => m.near) m.anchor (fun _ h => m.g.flip (m.bladeHit h))
    (R := Resting (adjBool G) c a b d) (fun _ => Iff.rfl)
    (fun _ _ _ _ => m.width) m.leafB m.leafD (fun _ => m.domin)

#print axioms Narrow.path
end Wow199.Isle
