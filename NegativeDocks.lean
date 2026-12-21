import WowIsles
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000

def Gate (B : V → V → Bool) (a b d x : V) := ∃ q, Entry B a b d x q

def Full (B : V → V → Bool) (a b d x : V) :=
  ¬ Quiet B a b d x ∧ ¬ Gate B a b d x ∧ ∀ p, Gate B a b d p → B p x = true

def Rest (B : V → V → Bool) (a b d x : V) :=
  ¬ Quiet B a b d x ∧ ¬ Gate B a b d x ∧ ∃ p, Gate B a b d p ∧ B p x = false

structure Docks (B : V → V → Bool) (c a b d : V) : Prop where
  g : Ground B
  f : Fork B c a b d
  two : ∃ r s, Quiet B a b d r ∧ Quiet B a b d s ∧ r ≠ s
  isolated : ∀ r s, Quiet B a b d r → Quiet B a b d s → B r s = false

structure Negative (B : V → V → Bool) (c a b d : V) : Prop extends Docks B c a b d where
  mask : ∀ p, Gate B a b d p → B p a = true ∧ B p b = true ∧ B p c = false ∧ B p d = false

namespace Ground
variable (g : Ground B)
include g

theorem noStar (w : Four B i j k t)
    (xi : B x i = true) (xj : B x j = true) (xk : B x k = true) (xt : B x t = true) : False := by
  obtain ⟨ij,ik,it,jk,jt,kt⟩ := w
  apply g.no x [i,j,k,t]
  refine ⟨rfl,by simp [ij.1,ik.1,it.1,jk.1,jt.1,kt.1],?_,?_⟩
  · apply independent_of_pairwise g.sym g.loop
    simp [List.pairwise_cons,Bedge,ij.2,ik.2,it.2,jk.2,jt.2,kt.2]
  · intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> assumption

theorem getHit (n : ¬ Quiet B a b d x) (i : a ≠ x) (j : b ≠ x) (k : d ≠ x) :
    Hits B a b d x := by
  apply Classical.byContradiction
  intro h
  simp only [Hits,not_or] at h
  exact n ⟨⟨i,g.flip (Bool.eq_false_iff.mpr h.1)⟩,⟨j,g.flip (Bool.eq_false_iff.mpr h.2.1)⟩,
    ⟨k,g.flip (Bool.eq_false_iff.mpr h.2.2)⟩⟩

theorem offGate (u : Quiet B a b d q) (n : ¬ Quiet B a b d x)
    (e : B x q = true) : Entry B a b d x q := by
  have k {w} (z : Apart B w q) : w ≠ x := fun h => Bool.eq_false_iff.mp z.2 (h.symm ▸ e)
  exact ⟨u,g.getHit n (k u.1) (k u.2.1) (k u.2.2),e⟩

theorem external (u : Quiet B a b d q) (e : Rest B a b d x) : B x q = false :=
  Bool.eq_false_iff.mpr (fun h => e.2.1 ⟨q,g.offGate u e.1 h⟩)

theorem bright (e : Entry B a b d p q) : ¬ Quiet B a b d p := by
  intro h
  rcases e.2.1 with k|k|k
  · exact Bool.eq_false_iff.mp h.1.2 (g.flip k)
  · exact Bool.eq_false_iff.mp h.2.1.2 (g.flip k)
  · exact Bool.eq_false_iff.mp h.2.2.2 (g.flip k)

end Ground
namespace Docks
variable (m : Docks B c a b d)
include m
theorem same (h : Section B a b d q t) : q = t := by
  cases h with
  | refl => rfl
  | step w u e => exact False.elim (Bool.eq_false_iff.mp (m.isolated _ _ w.right_mem u) e)

theorem other (u : Quiet B a b d q) : ∃ t, Quiet B a b d t ∧ q ≠ t := by
  obtain ⟨i,j,h,k,n⟩ := m.two
  by_cases e : q = i
  · exact ⟨j,k,e ▸ n⟩
  · exact ⟨i,h,e⟩

theorem distinct (h : Entry B a b d p q) (k : Entry B a b d p t) : q = t := by
  apply Classical.byContradiction
  intro n
  exact Bool.eq_false_iff.mp (m.isolated _ _ h.1 k.1) (m.g.neighbors m.f h k.1 k.2.2 n)

theorem outgoing (u : Quiet B a b d q) : ∃ p, Entry B a b d p q := by
  obtain ⟨p,x,w,h,k⟩ := m.g.port m.f u
  obtain rfl := m.same w
  exact ⟨p,u,h,k⟩

theorem hasGate : ∃ p, Gate B a b d p := by
  obtain ⟨q,_,u,_⟩ := m.two
  obtain ⟨p,e⟩ := m.outgoing u
  exact ⟨p,q,e⟩

theorem pair (e : Entry B a b d p q) (k : Entry B a b d w t) (n : q ≠ t) :
    Duo B c a b d p q w t := ⟨m.g,m.f,e,k,fun h => n (m.same h)⟩

theorem fullBound (h : Full B a b d x) (k : Full B a b d y) (j : Full B a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  obtain ⟨p,q,e⟩ := m.hasGate
  have off {v} (u : Full B a b d v) : Apart B v q :=
    ⟨fun s => u.1 (s.symm ▸ e.1),Bool.eq_false_iff.mpr (fun r => u.2.1 ⟨q,m.g.offGate e.1 u.1 r⟩)⟩
  have g : Gate B a b d p := ⟨q,e⟩
  exact m.g.noStar ⟨xy,xz,off h,yz,off k,off j⟩ (h.2.2 p g) (k.2.2 p g) (j.2.2 p g) e.2.2

end Docks
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000

namespace Negative
variable (m : Negative B c a b d)
include m

theorem swap : Negative B c b a d := by
  have f := m.f
  refine ⟨⟨m.g,⟨f.cb,f.ca,f.cd,m.g.rev f.ab,f.bd,f.ad⟩,?_,?_⟩,?_⟩
  · obtain ⟨i,j,u,v,n⟩ := m.two
    exact ⟨i,j,⟨u.2.1,u.1,u.2.2⟩,⟨v.2.1,v.1,v.2.2⟩,n⟩
  · intro i j u v
    exact m.isolated _ _ ⟨u.2.1,u.1,u.2.2⟩ ⟨v.2.1,v.1,v.2.2⟩
  · rintro x ⟨q,u,h,e⟩
    have w : Hits B a b d x := by
      rcases h with y|y|y
      · exact .inr (.inl y)
      · exact .inl y
      · exact .inr (.inr y)
    obtain ⟨xa,xb,k⟩ := m.mask x ⟨q,⟨u.2.1,u.1,u.2.2⟩,w,e⟩
    exact ⟨xb,xa,k⟩

theorem cross (e : Entry B a b d p q) (k : Entry B a b d w t) (n : q ≠ t) :
    B p w = true := by
  obtain ⟨_,_,pc,_⟩ := m.mask p ⟨q,e⟩
  obtain ⟨_,_,wc,_⟩ := m.mask w ⟨t,k⟩
  rcases (m.pair e k n).law with h|⟨_,h|h⟩
  · exact h.1
  · exact (h.1 (pc.trans wc.symm)).elim
  · exact (Bool.eq_false_iff.mp pc h.1).elim

theorem small (h : Entry B a b d x q) (k : Entry B a b d y q) (j : Entry B a b d z q)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z) : False := by
  have off {v} (g : Entry B a b d v q) : Apart B v c :=
    ⟨fun s => by have e := g.2.2; rw [s,m.g.silent m.f g.1] at e; contradiction,
     (m.mask v ⟨q,g⟩).2.2.1⟩
  have hit {v} (g : Entry B a b d v q) := m.g.flip (m.mask v ⟨q,g⟩).1
  exact m.g.noStar ⟨xy,xz,off h,yz,off k,off j⟩ (hit h) (hit k) (hit j) (m.g.flip m.f.ca)

theorem seen (e : Rest B a b d v) (k : Entry B a b d p q) (pv : B p v = false)
    (va : B v a = true) : B v c = true ∨ B v d = true := by
  obtain ⟨pa,_,pc,pd⟩ := m.mask p ⟨q,k⟩
  have f := m.f
  cases vc : B v c
  case true => exact .inl rfl
  cases vd : B v d
  case true => exact .inr rfl
  exact False.elim (Wow199.Five.twigs m.g.sym m.g.loop m.g.free va (m.g.flip pv) vc
    (m.g.external k.1 e) vd (m.g.flip pa) (m.g.flip f.ca) k.1.1.2 f.ad.2 pc k.2.2 pd
    (m.g.silent f k.1) f.cd (m.g.flip k.1.2.2.2))

theorem second (e : Rest B a b d v) (k : Entry B a b d p q) (pv : B p v = false)
    (va : B v a = true) : B v b = true := by
  obtain ⟨pa,pb,pc,pd⟩ := m.mask p ⟨q,k⟩
  have f := m.f
  cases vb : B v b
  case true => rfl
  cases vd : B v d
  case true =>
    exact False.elim (Wow199.Multi.broom m.g.sym m.g.loop m.g.free k.1.2.1.1.symm
      pa pv pd k.2.2 pb (m.g.flip va) f.ad.2 k.1.1.2 f.ab.2 vd (m.g.external k.1 e) vb
      k.1.2.2.2 (m.g.flip f.bd.2) (m.g.flip k.1.2.1.2))
  have vc := (m.seen e k pv va).resolve_right (Bool.eq_false_iff.mp vd)
  have ne : v ≠ d := fun g => by rw [g,m.g.flip f.ad.2] at va; contradiction
  exact False.elim (Wow199.Multi.broom m.g.sym m.g.loop m.g.free ne f.cb (m.g.flip pc)
    (m.g.silent f k.1) (m.g.flip vc) f.cd (m.g.flip pb) k.1.2.1.2 (m.g.flip vb) f.bd.2
    k.2.2 pv pd (m.g.flip (m.g.external k.1 e)) (m.g.flip k.1.2.2.2) vd)

theorem part (e : Rest B a b d v) :
    (B v a = true ∧ B v b = true ∧ (B v c = true ∨ B v d = true)) ∨
    (B v a = false ∧ B v b = false ∧ B v c = true) := by
  obtain ⟨p,⟨q,k⟩,pv⟩ := (show ∃ p, Gate B a b d p ∧ B p v = false from e.2.2)
  obtain ⟨pa,pb,pc,pd⟩ := m.mask p ⟨q,k⟩
  cases va : B v a
  case true => exact .inl ⟨rfl,m.second e k pv va,m.seen e k pv va⟩
  have vb : B v b = false := by
    have e' : Rest B b a d v := by
      simpa only [Rest,Gate,Entry,Quiet,Hits,and_left_comm,or_left_comm] using e
    have k' : Entry B b a d p q := ⟨⟨k.1.2.1,k.1.1,k.1.2.2⟩,.inl pb,k.2.2⟩
    exact Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp va (m.swap.second e' k' pv h))
  refine .inr ⟨rfl,vb,?_⟩
  by_cases hv : d = v
  · exact hv ▸ m.g.flip m.f.cd
  have av : a ≠ v := fun h => Bool.eq_false_iff.mp pv (h ▸ pa)
  have bv : b ≠ v := fun h => Bool.eq_false_iff.mp pv (h ▸ pb)
  have vd := (m.g.getHit e.1 av bv hv).resolve_left (Bool.eq_false_iff.mp va)
    |>.resolve_left (Bool.eq_false_iff.mp vb)
  cases vc : B v c
  case true => rfl
  exact False.elim (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free
    (m.g.flip k.2.2) (m.g.flip k.1.1.2) (m.g.flip (m.g.silent m.f k.1))
    (m.g.flip k.1.2.2.2) (m.g.flip (m.g.external k.1 e))
    pa pc pd pv (m.g.flip m.f.ca) m.f.ad.2 (m.g.flip va) m.f.cd (m.g.flip vc) (m.g.flip vd))

#print axioms part
end Negative
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b c d i j k p q r s t u v w x y z : V}
set_option maxHeartbeats 1800000

namespace Negative
variable (m : Negative B c a b d)
include m

theorem joinedStar (e : Rest B a b d v) : B v c = true ∨ B v d = true := by
  rcases m.part e with h|h
  · exact h.2.2
  · exact .inl h.2.2

theorem compare (e : Rest B a b d v) (h : Entry B a b d p q) (k : Entry B a b d w t)
    (n : q ≠ t) (pv : B p v = false) : B w v = false := by
  have Z := m.pair h k n
  have g := m.g
  obtain ⟨_,_,pc,pd⟩ := m.mask p ⟨q,h⟩
  obtain ⟨_,_,wc,wd⟩ := m.mask w ⟨t,k⟩
  have bad (wv : B w v = true) (i) (vi : B v i = true) (pi : B p i = false)
      (wi : B w i = false) (iq : B i q = false) (it : B i t = false) : False :=
    Wow199.Five.twigs g.sym g.loop g.free (g.flip k.2.2) (g.flip Z.ft)
      (g.flip (g.external k.1 e)) (g.flip Z.far) (g.flip it) (g.flip (m.cross h k n))
      wv Z.swap.ft wi pv h.2.2 pi (g.external h.1 e) vi (g.flip iq)
  apply Bool.eq_false_iff.mpr
  intro wv
  rcases m.joinedStar e with vc|vd
  · exact bad wv c vc pc wc (g.silent m.f h.1) (g.silent m.f k.1)
  · exact bad wv d vd pd wd h.1.2.2.2 k.1.2.2.2

theorem missed (e : Rest B a b d v) (wG : Gate B a b d w) : B w v = false := by
  obtain ⟨p,⟨q,h⟩,pv⟩ := (show ∃ p, Gate B a b d p ∧ B p v = false from e.2.2)
  obtain ⟨t,k⟩ := wG
  by_cases n : q = t
  · subst t
    obtain ⟨i,u,ni⟩ := m.other h.1
    obtain ⟨j,g⟩ := m.outgoing u
    exact m.compare e g k ni.symm (m.compare e h g ni pv)
  · exact m.compare e h k n pv

theorem hardThree (e : Rest B a b d x) (h : Rest B a b d y) (k : Rest B a b d z)
    (xy : Apart B x y) (xz : Apart B x z) (yz : Apart B y z)
    (xa : B x a = true) (ya : B y a = true) (za : B z a = true) : False := by
  obtain ⟨p,hp⟩ := m.hasGate
  have away {v} (u : Rest B a b d v) : Apart B p v :=
    ⟨fun r => u.2.1 (r ▸ hp),m.missed u hp⟩
  have g := m.g
  exact g.noStar ⟨away e,away h,away k,xy,xz,yz⟩
    (g.flip (m.mask p hp).1) (g.flip xa) (g.flip ya) (g.flip za)

theorem softPair (e : Rest B a b d x) (h : Rest B a b d y)
    (xy : Apart B x y) (xa : B x a = false) : B y a = true := by
  have off {v} (k : Rest B a b d v) (va : B v a = false) :
      Apart B a v ∧ Apart B b v ∧ B c v = true := by
    obtain ⟨p,hp⟩ := m.hasGate
    obtain ⟨pa,pb,_⟩ := m.mask p hp
    have pv := m.missed k hp
    rcases m.part k with r|r
    · exact (Bool.eq_false_iff.mp va r.1).elim
    · exact ⟨⟨fun e => Bool.eq_false_iff.mp pv (e ▸ pa),m.g.flip va⟩,
        ⟨fun e => Bool.eq_false_iff.mp pv (e ▸ pb),m.g.flip r.2.1⟩,m.g.flip r.2.2⟩
  cases ya : B y a
  · obtain ⟨ax,bx,cx⟩ := off e xa
    obtain ⟨ay,by',cy⟩ := off h ya
    exact (m.g.noStar ⟨m.f.ab,ax,ay,bx,by',xy⟩ m.f.ca m.f.cb cx cy).elim
  · rfl

theorem width (e : Rest B a b d x) (h : Rest B a b d y)
    (k : Rest B a b d z) (l : Rest B a b d w) (u : Four B x y z w) : False := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := u
  cases xa : B x a
  · exact m.hardThree h k l yz yw zw (m.softPair e h xy xa)
      (m.softPair e k xz xa) (m.softPair e l xw xa)
  cases ya : B y a
  · exact m.hardThree e k l xz xw zw xa (m.softPair h k yz ya) (m.softPair h l yw ya)
  cases za : B z a
  · exact m.hardThree e h l xy xw yw xa ya (m.softPair k l zw za)
  · exact m.hardThree e h k xy xz yz xa ya za

theorem spine : Rest B a b d c ∧ Rest B a b d d := by
  obtain ⟨p,hp⟩ := m.hasGate
  obtain ⟨_,_,pc,pd⟩ := m.mask p hp
  exact ⟨⟨fun u => Bool.eq_false_iff.mp u.1.2 (m.g.flip m.f.ca),
    fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp (m.g.silent m.f u) h, p,hp,pc⟩,
    fun u => u.2.2.1 rfl,fun ⟨_,u,_,h⟩ => Bool.eq_false_iff.mp u.2.2.2 h,p,hp,pd⟩

#print axioms width
end Negative
end Wow199.Isle
