import FivePath
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z : V}
set_option maxHeartbeats 1600000

def Quiet (B : V → V → Bool) (a b d q : V) :=
  Apart B a q ∧ Apart B b q ∧ Apart B d q

structure Fork (B : V → V → Bool) (c a b d : V) : Prop where
  ca : B c a = true
  cb : B c b = true
  cd : B c d = true
  ab : Apart B a b
  ad : Apart B a d
  bd : Apart B b d

def Hits (B : V → V → Bool) (a b d p : V) :=
  B p a = true ∨ B p b = true ∨ B p d = true

def Section (B : V → V → Bool) (a b d q : V) :=
  RestrictedReach B (Quiet B a b d) q

def BadBlock (B : V → V → Bool) (a b d q : V) :=
  ∃ r s, Section B a b d q r ∧ Section B a b d q s ∧ Apart B r s

structure Ground (B : V → V → Bool) : Prop where
  sym : ∀ i j, B i j = B j i
  loop : ∀ i, B i i = false
  free : SixTreeFree B
  no : ∀ x l, ¬ IsStar (Bedge B) x l 4
  conn : AvoidTwoConnected B

namespace Ground
variable (g : Ground B)
include g

theorem rev (h : Apart B a b) : Apart B b a := ⟨h.1.symm,(g.sym _ _).trans h.2⟩
theorem flip {e : Bool} (h : B a b = e) : B b a = e := (g.sym _ _).trans h

theorem spin (f : Fork B c a b d) : Fork B c b d a :=
  ⟨f.cb,f.cd,f.ca,f.bd,g.rev f.ab,g.rev f.ad⟩

theorem joinFour (ab : Apart B a b) (ar : Apart B a r) (as' : Apart B a s)
    (br : Apart B b r) (bs : Apart B b s)
    (pa : B p a = true) (pb : B p b = true) (pr : B p r = true) (ps : B p s = true)
    (ne : r ≠ s) : B r s = true := by
  cases rs : B r s
  · exfalso
    apply g.no p [a,b,r,s]
    refine ⟨rfl,by simp [ab.1,ar.1,as'.1,br.1,bs.1,ne],?_,?_⟩
    · apply independent_of_pairwise g.sym g.loop
      simp [List.pairwise_cons,Bedge,ab.2,ar.2,as'.2,br.2,bs.2,rs]
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
  · rfl

theorem silent (f : Fork B c a b d) (u : Quiet B a b d q) : B c q = false :=
  Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp u.2.2.2
    (g.joinFour f.ab f.ad u.1 f.bd u.2.1 f.ca f.cb f.cd h u.2.2.1))

theorem misses (f : Fork B c a b d) (u : Quiet B a b d q) (pq : B p q = true)
    (pa : B p a = true) (pb : B p b = true) : B p d = false :=
  Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp u.2.2.2
    (g.joinFour f.ab f.ad u.1 f.bd u.2.1 pa pb h pq u.2.2.1))

theorem climb {R : V → Prop} (hq : R q) (pq : B p q = true)
    (step : ∀ i j, R i → R j → B p i = true → B i j = true → B p j = true)
    (cl : ∀ i j, R i → R j → B p i = true → B p j = true → i ≠ j → B i j = true)
    (hr : RestrictedReach B R q r) (hs : RestrictedReach B R q s)
    (ne : r ≠ s) : B r s = true := by
  have all (v : V) (h : RestrictedReach B R q v) : B p v = true := by
    induction h with
    | refl => exact pq
    | step z h e ih => exact step _ _ z.right_mem h ih e
  exact cl _ _ hr.right_mem hs.right_mem (all r hr) (all s hs) ne

theorem negPair (f : Fork B c a b d) (u : Quiet B a b d q)
    (pq : B p q = true) (pa : B p a = true) (pb : B p b = false) (pc : B p c = false)
    (hr : Section B a b d q r) (hs : Section B a b d q s)
    (ne : r ≠ s) : B r s = true := by
  refine g.climb u pq ?_ ?_ hr hs ne
  · intro i j hi hj pi ij
    cases pj : B p j
    · exact (Wow199.Claw.chordless g.sym g.loop g.free (g.flip ij) (g.flip pj)
        (g.flip hj.1.2) (g.flip (g.silent f hj)) (g.flip hj.2.1.2)
        (g.flip pi) (g.flip hi.1.2) (g.flip (g.silent f hi)) (g.flip hi.2.1.2)
        pa pc pb (g.flip f.ca) f.ab.2 f.cb).elim
    · rfl
  · intro i j hi hj pi pj n
    cases ij : B i j
    · exact (Wow199.Multi.broom g.sym g.loop g.free n pa pc pb pi pj
        (g.flip f.ca) f.ab.2 hi.1.2 hj.1.2 f.cb (g.silent f hi) (g.silent f hj)
        hi.2.1.2 hj.2.1.2 ij).elim
    · rfl

theorem singleton (f : Fork B c a b d) (u : Quiet B a b d q)
    (pq : B p q = true) (pc : B p c = true) (pb : B p b = false) (pd : B p d = false)
    (hr : Section B a b d q r) (hs : Section B a b d q s)
    (ne : r ≠ s) : B r s = true := by
  refine g.climb u pq ?_ ?_ hr hs ne
  · intro i j hi hj pi ij
    cases pj : B p j
    · exact (Wow199.Multi.broom g.sym g.loop g.free f.bd.1 (g.flip pc)
        (g.silent f hi) (g.silent f hj) f.cb f.cd pi pj pb pd ij
        (g.flip hi.2.1.2) (g.flip hi.2.2.2) (g.flip hj.2.1.2) (g.flip hj.2.2.2) f.bd.2).elim
    · rfl
  · intro i j hi hj pi pj n
    cases ij : B i j
    · exact (Wow199.Multi.double g.sym g.loop g.free n f.bd.1 pc pi pj pb pd
        (g.silent f hi) (g.silent f hj) f.cb f.cd ij (g.flip hi.2.1.2)
        (g.flip hi.2.2.2) (g.flip hj.2.1.2) (g.flip hj.2.2.2) f.bd.2).elim
    · rfl

end Ground
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z : V}
set_option maxHeartbeats 1600000

def Separated (B : V → V → Bool) :=
  ∃ c a b d r s, Fork B c a b d ∧ Quiet B a b d r ∧ Quiet B a b d s ∧
    ¬ Section B a b d r s

theorem rotateQ (h : Quiet B a b d q) : Quiet B b d a q := ⟨h.2.1,h.2.2,h.1⟩
theorem rotateR (h : Section B a b d q r) : Section B b d a q r := by
  induction h with
  | refl h => exact .refl _ (rotateQ h)
  | step _ h e ih => exact .step ih (rotateQ h) e
theorem rotateB (h : BadBlock B a b d q) : BadBlock B b d a q := by
  obtain ⟨i,j,u,v,w⟩ := h
  exact ⟨i,j,rotateR u,rotateR v,w⟩

namespace Ground
variable (g : Ground B)
include g

theorem swap (f : Fork B c a b d) : Fork B c a d b :=
  ⟨f.ca,f.cd,f.cb,f.ad,f.ab,g.rev f.bd⟩

theorem same (h : BadBlock B a b d q) (e : Section B a b d q r) : BadBlock B a b d r := by
  obtain ⟨i,j,u,v,w⟩ := h
  exact ⟨i,j,restricted_trans (restricted_rev g.sym e) u,restricted_trans (restricted_rev g.sym e) v,w⟩

theorem notSingle (f : Fork B c a b d) (u : Quiet B a b d q)
    (bad : BadBlock B a b d q) (pq : B p q = true)
    (pa : B p a = true) (pb : B p b = false) : B p c = true ∧ B p d = true := by
  obtain ⟨i,j,ri,rj,ij⟩ := bad
  cases pc : B p c
  · exact False.elim (Bool.eq_false_iff.mp ij.2 (g.negPair f u pq pa pb pc ri rj ij.1))
  cases pd : B p d
  · exact False.elim (Bool.eq_false_iff.mp ij.2 (g.singleton f u pq pc pb pd ri rj ij.1))
  exact ⟨rfl,rfl⟩

theorem aligned (f : Fork B c a b d) (u : Quiet B a b d q)
    (bad : BadBlock B a b d q) (pq : B p q = true)
    (pa : B p a = true) (pb : B p b = true) : B p c = true ∧ B p d = false :=
  ⟨(g.notSingle (g.spin f) (rotateQ u) (rotateB bad) pq pb (g.misses f u pq pa pb)).1,
    g.misses f u pq pa pb⟩

theorem port (f : Fork B c a b d) (u : Quiet B a b d q) :
    ∃ p v, Section B a b d q v ∧ Hits B a b d p ∧ B p v = true := by
  have ne : ¬ Quiet B a b d a := fun h => h.1.1 rfl
  obtain ⟨p,_,_,bd,_,_,np,_⟩ := remote_component_has_three_gateways B g.conn
    (Quiet B a b d) q a u ne (fun v hv => g.flip hv.1.2)
  obtain ⟨v,hv,vp⟩ := bd.2
  have ev := hv.right_mem
  have hit {w} (h : Apart B w v) : w ≠ p := by
    intro e
    subst w
    exact Bool.eq_false_iff.mp h.2 (g.flip vp)
  refine ⟨p,v,hv,?_,g.flip vp⟩
  unfold Hits
  apply Classical.byContradiction
  intro h
  simp only [not_or] at h
  exact np ⟨⟨hit ev.1,g.flip (Bool.eq_false_iff.mpr h.1)⟩,
    ⟨hit ev.2.1,g.flip (Bool.eq_false_iff.mpr h.2.1)⟩,
    ⟨hit ev.2.2,g.flip (Bool.eq_false_iff.mpr h.2.2)⟩⟩

theorem moveOut (f : Fork B c a b d) (u : Quiet B a b d q)
    (bad : BadBlock B a b d q) (pq : B p q = true)
    (pa : B p a = true) (pb : B p b = true)
    (reach : Section B a b d q r) (qr : Apart B q r) : Separated B := by
  have new : Fork B p a b q := ⟨pa,pb,pq,f.ab,u.1,u.2.1⟩
  have er := reach.right_mem
  refine ⟨p,a,b,q,r,d,new,⟨er.1,er.2.1,qr⟩,⟨f.ad,f.bd,g.rev u.2.2⟩,?_⟩
  have stay (w) (h : Section B a b q r w) : Section B a b d q w := by
    induction h with
    | refl => exact reach
    | @step x y h hy xy ih =>
      have ex := ih.right_mem
      have nd : d ≠ y := fun e => Bool.eq_false_iff.mp (g.flip ex.2.2.2) (e.symm ▸ xy)
      have anti : B d y = false := by
        apply Bool.eq_false_iff.mpr
        intro dy
        have z := g.notSingle (g.spin (g.spin f)) (rotateQ (rotateQ ex))
          (rotateB (rotateB (g.same bad ih))) (g.flip xy) (g.flip dy) (g.flip hy.1.2)
        exact Bool.eq_false_iff.mp (g.flip hy.2.1.2) z.2
      exact .step ih ⟨hy.1,hy.2.1,nd,anti⟩ xy
  intro h
  exact (stay d h).right_mem.2.2.1 rfl

theorem switch (f : Fork B c a b d) (u : Quiet B a b d q)
    (bad : BadBlock B a b d q) (pq : B p q = true) (pa : B p a = true) (pb : B p b = true) :
    Separated B := by
  obtain ⟨pc,pd⟩ := g.aligned f u bad pq pa pb
  obtain ⟨r,s,hr,hs,rs⟩ := (show BadBlock B a b d q from bad)
  have er := hr.right_mem
  have es := hs.right_mem
  cases pr : B p r
  case true => exact g.moveOut f er (g.same bad hr) pr pa pb (restricted_trans (restricted_rev g.sym hr) hs) rs
  cases ps : B p s
  case true => exact g.moveOut f es (g.same bad hs) ps pa pb (restricted_trans (restricted_rev g.sym hs) hr) (g.rev rs)
  cases qr : B q r
  case false =>
    have n : q ≠ r := by intro e; rw [e,pr] at pq; contradiction
    exact g.moveOut f u bad pq pa pb hr ⟨n,qr⟩
  cases qs : B q s
  case false =>
    have n : q ≠ s := by intro e; rw [e,ps] at pq; contradiction
    exact g.moveOut f u bad pq pa pb hs ⟨n,qs⟩
  exact False.elim (Wow199.Multi.broom g.sym g.loop g.free rs.1 (g.flip pq)
    (g.flip (g.silent f u)) (g.flip u.2.2.2) qr qs pc pd pr ps
    f.cd (g.silent f er) (g.silent f es) er.2.2.2 es.2.2.2 rs.2)

theorem choose (f : Fork B c a b d) (u : Quiet B a b d q)
    (bad : BadBlock B a b d q) (pq : B p q = true) (pa : B p a = true) : Separated B := by
  cases pb : B p b
  · have pd := (g.notSingle f u bad pq pa pb).2
    exact g.switch (g.spin (g.spin f)) (rotateQ (rotateQ u)) (rotateB (rotateB bad)) pq pd pa
  · exact g.switch f u bad pq pa pb

theorem split (f : Fork B c a b d) (u : Quiet B a b d r) (v : Quiet B a b d s)
    (rs : Apart B r s) : Separated B := by
  by_cases link : Section B a b d r s
  · have bad : BadBlock B a b d r := ⟨r,s,.refl _ u,link,rs⟩
    obtain ⟨p,q,hq,e,pq⟩ := g.port f u
    have z := hq.right_mem
    have k := g.same bad hq
    rcases e with pa|pb|pd
    · exact g.choose f z k pq pa
    · exact g.choose (g.spin f) (rotateQ z) (rotateB k) pq pb
    · exact g.choose (g.spin (g.spin f)) (rotateQ (rotateQ z)) (rotateB (rotateB k)) pq pd
  · exact ⟨c,a,b,d,r,s,f,u,v,link⟩

#print axioms split
end Ground
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z : V}
set_option maxHeartbeats 1600000

def Entry (B : V → V → Bool) (a b d p q : V) :=
  Quiet B a b d q ∧ Hits B a b d p ∧ B p q = true

def Tail (B : V → V → Bool) (a b d p q r : V) :=
  Entry B a b d p q ∧ Quiet B a b d r ∧ B q r = true ∧ B p r = false

def Aligned (B : V → V → Bool) (c a b d p : V) :=
  B p a = true ∧ B p b = true ∧ B p c = true ∧ B p d = false

theorem turn (e : Entry B a b d p q) : Entry B b d a p q := by
  refine ⟨rotateQ e.1,?_,e.2.2⟩
  have h := e.2.1
  unfold Hits at *
  rcases h with h|h|h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

theorem tailTurn (e : Tail B a b d p q r) : Tail B b d a p q r :=
  ⟨turn e.1,rotateQ e.2.1,e.2.2⟩

namespace Ground
variable (g : Ground B)
include g

theorem oneAt (f : Fork B c a b d) (e : Entry B a b d p q)
    (pa : B p a = true) (pb : B p b = false) (pd : B p d = false) : B p c = true := by
  cases pc : B p c
  · have h := e.1
    exact False.elim (Wow199.Multi.broom g.sym g.loop g.free f.bd.1 f.ca (g.flip pc)
      (g.silent f h) f.cb f.cd (g.flip pa) h.1.2 f.ab.2 f.ad.2 e.2.2
      pb pd (g.flip h.2.1.2) (g.flip h.2.2.2) f.bd.2)
  · rfl

theorem neighborsFirst (f : Fork B c a b d) (e : Entry B a b d p q)
    (pa : B p a = true) (sr : Quiet B a b d r) (pr : B p r = true) (ne : q ≠ r) :
    B q r = true := by
  cases pb : B p b
  case true => exact g.joinFour f.ab e.1.1 sr.1 e.1.2.1 sr.2.1 pa pb e.2.2 pr ne
  cases pd : B p d
  case true => exact g.joinFour f.ad e.1.1 sr.1 e.1.2.2 sr.2.2 pa pd e.2.2 pr ne
  have pc := g.oneAt f e pa pb pd
  cases qr : B q r
  · exact False.elim (Wow199.Multi.double g.sym g.loop g.free ne f.bd.1 pc e.2.2 pr pb pd
      (g.silent f e.1) (g.silent f sr) f.cb f.cd qr (g.flip e.1.2.1.2) (g.flip e.1.2.2.2)
      (g.flip sr.2.1.2) (g.flip sr.2.2.2) f.bd.2)
  · rfl

theorem neighbors (f : Fork B c a b d) (e : Entry B a b d p q)
    (sr : Quiet B a b d r) (pr : B p r = true) (ne : q ≠ r) : B q r = true := by
  rcases e.2.1 with h|h|h
  · exact g.neighborsFirst f e h sr pr ne
  · exact g.neighborsFirst (g.spin f) (turn e) h (rotateQ sr) pr ne
  · exact g.neighborsFirst (g.spin (g.spin f)) (turn (turn e)) h (rotateQ (rotateQ sr)) pr ne

theorem privateEdge (f : Fork B c a b d) (e : Entry B a b d p q)
    (sr : Quiet B a b d r) (diff : ¬ Section B a b d q r) : B p r = false := by
  have ne : q ≠ r := fun h => by subst r; exact diff (.refl _ e.1)
  exact Bool.eq_false_iff.mpr (fun pr =>
    diff (.step (.refl _ e.1) sr (g.neighbors f e sr pr ne)))

theorem atTail (f : Fork B c a b d) (e : Tail B a b d p q r)
    (pa : B p a = true) (pb : B p b = false) : B p c = true ∧ B p d = true := by
  obtain ⟨⟨u,_,pq⟩,v,qr,pr⟩ := e
  cases pc : B p c
  · exact False.elim (Wow199.Claw.chordless g.sym g.loop g.free (g.flip qr) (g.flip pr)
        (g.flip v.1.2) (g.flip (g.silent f v)) (g.flip v.2.1.2)
        (g.flip pq) (g.flip u.1.2) (g.flip (g.silent f u)) (g.flip u.2.1.2)
        pa pc pb (g.flip f.ca) f.ab.2 f.cb)
  cases pd : B p d
  · exact False.elim (Wow199.Multi.broom g.sym g.loop g.free f.bd.1 (g.flip pc)
        (g.silent f u) (g.silent f v) f.cb f.cd pq pr pb pd qr
        (g.flip u.2.1.2) (g.flip u.2.2.2) (g.flip v.2.1.2) (g.flip v.2.2.2) f.bd.2)
  · exact ⟨rfl,rfl⟩

theorem tailForm (f : Fork B c a b d) (e : Tail B a b d p q r) :
    Aligned B c a b d p ∨ Aligned B c b d a p ∨ Aligned B c d a b p := by
  have pair {i j k : V} (f : Fork B c i j k) (e : Tail B i j k p q r)
      (pi : B p i = true) (pj : B p j = true) : Aligned B c i j k p :=
    have pk := g.misses f e.1.1 e.1.2.2 pi pj
    ⟨pi,pj,(g.atTail (g.spin f) (tailTurn e) pj pk).1,pk⟩
  have h := e.1.2.1
  unfold Hits at h
  cases pa : B p a
  · cases pb : B p b
    · have pd := h.resolve_left (Bool.eq_false_iff.mp pa) |>.resolve_left (Bool.eq_false_iff.mp pb)
      exact False.elim (Bool.eq_false_iff.mp pb
        (g.atTail (g.spin (g.spin f)) (tailTurn (tailTurn e)) pd pa).2)
    · cases pd : B p d
      · exact False.elim (Bool.eq_false_iff.mp pa (g.atTail (g.spin f) (tailTurn e) pb pd).2)
      · exact .inr (.inl (pair (g.spin f) (tailTurn e) pb pd))
  · cases pb : B p b
    · exact .inr (.inr (pair (g.spin (g.spin f)) (tailTurn (tailTurn e)) (g.atTail f e pa pb).2 pa))
    · exact .inl (pair f e pa pb)

end Ground
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z : V}
set_option maxHeartbeats 1600000

variable {w i : V}

def Sync (B : V → V → Bool) (c a b d p w : V) :=
  (Aligned B c a b d p ∧ Aligned B c a b d w) ∨
  (Aligned B c b d a p ∧ Aligned B c b d a w) ∨
  (Aligned B c d a b p ∧ Aligned B c d a b w)

theorem rotateN (h : ¬ Section B a b d q r) : ¬ Section B b d a q r :=
  fun e => h (rotateR (rotateR e))

namespace Ground
variable (g : Ground B)
include g

theorem sep (h : ¬ Section B a b d q t) : ¬ Section B a b d t q :=
  fun e => h (restricted_rev g.sym e)

theorem apart (hq : Quiet B a b d q) (ht : Quiet B a b d t)
    (h : ¬ Section B a b d q t) : B q t = false :=
  Bool.eq_false_iff.mpr (fun e => h (.step (.refl _ hq) ht e))

theorem alignedCross (f : Fork B c a b d) (e : Tail B a b d p q r)
    (k : Entry B a b d w t) (h : ¬ Section B a b d q t)
    (m : Aligned B c a b d p) : B p w = true ∧ Aligned B c a b d w := by
  obtain ⟨pa,pb,pc,pd⟩ := m
  have qu := e.1.1
  have ru := e.2.1
  have tu := k.1
  have pq := e.1.2.2
  have qr := e.2.2.1
  have pr := e.2.2.2
  have wt := k.2.2
  have rt : ¬ Section B a b d r t := fun z => h (restricted_trans (.step (.refl _ qu) ru qr) z)
  have qt := g.apart qu tu h
  have rt' := g.apart ru tu rt
  have wq := g.privateEdge f k qu (g.sep h)
  have wr := g.privateEdge f k ru (g.sep rt)
  have pt := g.privateEdge f e.1 tu h
  have middle (j) (pj : B p j = true) (wj : B w j = true)
      (jq : B j q = false) (jr : B j r = false) (jt : B j t = false) :
      B p w = true := by
    cases pw : B p w
    · exact False.elim (Wow199.Claw.chordless g.sym g.loop g.free
        (g.flip qr) (g.flip pr) (g.flip jr) (g.flip wr) rt' (g.flip pq) (g.flip jq)
        (g.flip wq) qt pj pw pt (g.flip wj) jt wt)
    · rfl
  have pw : B p w = true := by
    cases wa : B w a
    case true => exact middle a pa wa qu.1.2 ru.1.2 tu.1.2
    cases wb : B w b
    case true => exact middle b pb wb qu.2.1.2 ru.2.1.2 tu.2.1.2
    have wd := k.2.1.resolve_left (Bool.eq_false_iff.mp wa) |>.resolve_left (Bool.eq_false_iff.mp wb)
    exact middle c pc (g.oneAt (g.spin (g.spin f)) (turn (turn k)) wd wa wb)
      (g.silent f qu) (g.silent f ru) (g.silent f tu)
  have same (j) (pj : B p j = true)
      (jq : B j q = false) (jr : B j r = false) (jt : B j t = false) :
      B w j = true := by
    cases wj : B w j
    · exact False.elim (Wow199.Five.twigs g.sym g.loop g.free
        (g.flip pj) jq (g.flip wj) jr jt pq pw pr pt (g.flip wq) qr qt wr wt rt')
    · rfl
  have wa := same a pa qu.1.2 ru.1.2 tu.1.2
  have wb := same b pb qu.2.1.2 ru.2.1.2 tu.2.1.2
  exact ⟨pw,wa,wb,same c pc (g.silent f qu) (g.silent f ru) (g.silent f tu),
    g.misses f tu wt wa wb⟩

theorem coherent (f : Fork B c a b d) (e : Tail B a b d p q r)
    (k : Entry B a b d w t) (h : ¬ Section B a b d q t) :
    B p w = true ∧ Sync B c a b d p w := by
  rcases g.tailForm f e with pa|pb|pd
  · obtain ⟨x,y⟩ := g.alignedCross f e k h pa
    exact ⟨x,.inl ⟨pa,y⟩⟩
  · obtain ⟨x,y⟩ := g.alignedCross (g.spin f) (tailTurn e) (turn k) (rotateN h) pb
    exact ⟨x,.inr (.inl ⟨pb,y⟩)⟩
  · obtain ⟨x,y⟩ := g.alignedCross (g.spin (g.spin f)) (tailTurn (tailTurn e))
      (turn (turn k)) (rotateN (rotateN h)) pd
    exact ⟨x,.inr (.inr ⟨pd,y⟩)⟩

theorem uniqueTail (f : Fork B c a b d) (e : Tail B a b d p q r)
    (k : Tail B a b d w t s) : Section B a b d q t := by
  apply Classical.byContradiction
  intro h
  have pw := (g.coherent f e k.1 h).1
  have qu := e.1.1
  have ru := e.2.1
  have tu := k.1.1
  have su := k.2.1
  have rt : ¬ Section B a b d r t :=
    fun z => h (restricted_trans (.step (.refl _ qu) ru e.2.2.1) z)
  have qs : ¬ Section B a b d q s :=
    fun z => h (.step z tu (g.flip k.2.2.1))
  have rs : ¬ Section B a b d r s :=
    fun z => rt (.step z tu (g.flip k.2.2.1))
  exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip e.2.2.1)
    (g.flip e.2.2.2) (g.flip (g.privateEdge f k.1 ru (g.sep rt))) (g.apart ru tu rt)
    (g.apart ru su rs) (g.flip e.1.2.2) (g.flip (g.privateEdge f k.1 qu (g.sep h)))
    (g.apart qu tu h) (g.apart qu su qs) pw (g.privateEdge f e.1 tu h)
    (g.privateEdge f e.1 su qs) k.1.2.2 k.2.2.2 k.2.2.1

#print axioms coherent
#print axioms uniqueTail
end Ground
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t : V}
set_option maxHeartbeats 1600000

variable {i j w : V}

/-- Data at two remote components of a fixed claw. -/
structure Duo (B : V → V → Bool) (c a b d p q w t : V) : Prop where
  ground : Ground B
  fork : Fork B c a b d
  left : Entry B a b d p q
  right : Entry B a b d w t
  diff : ¬ Section B a b d q t

namespace Duo
variable (z : Duo B c a b d p q w t)
include z
theorem swap : Duo B c a b d w t p q :=
  ⟨z.ground,z.fork,z.right,z.left,z.ground.sep z.diff⟩

theorem ft : B p t = false := z.ground.privateEdge z.fork z.left z.right.1 z.diff
theorem far : B q t = false := z.ground.apart z.left.1 z.right.1 z.diff

theorem anti (h : i ∈ [c,a,b,d]) : B i q = false := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  · exact h.symm ▸ z.ground.silent z.fork z.left.1
  · exact h.symm ▸ z.left.1.1.2
  · exact h.symm ▸ z.left.1.2.1.2
  · exact h.symm ▸ z.left.1.2.2.2

theorem distinct (h : i ∈ [a,b,d]) : q ≠ i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · exact fun e => z.left.1.1.1 (h.symm.trans e.symm)
  · exact fun e => z.left.1.2.1.1 (h.symm.trans e.symm)
  · exact fun e => z.left.1.2.2.1 (h.symm.trans e.symm)

theorem iq (h : i ∈ [a,b,d]) (k : j ∈ [a,b,d]) : B i j = false := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h k
  have f := z.fork
  have g := z.ground
  rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl <;>
    first | apply g.loop | exact f.ab.2 | exact f.ad.2 | exact f.bd.2 |
      exact g.flip f.ab.2 | exact g.flip f.ad.2 | exact g.flip f.bd.2

theorem spoke (h : i ∈ [a,b,d]) : B c i = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> first | exact z.fork.ca | exact z.fork.cb | exact z.fork.cd

theorem onlyLeft (pw : B p w = true) (hi : i ∈ [a,b,d]) (hj : j ∈ [a,b,d])
    (pi : B p i = true) (wi : B w i = false) (pj : B p j = true) (wj : B w j = false)
    (ij : i ≠ j) : False := by
  have g := z.ground
  have qw : Apart B q w := ⟨fun e => by
    have h := z.far; rw [e,z.right.2.2] at h; contradiction, g.flip z.swap.ft⟩
  have ww {l : V} (h : l ∈ [a,b,d]) (wl : B w l = false) : Apart B w l :=
    ⟨fun e => by
      have y := z.swap.anti (List.mem_cons_of_mem c h)
      rw [← e,z.right.2.2] at y; contradiction,wl⟩
  exact Bool.eq_false_iff.mp (z.iq hi hj) (g.joinFour qw
    ⟨z.distinct hi,g.flip (z.anti (List.mem_cons_of_mem _ hi))⟩
    ⟨z.distinct hj,g.flip (z.anti (List.mem_cons_of_mem _ hj))⟩
    (ww hi wi) (ww hj wj) z.left.2.2 pw pi pj ij)

theorem noOpposite (pw : B p w = true) (hi : i ∈ [a,b,d]) (hj : j ∈ [a,b,d])
    (pi : B p i = true) (wi : B w i = false) (pj : B p j = false) (wj : B w j = true) : False := by
  have g := z.ground
  exact Wow199.Multi.double g.sym g.loop g.free (z.distinct hi) (z.swap.distinct hj)
    pw z.left.2.2 pi z.ft pj z.swap.ft wi z.right.2.2 wj
    (g.flip (z.anti (List.mem_cons_of_mem _ hi))) z.far
    (g.flip (z.anti (List.mem_cons_of_mem _ hj))) (z.swap.anti (List.mem_cons_of_mem _ hi))
    (z.iq hi hj) (g.flip (z.swap.anti (List.mem_cons_of_mem _ hj)))

theorem commonMiss (pw : B p w = true) (hi : i ∈ [a,b,d])
    (pi : B p i = false) (wi : B w i = false)
    (pc : B p c = false) (wc : B w c = true) : False := by
  have g := z.ground
  exact Wow199.Five.twigs g.sym g.loop g.free (g.flip z.right.2.2) (g.flip z.ft)
    (g.flip (z.swap.anti (by simp))) (g.flip z.far) (g.flip (z.swap.anti (List.mem_cons_of_mem _ hi)))
    (g.flip pw) wc z.swap.ft wi pc z.left.2.2 pi (z.anti (by simp))
    (z.spoke hi) (g.flip (z.anti (List.mem_cons_of_mem _ hi)))

theorem commonA (pw : B p w = false) (hi : i ∈ [c,a,b,d]) (hj : j ∈ [c,a,b,d])
    (pi : B p i = true) (wi : B w i = true) (pj : B p j = true) (wj : B w j = false)
    (ij : B i j = false) : False := by
  have g := z.ground
  exact Wow199.Multi.broom g.sym g.loop g.free
    (show q ≠ j from fun e => by
      have d : j = q := e.symm
      rcases List.mem_cons.mp hj with s|s
      · have cq := z.fork.ca
        rw [← s,d] at cq
        exact Bool.eq_false_iff.mp (g.flip z.left.1.1.2) cq
      · exact z.distinct s e)
    pi pw z.ft z.left.2.2 pj (g.flip wi) (z.swap.anti hi) (z.anti hi) ij
    z.right.2.2 z.swap.ft wj (g.flip z.far) (g.flip (z.swap.anti hj)) (g.flip (z.anti hj))

theorem commonB (pw : B p w = false) (hi : i ∈ [c,a,b,d]) (hj : j ∈ [c,a,b,d])
    (pi : B p i = true) (wi : B w i = true) (pj : B p j = false) (wj : B w j = false)
    (ij : B i j = true) : False := by
  have g := z.ground
  exact Wow199.Five.twigs g.sym g.loop g.free (g.flip ij) (g.flip pj) (g.flip wj)
    (z.anti hj) (z.swap.anti hj) (g.flip pi) (g.flip wi) (z.anti hi) (z.swap.anti hi)
    pw z.left.2.2 z.ft z.swap.ft z.right.2.2 z.far

theorem mixed (pw : B p w = false) (hi : i ∈ [a,b,d]) (pi : B p i = true)
    (wi : B w i = false) (pc : B p c = false) (wc : B w c = true) : False := by
  have g := z.ground
  exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip z.left.2.2)
    (g.flip (z.anti (List.mem_cons_of_mem _ hi))) (g.flip (z.anti (by simp)))
    (g.flip z.swap.ft) z.far pi pc pw z.ft (g.flip (z.spoke hi)) (g.flip wi)
    (z.swap.anti (List.mem_cons_of_mem _ hi)) (g.flip wc)
    (z.swap.anti (by simp)) z.right.2.2

end Duo
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t : V}
set_option maxHeartbeats 1600000

variable {i j w : V}

def Below (B : V → V → Bool) (a b d p w : V) :=
  ∀ i ∈ [a,b,d], B p i = true → B w i = true
def EqualLeaves (B : V → V → Bool) (a b d p w : V) :=
  ∀ i ∈ [a,b,d], B p i = B w i
def Contrary (B : V → V → Bool) (a b d p w : V) :=
  ∀ i ∈ [a,b,d], B p i ≠ B w i

/-- Cross-group rule. Vertices in the same remote component are excluded. -/
def MatchLaw (B : V → V → Bool) (c a b d p w : V) :=
  (B p w = true ∧ B p c = B w c ∧ (Below B a b d p w ∨ Below B a b d w p) ∧
     (B p c = false → EqualLeaves B a b d p w)) ∨
  (B p w = false ∧
    ((B p c ≠ B w c ∧ EqualLeaves B a b d p w) ∨
     (B p c = true ∧ B w c = true ∧ Contrary B a b d p w)))

namespace Duo
variable (z : Duo B c a b d p q w t)
include z

theorem hit : ∃ i ∈ [a,b,d], B p i = true := by
  rcases z.left.2.1 with h|h|h
  · exact ⟨a,by simp,h⟩
  · exact ⟨b,by simp,h⟩
  · exact ⟨d,by simp,h⟩

theorem blank : ∃ i ∈ [a,b,d], B p i = false := by
  cases pa : B p a
  · exact ⟨a,by simp,pa⟩
  cases pb : B p b
  · exact ⟨b,by simp,pb⟩
  exact ⟨d,by simp,z.ground.misses z.fork z.left.1 z.left.2.2 pa pb⟩

theorem two (pc : B p c = false) : (B p a = true ∧ B p b = true) ∨
    (B p b = true ∧ B p d = true) ∨ (B p d = true ∧ B p a = true) := by
  have f := z.fork
  have g := z.ground
  have h := z.left
  have e := h.2.1
  unfold Hits at e
  cases pa : B p a <;> cases pb : B p b <;> cases pd : B p d <;>
    first
      | exact .inl ⟨rfl,rfl⟩
      | exact .inr (.inl ⟨rfl,rfl⟩)
      | exact .inr (.inr ⟨rfl,rfl⟩)
      | exact False.elim (Bool.eq_false_iff.mp pc (g.oneAt f h pa pb pd))
      | exact False.elim (Bool.eq_false_iff.mp pc (g.oneAt (g.spin f) (turn h) pb pd pa))
      | exact False.elim (Bool.eq_false_iff.mp pc (g.oneAt (g.spin (g.spin f)) (turn (turn h)) pd pa pb))
      | simp [pa,pb,pd] at e

theorem negSat (pc : B p c = false) (hi : i ∈ [a,b,d]) (pi : B p i = false)
    (hj : j ∈ [a,b,d]) (ne : j ≠ i) : B p j = true := by
  have k := z.two pc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases k with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;>
    first | exact l | exact r | exact (ne rfl).elim | (rw [pi] at l; contradiction) |
      (rw [pi] at r; contradiction)

theorem order (pw : B p w = true) : Below B a b d p w ∨ Below B a b d w p := by
  by_cases h : Below B a b d p w
  · exact .inl h
  right
  intro j hj wj
  cases pj : B p j
  · exfalso
    apply h
    intro i hi pi
    cases wi : B w i
    · exact (z.noOpposite pw hi hj pi wi pj wj).elim
    · rfl
  · rfl

theorem bothMiss (pw : B p w = true) :
    ∃ i ∈ [a,b,d], B p i = false ∧ B w i = false := by
  rcases z.order pw with h|h
  · obtain ⟨i,hi,wi⟩ := z.swap.blank
    exact ⟨i,hi,Bool.eq_false_iff.mpr (fun e => Bool.eq_false_iff.mp wi (h i hi e)),wi⟩
  · obtain ⟨i,hi,pi⟩ := z.blank
    exact ⟨i,hi,pi,Bool.eq_false_iff.mpr (fun e => Bool.eq_false_iff.mp pi (h i hi e))⟩

theorem equal (pw : B p w = false) (hi : i ∈ [a,b,d])
    (pi : B p i = true) (wi : B w i = true) : EqualLeaves B a b d p w := by
  intro j hj
  have h := List.mem_cons_of_mem c hi
  have k := List.mem_cons_of_mem c hj
  cases pj : B p j <;> cases wj : B w j
  · rfl
  · exact (z.swap.commonA (z.ground.flip pw) h k wi pi wj pj (z.iq hi hj)).elim
  · exact (z.commonA pw h k pi wi pj wj (z.iq hi hj)).elim
  · rfl

theorem antiCommon (pw : B p w = false) (hi : i ∈ [a,b,d])
    (pi : B p i = true) (wi : B w i = true) : B p c ≠ B w c := by
  intro e
  have eq := z.equal pw hi pi wi
  cases pc : B p c
  · exact z.commonB pw (List.mem_cons_of_mem c hi) (by simp)
      pi wi pc (e.symm.trans pc) (z.ground.flip (z.spoke hi))
  · obtain ⟨j,hj,pj⟩ := z.blank
    exact z.commonB pw (by simp) (List.mem_cons_of_mem c hj) pc (e.symm.trans pc)
      pj ((eq j hj).symm.trans pj) (z.spoke hj)

theorem posWhenDisjoint (pw : B p w = false)
    (no : ¬ ∃ i ∈ [a,b,d], B p i = true ∧ B w i = true) : B p c = true := by
  cases pc : B p c
  · exfalso
    cases wc : B w c
    · have F (i) (hi : i ∈ [a,b,d]) (x : B p i = true) (y : B w i = true) :
          False := no ⟨i,hi,x,y⟩
      rcases z.two pc with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;>
        rcases z.swap.two wc with ⟨s,t⟩|⟨s,t⟩|⟨s,t⟩ <;>
        first | exact F _ (by simp) l s | exact F _ (by simp) l t |
          exact F _ (by simp) r s | exact F _ (by simp) r t
    · obtain ⟨i,hi,pi⟩ := z.hit
      exact z.mixed pw hi pi (Bool.eq_false_iff.mpr (fun w => no ⟨i,hi,pi,w⟩)) pc wc
  · rfl

theorem law : MatchLaw B c a b d p w := by
  have g := z.ground
  cases pw : B p w
  · refine .inr ⟨pw,?_⟩
    by_cases h : ∃ i ∈ [a,b,d], B p i = true ∧ B w i = true
    · obtain ⟨i,hi,pi,wi⟩ := h
      exact .inl ⟨z.antiCommon pw hi pi wi,z.equal pw hi pi wi⟩
    have pc := z.posWhenDisjoint pw h
    have wc := z.swap.posWhenDisjoint (g.flip pw)
      (fun ⟨i,hi,wi,pi⟩ => h ⟨i,hi,pi,wi⟩)
    refine .inr ⟨pc,wc,?_⟩
    intro i hi e
    cases pi : B p i
    · exact z.commonB pw (by simp) (List.mem_cons_of_mem c hi)
        pc wc pi (e.symm.trans pi) (z.spoke hi)
    · exact h ⟨i,hi,pi,e.symm.trans pi⟩
  · obtain ⟨i,hi,pi,wi⟩ := z.bothMiss pw
    have eq : B p c = B w c := by
      cases pc : B p c <;> cases wc : B w c
      · rfl
      · exact (z.commonMiss pw hi pi wi pc wc).elim
      · exact (z.swap.commonMiss (g.flip pw) hi wi pi wc pc).elim
      · rfl
    refine .inl ⟨pw,eq,z.order pw,?_⟩
    intro pc j hj
    by_cases ne : j = i
    · subst j; exact pi.trans wi.symm
    exact (z.negSat pc hi pi hj ne).trans (z.swap.negSat (eq.symm.trans pc) hi wi hj ne).symm

#print axioms law
end Duo
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t : V}
set_option maxHeartbeats 1600000

variable {i j w : V}


def Port (B : V → V → Bool) (a b d q p : V) :=
  ∃ v, Section B a b d q v ∧ Entry B a b d p v

def Regular (B : V → V → Bool) (a b d q : V) :=
  (∀ r s, Section B a b d q r → Section B a b d q s → r ≠ s → B r s = true) ∧
  (∀ p, Port B a b d q p → ∀ r, Section B a b d q r → B p r = true)

def ThreePorts (B : V → V → Bool) (a b d q : V) :=
  ∃ i j k, Port B a b d q i ∧ Port B a b d q j ∧ Port B a b d q k ∧
    i ≠ j ∧ i ≠ k ∧ j ≠ k

structure Frame (B : V → V → Bool) (c a b d r s : V) : Prop where
  fork : Fork B c a b d
  first : Quiet B a b d r
  second : Quiet B a b d s
  diff : ¬ Section B a b d r s
  three : ∀ v, Quiet B a b d v → ThreePorts B a b d v
  complete : ∀ p q t, Entry B a b d p q → Quiet B a b d t → B p t = true →
    q ≠ t → B q t = true
  cross : ∀ q t p w, ¬ Section B a b d q t → Port B a b d q p → Port B a b d t w →
    B p t = false ∧ MatchLaw B c a b d p w
  ordinary : (∀ q, Quiet B a b d q → Regular B a b d q) ∨
    ∃ p q v, Tail B a b d p q v ∧
      (∀ t, Quiet B a b d t → ¬ Section B a b d q t → Regular B a b d t) ∧
      ∀ w t, Entry B a b d w t → ¬ Section B a b d q t →
        B p w = true ∧ Sync B c a b d p w

namespace Ground
variable (g : Ground B)
include g
theorem three (f : Fork B c a b d) (u : Quiet B a b d q) : ThreePorts B a b d q := by
  have ne : ¬ Quiet B a b d a := fun h => h.1.1 rfl
  obtain ⟨i,j,k,ii,jj,kk,ni,nj,nk,ij,ik,jk⟩ := remote_component_has_three_gateways B g.conn
    (Quiet B a b d) q a u ne (fun v hv => g.flip hv.1.2)
  have make (p) (bd : Wow199.K14.Boundary B (Section B a b d q) p)
      (np : ¬ Quiet B a b d p) : Port B a b d q p := by
    obtain ⟨v,hv,vp⟩ := bd.2
    have ev := hv.right_mem
    have hit {w} (h : Apart B w v) : w ≠ p := by
      intro e
      subst w
      exact Bool.eq_false_iff.mp h.2 (g.flip vp)
    refine ⟨v,hv,ev,?_,g.flip vp⟩
    unfold Hits
    apply Classical.byContradiction
    intro h
    simp only [not_or] at h
    exact np ⟨⟨hit ev.1,g.flip (Bool.eq_false_iff.mpr h.1)⟩,
      ⟨hit ev.2.1,g.flip (Bool.eq_false_iff.mpr h.2.1)⟩,
      ⟨hit ev.2.2,g.flip (Bool.eq_false_iff.mpr h.2.2)⟩⟩
  exact ⟨i,j,k,make i ii ni,make j jj nj,make k kk nk,ij,ik,jk⟩

theorem regular (f : Fork B c a b d) (u : Quiet B a b d q)
    (h : ∀ i j k, Section B a b d q j → Tail B a b d i j k → False) :
    Regular B a b d q := by
  have all (i) (hi : Port B a b d q i) (r) (hr : Section B a b d q r) : B i r = true := by
    obtain ⟨j,hj,ij⟩ := hi
    have step (k) (hk : Section B a b d j k) : B i k = true := by
      induction hk with
      | refl => exact ij.2.2
      | @step l m cur hm lm ih =>
        cases im : B i m
        · exact (h i l m (restricted_trans hj cur) ⟨⟨cur.right_mem,ij.2.1,ih⟩,hm,lm,im⟩).elim
        · rfl
    exact step r (restricted_trans (restricted_rev g.sym hj) hr)
  obtain ⟨i,_,_,hi,_⟩ := g.three f u
  refine ⟨?_,all⟩
  intro r s hr hs ne
  have ir := all i hi r hr
  have is' := all i hi s hs
  obtain ⟨_,_,e⟩ := hi
  exact g.neighbors f ⟨hr.right_mem,e.2.1,ir⟩ hs.right_mem is' ne

theorem framing (f : Fork B c a b d) (u : Quiet B a b d r) (v : Quiet B a b d s)
    (diff : ¬ Section B a b d r s) : Frame B c a b d r s := by
  refine ⟨f,u,v,diff,fun _ h => g.three f h,fun _ _ _ e k h n => g.neighbors f e k h n,?_,?_⟩
  · intro q t p w dis hp hw
    obtain ⟨i,qi,pi⟩ := hp
    obtain ⟨j,tj,wj⟩ := hw
    have it : ¬ Section B a b d i t := fun h => dis (restricted_trans qi h)
    have ij : ¬ Section B a b d i j := fun h => it (restricted_trans h (restricted_rev g.sym tj))
    exact ⟨g.privateEdge f pi (restricted_left_mem tj) it,
      (show Duo B c a b d p i w j from ⟨g,f,pi,wj,ij⟩).law⟩
  · by_cases h : ∃ p q v, Tail B a b d p q v
    · obtain ⟨p,q,y,h⟩ := h
      refine .inr ⟨p,q,y,h,?_,fun _ _ k d => g.coherent f h k d⟩
      intro t u dis
      apply g.regular f u
      intro i j k tj ij
      exact dis (restricted_trans (g.uniqueTail f h ij) (restricted_rev g.sym tj))
    · exact .inl (fun _ k => g.regular f k (fun i j l _ e => h ⟨i,j,l,e⟩))

#print axioms framing
end Ground
end Wow199.Isle
