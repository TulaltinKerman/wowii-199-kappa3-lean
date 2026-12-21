import CleanClaw
namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000

variable {D K : V → Prop} {L : List V}

namespace Duo
variable (z0 : Duo B c a b d p q w t)
include z0

/-- An internal nonedge with disjoint masks forces every foreign gateway to
    meet the leaf mask of both endpoints. -/
theorem crossing (e : Entry B a b d v q) (pv : B p v = false)
    (sep : ∀ x ∈ [a,b,d], B p x = true → B v x = false) :
    ∃ i ∈ [a,b,d], B p i = true ∧ B w i = true := by
  have g := z0.ground
  have z1 : Duo B c a b d v q w t := ⟨g,z0.fork,e,z0.right,z0.diff⟩
  obtain ⟨i,hi,pi⟩ := z0.hit
  obtain ⟨j,hj,vj⟩ := z1.hit
  apply Classical.byContradiction
  intro h
  have pw : B p w = false := by
    cases k : B p w
    · rfl
    · rcases z0.order k with s|s
      · exact False.elim (h ⟨i,hi,pi,s i hi pi⟩)
      · obtain ⟨r,hr,wr⟩ := z0.swap.hit
        exact False.elim (h ⟨r,hr,s r hr wr,wr⟩)
  have dis : Contrary B a b d p w := by
    rcases z0.law with k|⟨_,k|k⟩
    · exact False.elim (Bool.eq_false_iff.mp pw k.1)
    · exact False.elim (h ⟨i,hi,pi,(k.2 i hi).symm.trans pi⟩)
    · exact k.2.2
  have pj : B p j = false := Bool.eq_false_iff.mpr (fun h => Bool.eq_false_iff.mp (sep j hj h) vj)
  have wj : B w j = true := by cases h : B w j; exact False.elim (dis j hj (pj.trans h.symm)); rfl
  have wi : B w i = false := Bool.eq_false_iff.mpr (fun h => dis i hi (pi.trans h.symm))
  have vi := sep i hi pi
  have hi' := List.mem_cons_of_mem c hi
  have hj' := List.mem_cons_of_mem c hj
  cases vw : B v w
  · exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip z0.right.2.2)
      (g.flip (z0.swap.anti hj')) (g.flip z1.ft) (g.flip z0.far) (g.flip z0.ft)
      wj (g.flip vw) z0.swap.ft (g.flip pw) (g.flip vj) (z0.anti hj') (g.flip pj)
      e.2.2 (g.flip pv) (g.flip z0.left.2.2)
  · exact Wow199.Claw.chordless g.sym g.loop g.free (g.flip z0.right.2.2)
      (g.flip z1.ft) (g.flip z0.far) (g.flip z0.ft) (g.flip (z0.swap.anti hi'))
      (g.flip vw) z0.swap.ft (g.flip pw) wi e.2.2 (g.flip pv) vi
      (g.flip z0.left.2.2) (g.flip (z0.anti hi')) pi

theorem bridge (e : Entry B a b d v q) (hp : D p) (hv : D v) (hw : D w)
    (leaves : ∀ i ∈ [a,b,d], D i) : RestrictedReach B D p v := by
  have g := z0.ground
  cases pv : B p v
  case true => exact .step (.refl _ hp) hv pv
  by_cases joint : ∃ i ∈ [a,b,d], B p i = true ∧ B v i = true
  · obtain ⟨i,hi,pi,vi⟩ := joint
    exact .step (.step (.refl _ hp) (leaves i hi) pi) hv (g.flip vi)
  have z1 : Duo B c a b d v q w t := ⟨g,z0.fork,e,z0.right,z0.diff⟩
  obtain ⟨i,hi,pi,wi⟩ := z0.crossing e pv
    (fun i hi pi => Bool.eq_false_iff.mpr (fun vi => joint ⟨i,hi,pi,vi⟩))
  obtain ⟨j,hj,vj,wj⟩ := z1.crossing z0.left (g.flip pv)
    (fun i hi vi => Bool.eq_false_iff.mpr (fun pi => joint ⟨i,hi,pi,vi⟩))
  exact .step (.step (.step (.step (.refl _ hp) (leaves i hi) pi)
    hw (g.flip wi)) (leaves j hj) wj) hv (g.flip vj)

#print axioms bridge
end Duo
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000

variable {D K : V → Prop} {L : List V}


def Retains (B : V → V → Bool) (a b d : V) (K : V → Prop) :=
  (∀ x, ¬ Quiet B a b d x → K x) ∧
  (∀ x, Quiet B a b d x → ∃ y, Section B a b d x y ∧ K y)

def Live (K : V → Prop) (L : List V) (x : V) := K x ∧ x ∉ L

structure Trim (B : V → V → Bool) (c a b d r s : V) (K : V → Prop) (L : List V) : Prop where
  g : Ground B
  f : Frame B c a b d r s
  reg : ∀ v, Quiet B a b d v → Regular B a b d v
  keep : Retains B a b d K
  size : L.length ≤ 2

namespace Trim
variable (m : Trim B c a b d r s K L)
include m

theorem threeOut (iL : i ∈ L) (jL : j ∈ L) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    k ∉ L := by
  intro kl
  have nd : [i,j,k].Nodup := by simp [ij,ik,jk]
  have sub : [i,j,k] ⊆ L := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  exact Nat.not_le_of_gt (show L.length < [i,j,k].length from Nat.lt_succ_of_le m.size)
    (nd.length_le_of_subset sub)

theorem atPoint (h : Quiet B a b d q) (e : Port B a b d q p) :
    Entry B a b d p q := by
  have pq := (m.reg q h).2 p e q (.refl _ h)
  obtain ⟨_,_,z⟩ := e
  exact ⟨h,z.2.1,pq⟩

theorem visible (e : Entry B a b d p q) : ¬ Quiet B a b d p := by
  intro hp
  rcases e.2.1 with h|h|h
  · exact Bool.eq_false_iff.mp hp.1.2 (m.g.flip h)
  · exact Bool.eq_false_iff.mp hp.2.1.2 (m.g.flip h)
  · exact Bool.eq_false_iff.mp hp.2.2.2 (m.g.flip h)

theorem survivor (h : Quiet B a b d q) : ∃ p, Entry B a b d p q ∧ Live K L p := by
  obtain ⟨i,j,k,a1,a2,a3,n1,n2,n3⟩ := m.f.three q h
  have make (w) (hw : Port B a b d q w) (n : w ∉ L) : Entry B a b d w q ∧ Live K L w :=
    ⟨m.atPoint h hw,m.keep.1 w (m.visible (m.atPoint h hw)),n⟩
  by_cases u : i ∈ L
  · by_cases v : j ∈ L
    · exact ⟨k,make k a3 (m.threeOut u v n1 n2 n3)⟩
    · exact ⟨j,make j a2 v⟩
  · exact ⟨i,make i a1 u⟩

theorem foreign (e : Entry B a b d p q) : ∃ w t, Duo B c a b d p q w t ∧ Live K L w := by
  have alt : ∃ t, Quiet B a b d t ∧ ¬ Section B a b d q t := by
    by_cases h : Section B a b d q r
    · exact ⟨s,m.f.second,fun z => m.f.diff (restricted_trans (restricted_rev m.g.sym h) z)⟩
    · exact ⟨r,m.f.first,h⟩
  obtain ⟨t,u,qt⟩ := alt
  obtain ⟨w,k,hw⟩ := m.survivor u
  exact ⟨w,t,⟨m.g,m.f.fork,e,k,qt⟩,hw⟩

theorem blade (hi : i ∈ [a,b,d]) : ¬ Quiet B a b d i := by
  intro h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h'|h'|h'
  · exact h.1.1 h'.symm
  · exact h.2.1.1 h'.symm
  · exact h.2.2.1 h'.symm

theorem core : ¬ Quiet B a b d c :=
  fun u => Bool.eq_false_iff.mp u.1.2 (m.g.flip m.f.fork.ca)

theorem near (e : Entry B a b d p q) (hp : Live K L p)
    (hx : Quiet B a b d x) (xL : x ∈ L) (hc : Live K L c) :
    RestrictedReach B (Live K L) p c := by
  obtain ⟨w,t,z,_⟩ := m.foreign e
  cases pc : B p c
  case true => exact .step (.refl _ hp) hc pc
  have help {i j} (hi : i ∈ [a,b,d]) (hj : j ∈ [a,b,d]) (ij : i ≠ j)
      (pi : B p i = true) (pj : B p j = true) : RestrictedReach B (Live K L) p c := by
    by_cases h : i ∈ L
    · have xi : x ≠ i := fun eq => m.blade hi (eq ▸ hx)
      have xj : x ≠ j := fun eq => m.blade hj (eq ▸ hx)
      have hj' : Live K L j := ⟨m.keep.1 j (m.blade hj),m.threeOut xL h xi xj ij⟩
      exact .step (.step (.refl _ hp) hj' pj) hc (m.g.flip (z.spoke hj))
    · have hi' : Live K L i := ⟨m.keep.1 i (m.blade hi),h⟩
      exact .step (.step (.refl _ hp) hi' pi) hc (m.g.flip (z.spoke hi))
  rcases z.two pc with h|h|h
  · exact help (by simp) (by simp) m.f.fork.ab.1 h.1 h.2
  · exact help (by simp) (by simp) m.f.fork.bd.1 h.1 h.2
  · exact help (by simp) (by simp) m.f.fork.ad.1.symm h.1 h.2

#print axioms near
end Trim
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000

variable {D K : V → Prop} {L : List V}

namespace Trim
variable (m : Trim B c a b d r s K L)
include m

theorem joined (e : Entry B a b d p q) (f : Entry B a b d v q)
    (hp : Live K L p) (hv : Live K L v) : RestrictedReach B (Live K L) p v := by
  obtain ⟨x,qx,hx⟩ := m.keep.2 q e.1
  by_cases xL : x ∈ L
  · have u := qx.right_mem
    by_cases h : c ∈ L
    · obtain ⟨w,t,z,hw⟩ := m.foreign e
      refine z.bridge f hp hv hw ?_
      intro i hi
      have xi : x ≠ i := fun eq => m.blade hi (eq ▸ u)
      have xc : x ≠ c := fun eq => m.core (eq ▸ u)
      have ci : c ≠ i := by
        intro eq
        have k := z.spoke hi
        rw [eq,m.g.loop] at k
        contradiction
      exact ⟨m.keep.1 i (m.blade hi),m.threeOut xL h xc xi ci⟩
    · have hc : Live K L c := ⟨m.keep.1 c m.core,h⟩
      exact restricted_trans (m.near e hp u xL hc) (restricted_rev m.g.sym (m.near f hv u xL hc))
  · have toX (i) (t : Entry B a b d i q) : B i x = true :=
      (m.reg q e.1).2 i ⟨q,.refl _ e.1,t⟩ x qx
    exact .step (.step (.refl _ hp) ⟨hx,xL⟩ (toX _ e)) hv (m.g.flip (toX _ f))

theorem incoming (u : Quiet B a b d q) (h : ¬ Quiet B a b d p) (pq : B p q = true) :
    Entry B a b d p q := by
  refine ⟨u,?_,pq⟩
  have ne {w} (hw : Apart B w q) : w ≠ p := fun e => Bool.eq_false_iff.mp hw.2 (e.symm ▸ pq)
  apply Classical.byContradiction
  intro n
  simp only [Hits,not_or] at n
  exact h ⟨⟨ne u.1,m.g.flip (Bool.eq_false_iff.mpr n.1)⟩,
    ⟨ne u.2.1,m.g.flip (Bool.eq_false_iff.mpr n.2.1)⟩,
    ⟨ne u.2.2,m.g.flip (Bool.eq_false_iff.mpr n.2.2)⟩⟩

theorem linked (hx : Live K L x) (hy : Live K L y) :
    RestrictedReach B (Live K L) x y := by
  let openTo := fun y => RestrictedReach B (Live K L) x y
  let color := fun i => (¬ Quiet B a b d i → openTo i) ∧
    (∀ p, Entry B a b d p i → Live K L p → openTo p)
  have reach := m.g.conn L m.size x y hx.2 hy.2
  have step : color y := by
    clear hy
    induction reach with
    | refl =>
      exact ⟨fun _ => .refl _ hx,fun p e hp => .step (.refl _ hx) hp (m.g.flip e.2.2)⟩
    | @step i j path h ij ih =>
      constructor
      · intro nj
        have live : Live K L j := ⟨m.keep.1 j nj,h⟩
        by_cases u : Quiet B a b d i
        · exact ih.2 j (m.incoming u nj (m.g.flip ij)) live
        · exact .step (ih.1 u) live ij
      · intro p e hp
        by_cases u : Quiet B a b d i
        · exact ih.2 p (m.atPoint u ⟨j,.step (.refl _ u) e.1 ij,e⟩) hp
        · have live : Live K L i := ⟨m.keep.1 i u,path.right_mem⟩
          exact restricted_trans (ih.1 u) (m.joined (m.incoming e.1 u ij) e live hp)
  by_cases u : Quiet B a b d y
  · obtain ⟨p,e,hp⟩ := m.survivor u
    exact .step (step.2 p e hp) hy e.2.2
  · exact step.1 u

#print axioms linked
end Trim

def Robust (B : V → V → Bool) (a b d : V) :=
  ∀ K, Retains B a b d K → ∀ L : List V, L.length ≤ 2 →
    ∀ x y, Live K L x → Live K L y → RestrictedReach B (Live K L) x y

theorem robust (g : Ground B) (f : Frame B c a b d r s)
    (reg : ∀ v, Quiet B a b d v → Regular B a b d v) : Robust B a b d :=
  fun _ keep _ size _ _ hx hy =>
    (show Trim _ _ _ _ _ _ _ _ _ from ⟨g,f,reg,keep,size⟩).linked hx hy

#print axioms robust
end Wow199.Isle

namespace Wow199.Isle
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r s t z i j k v w x y : V}
set_option maxHeartbeats 1800000

variable {D K : V → Prop} {L : List V}


def Selection (B : V → V → Bool) (a b d : V) (K : V → Prop) :=
  Retains B a b d K ∧ (∀ x y, Section B a b d x y → K x → K y → x = y)

def Tour (B : V → V → Bool) (K : V → Prop) :=
  ∃ l, VertexPath (Bedge B) l ∧ ∀ x, K x → x ∈ l

theorem addAfter {E : V → V → Prop} {l r : List V}
    (chain : Chain E (l ++ x :: r)) (xy : E x y)
    (next : ∀ z ∈ r, E x z → E y z) : Chain E (l ++ x :: y :: r) := by
  induction l with
  | nil =>
    cases r with
    | nil => exact .cons xy (.one _)
    | cons z r =>
      cases chain with
      | cons h rest => exact .cons xy (.cons (next z (by simp) h) rest)
  | cons z l ih =>
    cases l with
    | nil => cases chain with | cons h rest => exact .cons h (ih rest)
    | cons w l => cases chain with | cons h rest => exact .cons h (ih rest)

theorem insertTwin {E : V → V → Prop} {l : List V}
    (path : VertexPath E l) (hx : x ∈ l) (hy : y ∉ l) (xy : E x y)
    (next : ∀ z ∈ l, E x z → E y z) :
    ∃ m, VertexPath E m ∧ l ⊆ m ∧ y ∈ m := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
  have nd := List.nodup_append.mp path.1
  simp only [List.mem_append,List.mem_cons,not_or] at hy
  refine ⟨a ++ x :: y :: b,⟨List.nodup_append.mpr ⟨nd.1,?_,?_⟩,
    addAfter path.2 xy (fun z h => next z (by simp [h]))⟩,?_,by simp⟩
  · obtain ⟨n,f⟩ := List.nodup_cons.mp nd.2.1
    exact List.nodup_cons.mpr ⟨by simp [n,Ne.symm hy.2.1],List.nodup_cons.mpr ⟨hy.2.2,f⟩⟩
  · intro i hi j hj
    rcases List.mem_cons.mp hj with h|h
    · exact nd.2.2 i hi j (List.mem_cons.mpr (.inl h))
    rcases List.mem_cons.mp h with h|h
    · exact fun e => hy.1 ((e.trans h) ▸ hi)
    · exact nd.2.2 i hi j (List.mem_cons.mpr (.inr h))
  · intro z hz
    simp only [List.mem_append,List.mem_cons] at hz ⊢
    rcases hz with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

namespace Ground
variable (g : Ground B)
include g

theorem select (a b d : V) : ∃ K, Selection B a b d K := by
  classical
  let pick : ∀ P : V → Prop, (∃ x, P x) → V := fun _ h => Classical.choose h
  have good (P : V → Prop) (h : ∃ x, P x) : P (pick P h) := Classical.choose_spec h
  let K := fun x => ∀ h : Quiet B a b d x,
    x = pick (Section B a b d x) ⟨x,.refl _ h⟩
  have same {i j} (e : Section B a b d i j)
      (h : ∃ x, Section B a b d i x) (k : ∃ x, Section B a b d j x) :
      pick (Section B a b d i) h = pick (Section B a b d j) k := by
    have eq : Section B a b d i = Section B a b d j := by
      funext z
      exact propext ⟨restricted_trans (restricted_rev g.sym e),restricted_trans e⟩
    exact (show ∀ (P Q : V → Prop) (m : ∃ x, P x) (n : ∃ x, Q x),
      P = Q → pick P m = pick Q n from fun _ _ _ _ k => by cases k; rfl) _ _ _ _ eq
  refine ⟨K,⟨fun x n h => False.elim (n h),?_⟩,?_⟩
  · intro x hx
    have e : ∃ y, Section B a b d x y := ⟨x,.refl _ hx⟩
    have m := good (Section B a b d x) e
    exact ⟨_,m,fun _ => same m _ _⟩
  · intro i j e ki kj
    exact (ki (restricted_left_mem e)).trans ((same e _ _).trans (kj e.right_mem).symm)

theorem twin (reg : ∀ v, Quiet B a b d v → Regular B a b d v)
    (h : Section B a b d x y) (xz : B x z = true) (ne : y ≠ z) : B y z = true := by
  have u := restricted_left_mem h
  by_cases hz : Quiet B a b d z
  · exact (reg x u).1 _ _ h (.step (.refl _ u) hz xz) ne
  have hit : Hits B a b d z := by
    have n {w} (hw : Apart B w x) : w ≠ z := fun e => Bool.eq_false_iff.mp hw.2 (e.symm ▸ g.flip xz)
    apply Classical.byContradiction
    intro k
    simp only [Hits,not_or] at k
    exact hz ⟨⟨n u.1,g.flip (Bool.eq_false_iff.mpr k.1)⟩,
      ⟨n u.2.1,g.flip (Bool.eq_false_iff.mpr k.2.1)⟩,
      ⟨n u.2.2,g.flip (Bool.eq_false_iff.mpr k.2.2)⟩⟩
  exact g.flip ((reg x u).2 z ⟨x,.refl _ u,u,hit,g.flip xz⟩ y h)

theorem extend (reg : ∀ v, Quiet B a b d v → Regular B a b d v)
    (keep : Retains B a b d K) (tour : Tour B K)
    (enum : List V) (all : ∀ x, x ∈ enum) : Tour B (fun _ => True) := by
  have cover (l : List V) : ∃ m, VertexPath (Bedge B) m ∧ (∀ x, K x → x ∈ m) ∧ l ⊆ m := by
    induction l with
    | nil =>
      obtain ⟨m,h,hm⟩ := tour
      exact ⟨m,h,hm,List.nil_subset _⟩
    | cons y l ih =>
      obtain ⟨m,h,hm,s⟩ := ih
      by_cases hy : y ∈ m
      · exact ⟨m,h,hm,List.cons_subset.mpr ⟨hy,s⟩⟩
      have u : Quiet B a b d y := Classical.byContradiction (fun n => hy (hm _ (keep.1 _ n)))
      obtain ⟨x,yx,kx⟩ := keep.2 y u
      have hx := hm x kx
      have ne : x ≠ y := fun e => hy (e ▸ hx)
      have xy : Bedge B x y := (reg y u).1 x y yx (.refl _ u) ne
      obtain ⟨n,hn,mn,yn⟩ := insertTwin h hx hy xy
        (fun z hz xz => g.twin reg (restricted_rev g.sym yx) xz (fun e => hy (e.symm ▸ hz)))
      exact ⟨n,hn,fun i hi => mn (hm i hi),List.cons_subset.mpr ⟨yn,fun i hi => mn (s hi)⟩⟩
  obtain ⟨m,h,_,s⟩ := cover enum
  exact ⟨m,h,fun x _ => s (all x)⟩

#print axioms select
#print axioms extend
end Ground
end Wow199.Isle
