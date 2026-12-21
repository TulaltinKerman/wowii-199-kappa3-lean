import WowResidual
namespace Wow199.Five
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.AvoidClaw
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000

theorem twigs (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {a b c d e f : V} 
    (hab : B a b = true) (hac : B a c = false) (had : B a d = false) (hae : B a e = false) (haf : B a f = false) (hbc : B b c = true) (hbd : B b d = true) (hbe : B b e = false) (hbf : B b f = false) (hcd : B c d = false) (hce : B c e = true) (hcf : B c f = false) (hde : B d e = false) (hdf : B d f = true) (hef : B e f = false) : False := by
  have hba := (sym b a).trans hab
  have hca := (sym c a).trans hac
  have hda := (sym d a).trans had
  have hea := (sym e a).trans hae
  have hfa := (sym f a).trans haf
  have hcb := (sym c b).trans hbc
  have hdb := (sym d b).trans hbd
  have heb := (sym e b).trans hbe
  have hfb := (sym f b).trans hbf
  have hdc := (sym d c).trans hcd
  have hec := (sym e c).trans hce
  have hfc := (sym f c).trans hcf
  have hed := (sym e d).trans hde
  have hfd := (sym f d).trans hdf
  have hfe := (sym f e).trans hef
  have ne {x y} (h : B x y = true) : x ≠ y := fun eq => by subst y; rw [loop] at h; contradiction
  have sep {x y z} (h : B x z = true) (g : B y z = false) : x ≠ y := by
    intro e; subst y; rw [g] at h; contradiction
  have nd : [a,b,c,d,e,f].Nodup := by simp [ne hab,(sep hce hae).symm,(sep hdf haf).symm,sep hab heb,sep hab hfb,ne hbc,ne hbd,sep hba hea,sep hba hfa,sep hce hde,ne hce,sep hcb hfb,sep hdb heb,ne hdf,sep hec hfc]
  let T := fun i : Nat => [a,b,c,d,e,f][i]?.getD a
  let w := [0,1,2,3,4,5]
  let mat := fun i j : Nat => ([2,13,18,34,4,8][i]?.getD 0 : Nat).testBit j
  have ok : Wow199.K14.treeOn mat w = true := by decide
  have no := free T w rfl nd
  have eq : ∀ i ∈ w, ∀ j ∈ w, B (T i) (T j) = mat i j := by
    intro i hi j hj
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [T,loop,hab,hba,hac,hca,had,hda,hae,hea,haf,hfa,hbc,hcb,hbd,hdb,hbe,heb,hbf,hfb,hcd,hdc,hce,hec,hcf,hfc,hde,hed,hdf,hfd,hef,hfe] <;> rfl
  rw [treeOn_congr _ mat w (by simp [w]) eq,ok] at no
  contradiction


def Apart (B : V → V → Bool) (a b : V) : Prop := a ≠ b ∧ B a b = false

def Four (B : V → V → Bool) (h u r s : V) :=
  Apart B h u ∧ Apart B h r ∧ Apart B h s ∧ Apart B u r ∧ Apart B u s ∧ Apart B r s

def Five (B : V → V → Bool) (h u v r s : V) :=
  Four B h u r s ∧ Apart B h v ∧ Apart B u v ∧ Apart B v r ∧ Apart B v s

def Thin (B : V → V → Bool) :=
  ∀ x h u v r s, B x h = true → B x u = true → B x v = true → Five B h u v r s → False

def Supports (B : V → V → Bool) (h u : V) := ∃ v r s, Five B h u v r s

structure Setup (B : V → V → Bool) : Prop where
  sym : ∀ x y, B x y = B y x
  loop : ∀ x, B x x = false
  free : SixTreeFree B
  thin : Thin B

namespace Setup
variable (d : Setup B)
include d

theorem rev (g : Apart B x y) : Apart B y x := ⟨g.1.symm,(d.sym _ _).trans g.2⟩

theorem avoid {h : V} (xh : B x h = true) (xu : B x u = true)
    (g : Five B h u v r t) : B x v = false :=
  Bool.eq_false_iff.mpr (fun xv => d.thin x h u v r t xh xu xv g)

theorem two {h : V} (xh : B x h = true) (xu : B x u = true) (xv : B x v = true)
    (hu : Apart B h u) (hv : Apart B h v) (uv : Apart B u v)
    (su : Supports B h u) :
    ∃ i j k, Five B h u k i j ∧ B x i = false ∧ B x j = false ∧ B v i = true ∧ B v j = true := by
  obtain ⟨i,j,k,⟨_,hj,hk,uj,uk,jk⟩,hi,ui,ij,ik⟩ := su
  have xi := d.avoid xh xu (show Five B h u i j k from ⟨⟨hu,hj,hk,uj,uk,jk⟩,hi,ui,ij,ik⟩)
  have xj := d.avoid xh xu (show Five B h u j i k from ⟨⟨hu,hi,hk,ui,uk,ik⟩,hj,uj,d.rev ij,jk⟩)
  have xk := d.avoid xh xu (show Five B h u k i j from ⟨⟨hu,hi,hj,ui,uj,ij⟩,hk,uk,d.rev ik,d.rev jk⟩)
  have miss {a} (xa : B x a = false) (va : B v a = false) : Apart B v a :=
    ⟨fun e => by rw [e,xa] at xv; contradiction,va⟩
  cases a : B v i <;> cases b : B v j <;> cases c : B v k
  all_goals first
    | exact ⟨i,j,k,⟨⟨hu,hi,hj,ui,uj,ij⟩,hk,uk,d.rev ik,d.rev jk⟩,xi,xj,a,b⟩
    | exact ⟨i,k,j,⟨⟨hu,hi,hk,ui,uk,ik⟩,hj,uj,d.rev ij,jk⟩,xi,xk,a,c⟩
    | exact ⟨j,k,i,⟨⟨hu,hj,hk,uj,uk,jk⟩,hi,ui,ij,ik⟩,xj,xk,b,c⟩
    | exact (d.thin x h u v i j xh xu xv ⟨⟨hu,hi,hj,ui,uj,ij⟩,hv,uv,miss xi a,miss xj b⟩).elim
    | exact (d.thin x h u v i k xh xu xv ⟨⟨hu,hi,hk,ui,uk,ik⟩,hv,uv,miss xi a,miss xk c⟩).elim
    | exact (d.thin x h u v j k xh xu xv ⟨⟨hu,hj,hk,uj,uk,jk⟩,hv,uv,miss xj b,miss xk c⟩).elim

theorem supportedJoin {h : V} (xh : B x h = true) (xu : B x u = true) (xv : B x v = true)
    (hu : Apart B h u) (hv : Apart B h v) (ne : u ≠ v)
    (su : Supports B h u) (sv : Supports B h v) : B u v = true := by
  cases uv : B u v
  · exfalso
    obtain ⟨i,j,q,⟨⟨_,hi,hj,ui,uj,ij⟩,hq,uq,qi,qj⟩,xi,xj,vi,vj⟩ := d.two xh xu xv hu hv ⟨ne,uv⟩ su
    obtain ⟨l,k,_,⟨⟨_,hl,hk,vl,vk,lk⟩,_⟩,xl,xk,ul,uk⟩ := d.two xh xv xu hv hu (d.rev ⟨ne,uv⟩) sv
    have edge {a b} (ha : Apart B h a) (xa : B x a = false) (ua : B u a = true)
        (va : Apart B v a) (hb : Apart B h b) (xb : B x b = false)
        (ub : Apart B u b) (vb : B v b = true) : B a b = true := by
      cases e : B a b
      · exact (twigs d.sym d.loop d.free ((d.sym _ _).trans xh) hu.2 hv.2 ha.2 hb.2
          xu xv xa xb uv ua ub.2 va.2 vb e).elim
      · rfl
    have li := edge hl xl ul vl hi xi ui vi
    have lj := edge hl xl ul vl hj xj uj vj
    exact d.thin l u i j h q ((d.sym _ _).trans ul) li lj
      ⟨⟨ui,d.rev hu,uq,d.rev hi,d.rev qi,hq⟩,uj,ij,d.rev hj,d.rev qj⟩
  · rfl
end Setup
end Wow199.Five

namespace Wow199.Five
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.AvoidClaw
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000

structure Plane (B : V → V → Bool) (H : V → Prop) extends Setup B where
  conn : ∀ x y, H x → H y → RestrictedReach B H x y

def Many (B : V → V → Bool) (H : V → Prop) (p : List V) :=
  ∀ x : V, ∃ y z, y ∈ p ∧ z ∈ p ∧ Touch B H y ∧ Touch B H z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

def Follows (p : List V) (x u : V) := ∃ l r, p = l++x::u::r

theorem manySub {l : List V} (h : Many B H p) (e : p ⊆ l) : Many B H l := by
  intro x
  obtain ⟨y,z,i,j,g⟩ := h x
  exact ⟨y,z,e i,e j,g⟩

theorem ord (mx : x ∈ p) (my : y ∈ p) (ne : x ≠ y) :
    (∃ a m c, p = a++x::(m++y::c)) ∨ (∃ a m c, p = a++y::(m++x::c)) := by
  obtain ⟨a,b,e⟩ := List.append_of_mem mx
  rw [e] at my
  rcases List.mem_append.mp my with f|g
  · obtain ⟨i,j,f⟩ := List.append_of_mem f
    exact .inr ⟨i,j,b,by simp [e,f]⟩
  rcases List.mem_cons.mp g with g|g
  · exact False.elim (ne g.symm)
  obtain ⟨i,j,g⟩ := List.append_of_mem g
  exact .inl ⟨a,i,j,by simp [e,g]⟩

theorem followTail (nd : p.Nodup) (eq : p = a++x::m) (f : Follows p x u) : ∃ b, m = u::b := by
  obtain ⟨l,r,h⟩ := f
  have j : a.length < p.length := by rw [eq]; simp
  have k : l.length < p.length := by rw [h]; simp
  have ij : a.length = l.length := nd.eq_of_getElem_eq j k (by
    have one : p[a.length] = x := by simp [eq]
    have two : p[l.length] = x := by simp [h]
    exact one.trans two.symm)
  exact ⟨r,(List.cons.inj (List.append_inj_right (eq.symm.trans h) ij)).2⟩

theorem followMem (f : Follows p x u) : x ∈ p := by obtain ⟨a,b,e⟩ := f; simp [e]
theorem afterMem (f : Follows p x u) : u ∈ p := by obtain ⟨a,b,e⟩ := f; simp [e]

namespace Plane
variable (d : Plane B H)
include d
theorem flip {x y : V} (e : Bedge B x y) : Bedge B y x := (d.sym y x).trans e


theorem rv (h : Apart B x y) : Apart B y x := d.toSetup.rev h

theorem excursion {x y : V} (maxi : Best B H p) (hx : Touch B H x) (hy : Touch B H y) :
    ∃ q, Chain (Bedge B) q ∧ q.Nodup ∧ q ≠ [] ∧ p.Disjoint q ∧
      ∃ u v, q.head? = some u ∧ q.getLast? = some v ∧ Bedge B x u ∧ Bedge B v y := by
  obtain ⟨u,hu,xu⟩ := hx
  obtain ⟨v,hv,yv⟩ := hy
  obtain ⟨q,hq,head,last,off⟩ := path_of_restricted (d.conn u v hu hv)
  exact ⟨q,hq.2,hq.1,by intro e; rw [e] at head; contradiction,
    fun _ hp hm => maxi.2 _ hp (off _ hm),u,v,head,last,xu,(d.sym _ _).trans yv⟩

theorem noJump {a b c : List V} {x y u v : V}
    (maxi : Best B H p) (hx : Touch B H x) (hy : Touch B H y)
    (per : (a++b++c).Perm p) (ca : Chain (Bedge B) a) (cb : Chain (Bedge B) b)
    (cc : Chain (Bedge B) c) (ea : a.getLast? = some x) (eb : b.getLast? = some y)
    (eu : b.head? = some u) (ev : c.head? = some v) : B u v = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨q,cq,nq,nz,dis,i,j,qi,qj,xi,jy⟩ := d.excursion maxi hx hy
  have t := follow (follow (follow ca cq ea qi xi) (chain_rev d.flip cb)
      (by simpa [List.getLast?_append,qj]) (by simpa using eb) jy) cc
      (by rw [List.getLast?_append,List.getLast?_reverse,eu]; rfl) ev (show Bedge B u v from e)
  have pp : (a++q++b.reverse++c).Perm (p++q) := by
    have k : (a++q++b.reverse++c).Perm (a++q++b++c) :=
      ((List.reverse_perm b).append_left _).append_right _
    refine k.trans (List.Perm.trans ?_ (per.append_right q))
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=q) (l₂:=b++c)).append_left a
  have nd := pp.nodup_iff.mpr (List.nodup_append.mpr ⟨maxi.1.1.1,nq,fun _ h _ g e => dis h (e.symm ▸ g)⟩)
  have bound := maxi.1.2 _ ⟨nd,t⟩
  rw [pp.length_eq,List.length_append] at bound
  have := List.length_pos_iff.mpr nz
  omega

theorem nonconsec {a b : List V} {x y : V}
    (maxi : Best B H p) (eq : p = a++x::y::b) (hx : Touch B H x) : ¬ Touch B H y := by
  intro hy
  obtain ⟨q,cq,nq,nz,dis,i,j,qi,qj,xi,jy⟩ := d.excursion maxi hx hy
  have e : p = (a++[x])++(y::b) := by simp [eq]
  have c := maxi.1.1.2
  rw [e] at c
  have t := follow (follow (leftChain c) cq (by simp) qi xi) (rightChain c)
    (by rw [List.getLast?_append,qj]; rfl) rfl jy
  have per : (a++[x]++q++(y::b)).Perm (p++q) := by
    rw [e]
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=q) (l₂:=y::b)).append_left (a++[x])
  have nd := per.nodup_iff.mpr (List.nodup_append.mpr ⟨maxi.1.1.1,nq,fun _ h _ g e => dis h (e.symm ▸ g)⟩)
  have bound := maxi.1.2 _ ⟨nd,t⟩
  rw [per.length_eq,List.length_append] at bound
  have := List.length_pos_iff.mpr nz
  omega



theorem noLast (ma : Best B H p) (eq : p = a++[x]) : ¬ Touch B H x := by
  rintro ⟨z,hz,xz⟩
  have g := endPath ma.1.1.2 (x:=z) (by
    intro w hw
    rw [eq] at hw
    have h : x=w := by simpa using hw
    subst w
    exact xz)
  have nd : (p++[z]).Nodup := List.nodup_append.mpr ⟨ma.1.1.1,by simp,by
    intro s hs t ht e
    have f : t=z := by simpa using ht
    exact ma.2 _ hs ((e.trans f).symm ▸ hz)⟩
  have n := ma.1.2 _ ⟨nd,g⟩
  simp at n



theorem tip (ma : Best B H p) (mx : x ∈ p) (hx : Touch B H x) : ∃ u, Follows p x u := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mx
  cases r with
  | nil => exact False.elim (d.noLast ma e hx)
  | cons u t => exact ⟨u,l,t,e⟩

theorem clear (ma : Best B H p) (hx : Touch B H x) (f : Follows p x u) :
    ¬ Touch B H u := by
  obtain ⟨l,r,e⟩ := f
  exact d.nonconsec ma e hx

theorem outside {h : V} (ma : Best B H p) (hh : H h) (m : u ∈ p)
    (nu : ¬ Touch B H u) : Apart B h u :=
  ⟨fun e => ma.2 u m (e ▸ hh),Bool.eq_false_iff.mpr (fun e => nu ⟨h,hh,d.flip e⟩)⟩

theorem later (ma : Best B H p) (hx : Touch B H x) (hy : Touch B H y)
    (f : Follows p x u) (g : Follows p y v) (e : p = a++x::(m++y::c)) :
    Apart B u v := by
  cases m with
  | nil => exact False.elim (d.nonconsec ma e hx hy)
  | cons i l =>
    obtain ⟨_,k⟩ := followTail ma.1.1.1 e f
    have iu : i=u := (List.cons.inj k).1
    subst i
    obtain ⟨b,k⟩ := followTail ma.1.1.1 (a:=a++[x,u]++l) (x:=y) (m:=c) (by simp [e]) g
    subst c
    have z : p = a++[x]++(u::l++[y])++(v::b) := by simp [e]
    have nd := ma.1.1.1
    have ch := ma.1.1.2
    rw [z] at nd ch
    exact ⟨(List.nodup_append.mp nd).2.2 u (by simp) v (by simp),
      d.noJump ma hx hy (List.Perm.of_eq z.symm) (leftChain (leftChain ch))
        (rightChain (leftChain ch)) (rightChain ch) (by simp) (by rw [List.getLast?_append]; rfl) rfl rfl⟩

theorem independentTips (ma : Best B H p) (hx : Touch B H x) (hy : Touch B H y)
    (ne : x ≠ y) (f : Follows p x u) (g : Follows p y v) : Apart B u v := by
  rcases ord (followMem f) (followMem g) ne with ⟨a,m,c,e⟩ | ⟨a,m,c,e⟩
  · exact d.later ma hx hy f g e
  · exact d.rv (d.later ma hy hx g f e)

end Plane
end Wow199.Five

namespace Wow199.Five
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.AvoidClaw
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000

namespace Plane
variable (d : Plane B H)
include d

theorem back (ma : Best B H p) : Best B H p.reverse :=
  transfer ma (List.reverse_perm p) (chain_rev d.flip ma.1.1.2)

theorem initial {s : V} (ma : Best B H p) (hs : p.head? = some s) : ¬ Touch B H s := by
  obtain ⟨l,g⟩ := List.getLast?_eq_some_iff.mp (show p.reverse.getLast? = some s by simpa using hs)
  exact d.noLast (d.back ma) g

theorem prefixGap {s : V} (ma : Best B H p) (hx : Touch B H x)
    (per : (a++c).Perm p) (ca : Chain (Bedge B) a) (cc : Chain (Bedge B) c)
    (ea : a.getLast? = some x) (es : a.head? = some s) (eu : c.head? = some u) :
    Apart B s u := by
  have sm := List.mem_of_head? es
  have um := List.mem_of_head? eu
  refine ⟨(List.nodup_append.mp (per.nodup_iff.mpr ma.1.1.1)).2.2 s sm u um,
    Bool.eq_false_iff.mpr ?_⟩
  intro su
  obtain ⟨z,hz,xz⟩ := hx
  have l := follow (Chain.one z) (chain_rev d.flip ca) rfl (by simpa using ea) (d.flip xz)
  have t := follow l cc (by rw [List.getLast?_append,List.getLast?_reverse,es];rfl)
    eu (show Bedge B s u from su)
  have pm : ([z]++a.reverse++c).Perm (z::p) := by
    simpa using (((List.reverse_perm a).append_right c).trans per).cons z
  have nd := pm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => ma.2 z h hz,ma.1.1.1⟩)
  have bad := ma.1.2 _ ⟨nd,t⟩
  rw [pm.length_eq,List.length_cons] at bad
  omega

theorem start {s : V} (ma : Best B H p) (hs : p.head? = some s)
    (hx : Touch B H x) (f : Follows p x u) : Apart B s u := by
  obtain ⟨l,b,e⟩ := f
  have eq : p = (l++[x])++u::b := by simp [e]
  have ch := ma.1.1.2
  rw [eq] at ch
  exact d.prefixGap ma hx (List.Perm.of_eq eq.symm) (leftChain ch) (rightChain ch)
    (by simp) (by cases l <;> simpa [e] using hs) rfl

theorem reserve {h : V} (ma : Best B H p) (many : Many B H p) (hh : H h)
    (mx : x ∈ p) (mu : u ∈ p) (nu : ¬ Touch B H u)
    (startU : ∀ s, p.head? = some s → Apart B s u)
    (sep : ∀ y v, x ≠ y → Touch B H y → Follows p y v → Apart B u v) :
    Supports B h u := by
  obtain ⟨y,z,my,mz,hy,hz,xy,xz,yz⟩ := many x
  obtain ⟨v,f⟩ := d.tip ma my hy
  obtain ⟨w,g⟩ := d.tip ma mz hz
  have np : p ≠ [] := by intro e; simp [e] at mx
  let s := p.head np
  have hs : p.head? = some s := List.head?_eq_some_head np
  exact ⟨s,v,w,⟨d.outside ma hh mu nu,d.outside ma hh (afterMem f) (d.clear ma hy f),
    d.outside ma hh (afterMem g) (d.clear ma hz g),sep y v xy hy f,sep z w xz hz g,
    d.independentTips ma hy hz yz f g⟩,
    d.outside ma hh (List.head_mem np) (d.initial ma hs),d.rv (startU _ hs),
    d.start ma hs hy f,d.start ma hs hz g⟩

theorem supported {h : V} (ma : Best B H p) (many : Many B H p) (hh : H h)
    (hx : Touch B H x) (f : Follows p x u) : Supports B h u :=
  d.reserve ma many hh (followMem f) (afterMem f) (d.clear ma hx f)
    (fun _ hs => d.start ma hs hx f) (fun _ _ ne hy g => d.independentTips ma hx hy ne f g)

theorem manyRev (many : Many B H p) : Many B H p.reverse :=
  manySub many (fun _ h => List.mem_reverse.mpr h)

theorem skip {b : List V}
    (maxi : Best B H p) (many : Many B H p) (eq : p = a++x::u::b) (hx : Touch B H x) :
    Chain (Bedge B) (a++[u,x]) := by
  have ca := maxi.1.1.2
  rw [eq] at ca
  have xu := firstEdge (rightChain ca)
  have f : Follows p x u := ⟨a,b,eq⟩
  apply chain_join (leftChain ca) (Chain.cons (d.flip xu) (.one _))
  intro w t h e
  have ut : u = t := Option.some.inj e
  subst t
  have wx := lastEdge ca h
  obtain ⟨l,el⟩ := List.getLast?_eq_some_iff.mp h
  have pw : p = l++w::x::u::b := by simp [eq,el]
  have fw : Follows p.reverse x w := ⟨b.reverse++[u],l.reverse,by simp [pw]⟩
  have ne : w ≠ u := by
    have np := maxi.1.1.1
    rw [pw] at np
    exact fun e => (List.nodup_cons.mp (List.nodup_append.mp np).2.1).1 (by simp [e])
  obtain ⟨z,hz,xz⟩ := hx
  have hx : Touch B H x := ⟨z,hz,xz⟩
  exact d.toSetup.supportedJoin xz (d.flip wx) xu
    (d.outside (d.back maxi) hz (afterMem fw) (d.clear (d.back maxi) hx fw))
    (d.outside maxi hz (afterMem f) (d.clear maxi hx f)) ne
    (d.supported (d.back maxi) (d.manyRev many) hz hx fw) (d.supported maxi many hz hx f)

end Plane
end Wow199.Five

namespace Wow199.Five
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.AvoidClaw
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000

namespace Plane
variable (d : Plane B H)
include d

theorem across (hy : Touch B H y) (my : B y v = true)
    (hr : ¬ Touch B H r) (hv : ¬ Touch B H v) (nr : ¬ H r) (nv : ¬ H v)
    (rv : r ≠ v) (non : B r v = false)
    (sr : ∀ h, H h → Supports B h r) (sv : ∀ h, H h → Supports B h v) : B y r = false := by
  apply Bool.eq_false_iff.mpr
  intro yr
  obtain ⟨h,uH,yh⟩ := hy
  have e := d.toSetup.supportedJoin yh yr my
    ⟨fun e => nr (e ▸ uH),(d.sym h r).trans (Bool.eq_false_iff.mpr (fun g => hr ⟨h,uH,g⟩))⟩
    ⟨fun e => nv (e ▸ uH),(d.sym h v).trans (Bool.eq_false_iff.mpr (fun g => hv ⟨h,uH,g⟩))⟩
    rv (sr h uH) (sv h uH)
  rw [non] at e
  contradiction

theorem noSecond (ma : Best B H p) (many : Many B H p) (eq : p = a++x::u::y::c) (hx : Touch B H x) :
    ¬ Touch B H y := by
  intro hy
  cases c with
  | nil => exact d.noLast ma (a:=a++[x,u]) (by simp [eq]) hy
  | cons v t =>
    have c := ma.1.1.2
    have e : p = a++[x]++[u,y]++(v::t) := by simp [eq]
    rw [e] at c
    have no := d.noJump ma hx hy (List.Perm.of_eq e.symm)
      (leftChain (leftChain c)) (rightChain (leftChain c)) (rightChain c)
      (by simp) rfl rfl rfl
    have ca := ma.1.1.2
    rw [eq] at ca
    have yz := firstEdge (rightChain (b:=y::v::t) (a:=a++[x,u]) (by simpa using ca))
    have uy := firstEdge (rightChain (b:=u::y::v::t) (a:=a++[x]) (by simpa using ca))
    have nu := d.nonconsec ma eq hx
    have nv := d.nonconsec ma (a:=a++[x,u]) (b:=t) (y:=v) (by simp [eq]) hy
    have nd := ma.1.1.1
    rw [eq] at nd
    have uv : u ≠ v := by
      have f := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).2).1
      exact fun e => f (by simp [e])
    exact Bool.eq_false_iff.mp (d.across hy yz nu nv
      (ma.2 u (by simp [eq])) (ma.2 v (by simp [eq])) uv no
      (fun _ h => d.supported ma many h hx ⟨a,y::v::t,eq⟩)
      (fun _ h => d.supported ma many h hy ⟨a++[x,u],t,by simp [eq]⟩)) (d.flip uy)



theorem shiftSeparate (ma : Best B H p) (many : Many B H p)
    (eq : p = a++x::u::r::c) (hx : Touch B H x)
    (xy : x ≠ y) (hy : Touch B H y) (f : Follows p y v) : Apart B r v := by
  have my := followMem f
  rw [eq] at my
  have ca := d.skip ma many eq hx
  have pm : (a++[u,x]++(r::c)).Perm p := by
    rw [eq,List.append_assoc]
    exact (List.Perm.swap _ _ _).append_left _
  have nd := pm.nodup_iff.mpr ma.1.1.1
  have ch := ma.1.1.2
  rw [show p = a++[x,u]++(r::c) by simp [eq]] at ch
  have cc := rightChain ch
  rcases List.mem_append.mp my with l|g
  · obtain ⟨s,q,e⟩ := List.append_of_mem l
    cases q with
    | nil =>
      have py : p = s++y::x::u::r::c := by simp [eq,e]
      exact (d.nonconsec ma py hy hx).elim
    | cons z m =>
      have py : p = s++y::z::(m++x::u::r::c) := by simp [eq,e]
      obtain ⟨_,h⟩ := followTail ma.1.1.1 py f
      have zv : z = v := (List.cons.inj h).1
      subst z
      have ea : a++[u,x] = (s++[y])++(v::m++[u,x]) := by simp [e]
      rw [ea] at pm ca nd
      exact d.rv ⟨(List.nodup_append.mp nd).2.2 v (by simp) r (by simp),
        d.noJump ma hy hx pm (leftChain ca) (rightChain ca) cc
          (by simp) (by rw [List.getLast?_append];rfl) rfl rfl⟩
  simp only [List.mem_cons] at g
  rcases g with e|e|e|g
  · exact (xy e.symm).elim
  · subst y; exact (d.nonconsec ma eq hx hy).elim
  · subst y; exact (d.noSecond ma many eq hx hy).elim
  obtain ⟨s,q,e⟩ := List.append_of_mem g
  have py : p = (a++[x,u,r]++s)++y::q := by simp [eq,e]
  obtain ⟨b,h⟩ := followTail ma.1.1.1 py f
  have ec : r::c = (r::s++[y])++v::b := by simp [e,h]
  rw [ec,←List.append_assoc] at pm nd
  rw [ec] at cc
  exact ⟨(List.nodup_append.mp nd).2.2 r (by simp) v (by simp),
    d.noJump ma hx hy pm ca (leftChain cc) (rightChain cc)
      (by simp) (by rw [List.getLast?_append];rfl) rfl rfl⟩

theorem shiftSupport (ma : Best B H p) (many : Many B H p)
    (eq : p = a++x::u::r::c) (hx : Touch B H x) :
    ∀ h, H h → Supports B h r := by
  intro h hh
  refine d.reserve ma many hh (show x ∈ p by simp [eq]) (by simp [eq])
    (d.noSecond ma many eq hx) ?_ (fun _ _ ne hy f => d.shiftSeparate ma many eq hx ne hy f)
  intro s hs
  have pm : (a++[u,x]++(r::c)).Perm p := by
    rw [eq,List.append_assoc]
    exact (List.Perm.swap _ _ _).append_left _
  have ch := ma.1.1.2
  rw [show p = a++[x,u]++(r::c) by simp [eq]] at ch
  refine d.prefixGap ma hx pm (d.skip ma many eq hx) (rightChain ch) (by simp) ?_ rfl
  cases a with
  | nil => exact (d.initial ma (s:=x) (by simp [eq]) hx).elim
  | cons z => simpa [eq] using hs

end Plane
end Wow199.Five

namespace Wow199.Five
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.AvoidClaw
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000

namespace Plane
variable (d : Plane B H)
include d

theorem absent (ne : ¬ Touch B H x) (h : H u) : B x u = false :=
  Bool.eq_false_iff.mpr (fun e => ne ⟨u,h,e⟩)

theorem swapBest {a b : List V} {x u r : V}
    (maxi : Best B H p) (many : Many B H p) (eq : p = a++x::u::r::b) (hx : Touch B H x)
    (h : B x r = true) : Best B H (a++u::x::r::b) := by
  refine transfer maxi (by rw [eq]; exact (List.Perm.swap _ _ _).append_left _) ?_
  have c := maxi.1.1.2
  rw [show p = (a++[x,u])++r::b by simp [eq]] at c
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    follow (d.skip maxi many eq hx) (rightChain c) (by simp) rfl (show Bedge B x r from h)


theorem jumps (ma : Best B H p) (many : Many B H p)
    (eq : p = a++x::u::(r::m++y::v::t::c)) (hx : Touch B H x) (hy : Touch B H y) :
    B u v = false ∧ B r v = false ∧ B u t = false ∧ B r t = false := by
  have l := d.skip ma many eq hx
  have permX : (a++[u,x]++(r::m++y::v::t::c)).Perm p := by
    rw [eq,List.append_assoc]; exact (List.Perm.swap _ _ _).append_left _
  have permY : (a++x::u::(r::m++v::y::t::c)).Perm p := by
    rw [eq]; exact (((List.Perm.swap _ _ _).append_left (r::m)).cons u |>.cons x).append_left _
  have permXY : (a++[u,x]++(r::m++v::y::t::c)).Perm p := by
    rw [List.append_assoc]
    exact ((List.Perm.swap _ _ _).append_left _).trans permY
  have orig := ma.1.1.2
  have eo : p = a++[x]++(u::r::m++[y])++(v::t::c) := by simp [eq]
  rw [eo] at orig
  have a0 := leftChain (leftChain orig)
  have m0 := rightChain (leftChain orig)
  have c0 := rightChain orig
  have m1 := rightChain (a:=[u]) (b:=r::m++[y]) m0
  have c1 := rightChain (a:=[v]) (b:=t::c) c0
  have m2 := d.skip ma many (a:=a++[x]++(u::r::m)) (b:=t::c) (u:=v) (by simp [eq]) hy
  rw [List.append_assoc (a++[x])] at m2
  have m3 := rightChain m2
  have m4 := rightChain (a:=[u]) (b:=r::m++[v,y]) m3
  refine ⟨d.noJump ma hx hy (List.Perm.of_eq eo.symm) a0 m0 c0 (by simp) (by rw [List.getLast?_append]; rfl) rfl rfl,
    d.noJump ma hx hy ?_ l m1 c0 (by simp) (by rw [List.getLast?_append]; rfl) rfl rfl,
    d.noJump ma hx hy ?_ a0 m3 c1 (by simp) (by rw [List.getLast?_append]; rfl) rfl rfl,
    d.noJump ma hx hy ?_ l m4 c1 (by simp) (by rw [List.getLast?_append]; rfl) rfl rfl⟩
  · simpa using permX
  · simpa using permY
  · simpa using permXY

theorem blocked (hx : Touch B H x) (hy : Touch B H y)
    (nu : ¬ Touch B H u) (nr : ¬ Touch B H r) (nv : ¬ Touch B H v)
    (xu : B x u = true) (ur : B u r = true) (yv : B y v = true) (vt : B v t = true)
    (xr : B x r = false) (yt : B y t = false)
    (xv : B x v = false) (xt : B x t = false) (yu : B y u = false) (yr : B y r = false)
    (uv : B u v = false) (ut : B u t = false) (rv : B r v = false) (rt : B r t = false) : False := by
  have ru := (d.sym _ _).trans ur
  have rx := (d.sym _ _).trans xr
  have ux := (d.sym _ _).trans xu
  have ry := (d.sym _ _).trans yr
  have uy := (d.sym _ _).trans yu
  cases xy : B x y
  case true =>
    exact Wow199.Claw.chordless d.sym d.loop d.free ru rx ry rv rt ux uy uv ut xy xv xt yv yt vt
  obtain ⟨i,hi,xi⟩ := hx
  obtain ⟨j,hj,yj⟩ := hy
  have spread (k : V) (hk : RestrictedReach B H i k) :
      B x k = true ∨ ∃ z, H z ∧ B x z = true ∧ B z k = true := by
    induction hk with
    | refl => exact .inl xi
    | @step a b h ha e ih =>
      cases xb : B x b
      · right
        cases xa : B x a
        · rcases ih with g | ⟨z,hz,xz,za⟩
          · rw [xa] at g; contradiction
          cases zb : B z b
          · exact False.elim (Wow199.Claw.chordless d.sym d.loop d.free ru rx
              (d.absent nr hz) (d.absent nr h.right_mem) (d.absent nr ha)
              ux (d.absent nu hz) (d.absent nu h.right_mem) (d.absent nu ha)
              xz xa xb za zb e)
          · exact ⟨z,hz,xz,zb⟩
        · exact ⟨a,h.right_mem,xa,e⟩
      · exact .inl rfl
  have separate (k) (hk : H k) (xk : B x k = true) : B k y = false := by
    apply Bool.eq_false_iff.mpr
    intro ky
    exact Wow199.Claw.chordless d.sym d.loop d.free ru rx (d.absent nr hk) ry rv
      ux (d.absent nu hk) uy uv xk xy xv ky ((d.sym _ _).trans (d.absent nv hk)) yv
  cases xj : B x j
  · rcases spread j (d.conn _ _ hi hj) with g | ⟨k,hk,xk,kj⟩
    · rw [xj] at g; contradiction
    exact Wow199.Claw.chordless d.sym d.loop d.free ru rx (d.absent nr hk)
      (d.absent nr hj) ry ux (d.absent nu hk) (d.absent nu hj) uy
      xk xj xy kj (separate _ hk xk) ((d.sym _ _).trans yj)
  · exact Bool.eq_false_iff.mp (separate j hj xj) (d.flip yj)

theorem terminal (ma : Best B H p) (many : Many B H p) (eq : p = a++[x,u]) (hx : Touch B H x) : False := by
  have best := transfer ma (l:=a++[u,x])
    (by rw [eq]; exact (List.Perm.swap _ _ _).append_left _) (d.skip ma many eq hx)
  exact d.noLast best (a:=a++[u]) (by simp) hx

theorem position (ma : Best B H p) (many : Many B H p)
    (eq : p = a++x::u::(r::m++y::v::t::c)) (hx : Touch B H x) (hy : Touch B H y)
    (xr : B x r = false) (yt : B y t = false) : False := by
  obtain ⟨uv,rv,ut,rt⟩ := d.jumps ma many eq hx hy
  have nu := d.nonconsec ma eq hx
  have nr := d.noSecond ma many (a:=a) (u:=u) (y:=r) (c:=m++y::v::t::c) eq hx
  have ey : p = (a++[x,u,r]++m)++y::v::t::c := by simp [eq]
  have nv := d.nonconsec ma ey hy
  have nt := d.noSecond ma many ey hy
  have props := ma.1.1.2
  have xu := firstEdge (rightChain (a:=a) (b:=x::u::(r::m++y::v::t::c)) (eq ▸ props))
  have ur := firstEdge (rightChain (a:=a++[x]) (b:=u::r::(m++y::v::t::c)) (by simpa [eq] using props))
  have yv := firstEdge (rightChain (a:=a++[x,u,r]++m) (b:=y::v::t::c) (ey ▸ props))
  have vt := firstEdge (rightChain (a:=a++[x,u,r]++m++[y]) (b:=v::t::c) (by simpa [eq] using props))
  have up := ma.2 u (by simp [eq])
  have rp := ma.2 r (by simp [eq])
  have vp := ma.2 v (by simp [eq])
  have tp := ma.2 t (by simp [eq])
  have sep (i j) (hi : i ∈ [u,r]) (hj : j ∈ [v,t]) : i ≠ j := by
    have sn : p = (a++[x]++[u,r])++(m++y::v::t::c) := by simp [eq]
    have e := ma.1.1.1
    rw [sn] at e
    exact (List.nodup_append.mp e).2.2 i (List.mem_append_right _ hi)
      j (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left c hj)))
  have su : ∀ h, H h → Supports B h u := fun _ g => d.supported ma many g hx ⟨a,_,eq⟩
  have sv : ∀ h, H h → Supports B h v := fun _ g => d.supported ma many g hy ⟨_,_,ey⟩
  have sr := d.shiftSupport ma many (a:=a) (u:=u) (r:=r) (c:=m++y::v::t::c) eq hx
  have st := d.shiftSupport ma many ey hy
  exact d.blocked hx hy nu nr nv xu ur yv vt xr yt
    (d.across hx xu nv nu vp up (sep _ _ (by simp) (by simp)).symm ((d.sym _ _).trans uv) sv su)
    (d.across hx xu nt nu tp up (sep _ _ (by simp) (by simp)).symm ((d.sym _ _).trans ut) st su)
    (d.across hy yv nu nv up vp (sep _ _ (by simp) (by simp)) uv su sv)
    (d.across hy yv nr nv rp vp (sep _ _ (by simp) (by simp)) rv sr sv)
    uv ut rv rt


end Plane
end Wow199.Five

namespace Wow199.Five
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.AvoidClaw
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000

namespace Plane
variable (d : Plane B H)
include d

theorem impossible (ma : Best B H p) (many : Many B H p) (e : p = a++x::(m++y::c))
    (hx : Touch B H x) (hy : Touch B H y) : False := by
  suffices aux : ∀ n : Nat, ∀ A M C : List V, M.length+2*C.length = n →
      Best B H (A++x::(M++y::C)) → Many B H (A++x::(M++y::C)) → False by
    exact aux _ a m c rfl (e ▸ ma) (e ▸ many)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A M C size opt numerous
    cases M with
    | nil => exact d.nonconsec opt (a:=A) (b:=C) rfl hx hy
    | cons u M =>
      cases M with
      | nil => exact d.noSecond opt numerous (a:=A) (u:=u) (c:=C) rfl hx hy
      | cons r M =>
        let D := A++[x,u,r]++M
        have ep : A++x::(u::r::M++y::C) = D++y::C := by simp [D]
        cases C with
        | nil => exact d.noLast opt ep hy
        | cons v C =>
          cases C with
          | nil => exact d.terminal opt numerous ep hy
          | cons t C =>
            cases xr : B x r
            case true =>
              have b := d.swapBest opt numerous (a:=A) (b:=M++y::v::t::C) (u:=u) rfl hx xr
              refine ih ((r::M).length+2*(v::t::C).length) ?_ (A++[u]) (r::M) (v::t::C) rfl ?_ ?_
              · simp only [List.length_cons] at *; omega
              · simpa using b
              · apply manySub numerous
                intro i h
                simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at h ⊢
                tauto
            cases yt : B y t
            case true =>
              have b := d.swapBest opt numerous ep hy yt
              refine ih ((u::r::M++[v]).length+2*(t::C).length) ?_ A (u::r::M++[v]) (t::C) rfl ?_ ?_
              · simp only [List.length_append,List.length_cons,List.length_nil] at *; omega
              · simpa [D] using b
              · apply manySub numerous
                intro i h
                simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at h ⊢
                tauto
            exact d.position opt numerous (a:=A) (u:=u) (m:=M) (v:=v) (c:=C) rfl hx hy xr yt


end Plane

theorem allLongest (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (conn : AvoidTwoConnected B) (free : SixTreeFree B)
    (thin : Thin B)
    (maxi : Longest (Bedge B) p) : ∀ z, z ∈ p := by
  classical
  intro z
  by_contra hz
  have hp : 0 < p.length := by
    have h := maxi.2 [z] ⟨by simp,.one z⟩
    change 1 ≤ p.length
    simpa using h
  let s := p[0]
  have hs : ¬ Off p s := fun h => h (List.getElem_mem hp)
  have sy {a b} : Bedge B a b → Bedge B b a := fun g => (sym _ _).trans g
  have anti (w : V) (hw : Off p w) : B w s = false :=
    Bool.eq_false_iff.mpr (fun f => no_start_adjacency sy maxi hp hw (sy f))
  obtain ⟨a,b,c,ha,hb,hc,ap,bp,cp,ab,ac,bc⟩ :=
    remote_component_has_three_gateways B conn (Off p) z s hz hs anti
  let H := RestrictedReach B (Off p) z
  have connected (x y) (h : H x) (g : H y) : RestrictedReach B H x y := by
    have up (u : V) (hu : H u) : RestrictedReach B H z u := by
      induction hu with
      | refl h => exact .refl _ (.refl _ h)
      | step h k e ih => exact .step ih (.step h k e) e
    exact restricted_trans (restricted_rev sym (up _ h)) (up _ g)
  have d : Plane B H := ⟨⟨sym,loop,free,thin⟩,connected⟩
  have best : Best B H p := ⟨maxi,fun w hw t => t.right_mem hw⟩
  obtain ⟨u,hu,ua⟩ := ha.2
  obtain ⟨v,hv,vb⟩ := hb.2

  obtain ⟨w,hw,wc⟩ := hc.2
  have A : a ∈ p := by simpa [Off] using ap
  have B' : b ∈ p := by simpa [Off] using bp
  have C : c ∈ p := by simpa [Off] using cp
  have ah : Touch B H a := ⟨u,hu,sy ua⟩
  have bh : Touch B H b := ⟨v,hv,sy vb⟩
  have ch : Touch B H c := ⟨w,hw,sy wc⟩
  have many : Many B H p := by
    intro t
    by_cases h : t=a
    · subst t; exact ⟨b,c,B',C,bh,ch,ab,ac,bc⟩
    by_cases k : t=b
    · subst t; exact ⟨a,c,A,C,ah,ch,h,bc,ac⟩
    exact ⟨a,b,A,B',ah,bh,h,k,ab⟩
  rcases ord A B' ab with ⟨l,m,r,e⟩ | ⟨l,m,r,e⟩
  · exact d.impossible best many e ah bh
  · exact d.impossible best many e bh ah

#print axioms Setup.supportedJoin
#print axioms Plane.skip
#print axioms Plane.shiftSupport
#print axioms Plane.impossible
#print axioms allLongest
end Wow199.Five

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.Five
variable {V : Type}

def ExtendedClaw (G : SimpleGraph V) (x h u v r s : V) : Prop :=
  IsStar G.Adj x [h,u,v] 3 ∧ [h,u,v,r,s].Nodup ∧
    Independent G.Adj [h,u,v,r,s] ∧ ¬ G.Adj x r ∧ ¬ G.Adj x s

theorem triple_of_five (G : SimpleGraph V)
    (no : ∀ x l, ¬ IsStar G.Adj x l 4)
    {x h u v r s : V}
    (xh : adjBool G x h = true) (xu : adjBool G x u = true) (xv : adjBool G x v = true)
    (w : Five (adjBool G) h u v r s) : ExtendedClaw G x h u v r s := by
  obtain ⟨⟨hu,hr,hs,ur,us,rs⟩,hv,uv,vr,vs⟩ := w
  have nd : [h,u,v,r,s].Nodup := by
    simp [hu.1,hr.1,hs.1,ur.1,us.1,rs.1,hv.1,uv.1,vr.1,vs.1]
  have ind : Independent G.Adj [h,u,v,r,s] := by
    have f : [h,u,v,r,s].Pairwise (fun a b => ¬ Bedge (adjBool G) a b) := by
      simp [List.pairwise_cons,Bedge,hu.2,hr.2,hs.2,ur.2,us.2,rs.2,hv.2,uv.2,vr.2,vs.2]
    have i := independent_of_pairwise (adjBool_symm G) (adjBool_loop G) f
    exact fun a ha b hb e => i a ha b hb ((adjBool_eq_true G a b).mpr e)
  have near (a : V) (ha : a ∈ [h,u,v]) : G.Adj x a := by
    apply (adjBool_eq_true G _ _).mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have miss (z : V) (hz : z ∈ [r,s]) : ¬ G.Adj x z := by
    intro xz
    apply no x [z,h,u,v]
    have sep : z ∉ [h,u,v] := by
      have d := (List.nodup_append.mp (show ([h,u,v]++[r,s]).Nodup from nd)).2.2
      exact fun f => d z f z hz rfl
    refine ⟨rfl,List.nodup_cons.mpr ⟨sep,by simp [hu.1,hv.1,uv.1]⟩,independent_mono ind ?_,?_⟩
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ha ⊢
      rcases ha with rfl|ha <;> tauto
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact xz
      · exact near _ ha
  exact ⟨⟨rfl,by simp [hu.1,hv.1,uv.1],independent_mono ind
    (by intro a ha; simp at ha ⊢; tauto),near⟩,nd,ind,miss r (by simp),miss s (by simp)⟩

theorem conjecture199_kappaThree_noExtendedClaw [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (none : ∀ x h u v r s, ¬ ExtendedClaw G x h u v r s) :
    ∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  by_cases h : ∃ x l, IsStar G.Adj x l 4
  · exact conjecture199_kappaThree_star G hk hTree h
  have hc := small_delete_of_vertexConnectivity_three G hk
  obtain ⟨l,hl⟩ := exists_longest (Bedge (adjBool G)) (Finset.univ : Finset V).toList (by simp)
  have hall := Wow199.Five.allLongest (adjBool_symm G) (adjBool_loop G) (avoidTwo_of_induced_connected G hc)
    (sixTreeFree_of_largest_le_five G (by omega))
    (fun x i u v r s a b c w => none x i u v r s
      (triple_of_five G (fun y l z => h ⟨y,l,z⟩) a b c w)) hl
  obtain ⟨x⟩ := (hc [] (by simp)).nonempty
  have nz : l ≠ [] := by intro e; have h := hall x.val; simp [e] at h
  have ch := mathlib_chain G hl.1.2
  refine ⟨l.head nz,l.getLast nz,SimpleGraph.Walk.ofSupport l nz ch,fun a => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport nz ch]
  exact List.count_eq_one_of_mem hl.1.1 (hall a)


theorem residual_five [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ u v, ∃ p : G.Walk u v, p.IsHamiltonian) ∨
    ((∀ x l, ¬ IsStar G.Adj x l 4) ∧
      ∃ x h u v r s, ExtendedClaw G x h u v r s ∧
        EdgeMisses G [h,u,v,r,s] ∧ ClawMisses G [h,u,v,r,s]) := by
  classical
  by_cases star : ∃ x l, IsStar G.Adj x l 4
  · exact .inl (conjecture199_kappaThree_star G hk hTree star)
  have no := fun x l z => star ⟨x,l,z⟩
  by_cases h : ∃ x a b c r s, ExtendedClaw G x a b c r s
  · obtain ⟨x,a,b,c,r,s,ext⟩ := h
    refine .inr ⟨no,x,a,b,c,r,s,ext,?_⟩
    have ind : Independent (Bedge (adjBool G)) [a,b,c,r,s] :=
      fun i hi j hj g => ext.2.2.1 i hi j hj ((adjBool_eq_true G i j).mp g)
    have sym := adjBool_symm G
    have loop := adjBool_loop G
    have free := sixTreeFree_of_largest_le_five G (by omega)
    have n := fun i l g => no i l ((isStar_bool_iff G i l 4).mp g)
    constructor
    · intro i j ij
      obtain ⟨z,hz,p,q⟩ := miss_edge free sym loop n rfl ext.2.1 ind ((adjBool_eq_true G i j).mpr ij)
      exact ⟨z,hz,fun e => Bool.eq_false_iff.mp p ((adjBool_eq_true G i z).mpr e),
        fun e => Bool.eq_false_iff.mp q ((adjBool_eq_true G j z).mpr e)⟩
    · intro y i j k st
      obtain ⟨z,hz,nz,lt⟩ := Wow199.Claw.light sym loop free n rfl ext.2.1 ind
        ((isStar_bool_iff G y [i,j,k] 3).mpr st)
      refine ⟨z,hz,fun e => Bool.eq_false_iff.mp nz ((adjBool_eq_true G y z).mpr e),?_⟩
      unfold HitsTwo
      simp only [← adjBool_eq_true]
      unfold Wow199.Claw.hits at lt
      rintro (⟨h,i⟩|⟨h,i⟩|⟨h,i⟩) <;> rw [h,i] at lt <;> simp at lt <;> omega
  · exact .inl (conjecture199_kappaThree_noExtendedClaw G hk hTree
      (fun x a b c r s g => h ⟨x,a,b,c,r,s,g⟩))

#print axioms conjecture199_kappaThree_noExtendedClaw
#print axioms residual_five
end Wow199.MathlibBridge
