import WowClaw
namespace Wow199.AvoidClaw
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool} {E : V → V → Prop} {H : V → Prop} {p : List V}
set_option maxHeartbeats 1500000

structure Rules (B : V → V → Bool) (H : V → Prop) : Prop where
  sym : ∀ x y, B x y = B y x
  loop : ∀ x, B x x = false
  free : SixTreeFree B
  claw : ∀ x l, ¬ IsStar (Bedge B) x l 3
  conn : ∀ x y, H x → H y → RestrictedReach B H x y

def Touch (B : V → V → Bool) (H : V → Prop) (x : V) : Prop := ∃ z, H z ∧ B x z = true
def Best (B : V → V → Bool) (H : V → Prop) (p : List V) : Prop :=
  Longest (Bedge B) p ∧ ∀ x ∈ p, ¬ H x

theorem leftChain {a b : List V} (h : Chain E (a++b)) : Chain E a := by
  simpa using chain_take h a.length
theorem rightChain {a b : List V} (h : Chain E (a++b)) : Chain E b := by
  simpa using chain_drop h a.length

theorem lastEdge {a b : List V} {x y : V} (h : Chain E (a++y::b))
    (e : a.getLast? = some x) : E x y := by
  induction a with
  | nil => contradiction
  | cons w a ih =>
    cases a with
    | nil =>
      have eq : w=x := Option.some.inj e
      subst w
      change Chain E (x::y::b) at h
      cases h with | cons g _ => exact g
    | cons v t =>
      change Chain E (w::v::(t++y::b)) at h
      cases h with | cons _ g => exact ih g (by simpa using e)

theorem firstEdge {b : List V} {x y : V} (h : Chain E (x::y::b)) : E x y := by
  cases h with | cons g _ => exact g

theorem endPath {a : List V} {x : V} (h : Chain E a)
    (e : ∀ w, a.getLast? = some w → E w x) : Chain E (a++[x]) :=
  chain_join h (.one x) (by intro u v hu hv; exact (Option.some.inj hv : x = v) ▸ e u hu)

theorem follow {a b : List V} {x y : V} (l : Chain E a) (r : Chain E b)
    (ex : a.getLast? = some x) (ey : b.head? = some y) (h : E x y) : Chain E (a++b) := by
  apply chain_join l r
  intro u v hu hv
  rwa [← Option.some.inj (ex.symm.trans hu),← Option.some.inj (ey.symm.trans hv)]

theorem transfer {l : List V} (h : Best B H p) (e : l.Perm p)
    (c : Chain (Bedge B) l) : Best B H l :=
  ⟨⟨⟨e.nodup_iff.mpr h.1.1.1,c⟩,fun t ht => by rw [e.length_eq]; exact h.1.2 _ ht⟩,
    fun v hv => h.2 v (e.mem_iff.mp hv)⟩

namespace Rules
variable (d : Rules B H)
include d
theorem flip {x y : V} (e : Bedge B x y) : Bedge B y x := (d.sym y x).trans e

theorem forced {x y u v : V} (a : B x y = true) (b : B x u = true) (c : B x v = true)
    (nu : y ≠ u) (nv : y ≠ v) (uv : u ≠ v)
    (hu : B y u = false) (hv : B y v = false) : B u v = true := by
  cases e : B u v
  · exfalso
    apply d.claw x [y,u,v]
    refine ⟨rfl,by simp [nu,nv,uv],?_,?_⟩
    · intro i hi j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
        exact Bool.eq_false_iff.mp (by first | apply d.loop | assumption | rw [d.sym]; assumption)
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;> assumption
  · rfl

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


theorem skip {a b : List V} {x u : V}
    (maxi : Best B H p) (eq : p = a++x::u::b) (hx : Touch B H x) :
    Chain (Bedge B) (a++[u,x]) := by
  have c := maxi.1.1.2
  rw [eq] at c
  have xu := firstEdge (rightChain c)
  have nu := d.nonconsec maxi eq hx
  apply chain_join (leftChain c) (Chain.cons (d.flip xu) (.one _))
  intro w t h e
  have ut : u = t := Option.some.inj e
  subst t
  have wx := lastEdge c h
  obtain ⟨l,el⟩ := List.getLast?_eq_some_iff.mp h
  have pw : p = l++w::x::u::b := by simp [eq,el]
  have nw : ¬ Touch B H w := fun g => d.nonconsec maxi pw g hx
  have ne : w ≠ u := by
    have np := maxi.1.1.1
    rw [pw] at np
    exact fun e => (List.nodup_cons.mp (List.nodup_append.mp np).2.1).1 (by simp [e])
  obtain ⟨z,hz,xz⟩ := hx
  have mw : w ∈ p := by simp [pw]
  have mu : u ∈ p := by simp [pw]
  exact d.forced xz (d.flip wx) xu (fun e => maxi.2 _ mw (e ▸ hz))
    (fun e => maxi.2 _ mu (e ▸ hz)) ne
    (Bool.eq_false_iff.mpr (fun e => nw ⟨z,hz,d.flip e⟩))
    (Bool.eq_false_iff.mpr (fun e => nu ⟨z,hz,d.flip e⟩))

theorem swapBest {a b : List V} {x u r : V}
    (maxi : Best B H p) (eq : p = a++x::u::r::b) (hx : Touch B H x)
    (h : B x r = true) : Best B H (a++u::x::r::b) := by
  refine transfer maxi (by rw [eq]; exact (List.Perm.swap _ _ _).append_left _) ?_
  have c := maxi.1.1.2
  rw [show p = (a++[x,u])++r::b by simp [eq]] at c
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    follow (d.skip maxi eq hx) (rightChain c) (by simp) rfl (show Bedge B x r from h)

end Rules
end Wow199.AvoidClaw
