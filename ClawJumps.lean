import ClawFlank
namespace Wow199.AvoidClaw
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000
namespace Rules
variable (d : Rules B H)
include d

theorem absent (ne : ¬ Touch B H x) (h : H u) : B x u = false :=
  Bool.eq_false_iff.mpr (fun e => ne ⟨u,h,e⟩)

theorem across (hy : Touch B H y) (my : B y v = true)
    (hr : ¬ Touch B H r) (hv : ¬ Touch B H v) (nr : ¬ H r) (nv : ¬ H v)
    (rv : r ≠ v) (non : B r v = false) : B y r = false := by
  apply Bool.eq_false_iff.mpr
  intro yr
  obtain ⟨h,uH,yh⟩ := hy
  have e := d.forced yh yr my (fun e => nr (e ▸ uH)) (fun e => nv (e ▸ uH))
    rv ((d.sym h r).trans (Bool.eq_false_iff.mpr (fun g => hr ⟨h,uH,g⟩)))
    ((d.sym h v).trans (Bool.eq_false_iff.mpr (fun g => hv ⟨h,uH,g⟩)))
  rw [non] at e
  contradiction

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

theorem noSecond (ma : Best B H p) (eq : p = a++x::u::y::c) (hx : Touch B H x) :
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
      (ma.2 u (by simp [eq])) (ma.2 v (by simp [eq])) uv no) (d.flip uy)

theorem jumps (ma : Best B H p)
    (eq : p = a++x::u::(r::m++y::v::t::c)) (hx : Touch B H x) (hy : Touch B H y) :
    B u v = false ∧ B r v = false ∧ B u t = false ∧ B r t = false := by
  have l := d.skip ma eq hx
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
  have m2 := d.skip ma (a:=a++[x]++(u::r::m)) (b:=t::c) (u:=v) (by simp [eq]) hy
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

end Rules
end Wow199.AvoidClaw
