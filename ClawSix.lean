import ClawJumps
namespace Wow199.AvoidClaw
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000
namespace Rules
variable (d : Rules B H)
include d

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

theorem terminal (ma : Best B H p) (eq : p = a++[x,u]) (hx : Touch B H x) : False := by
  have best := transfer ma (l:=a++[u,x])
    (by rw [eq]; exact (List.Perm.swap _ _ _).append_left _) (d.skip ma eq hx)
  exact d.noLast best (a:=a++[u]) (by simp) hx

theorem position (ma : Best B H p)
    (eq : p = a++x::u::(r::m++y::v::t::c)) (hx : Touch B H x) (hy : Touch B H y)
    (xr : B x r = false) (yt : B y t = false) : False := by
  obtain ⟨uv,rv,ut,rt⟩ := d.jumps ma eq hx hy
  have nu := d.nonconsec ma eq hx
  have nr := d.noSecond ma (a:=a) (u:=u) (y:=r) (c:=m++y::v::t::c) eq hx
  have ey : p = (a++[x,u,r]++m)++y::v::t::c := by simp [eq]
  have nv := d.nonconsec ma ey hy
  have nt := d.noSecond ma ey hy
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
  exact d.blocked hx hy nu nr nv xu ur yv vt xr yt
    (d.across hx xu nv nu vp up (sep _ _ (by simp) (by simp)).symm ((d.sym _ _).trans uv))
    (d.across hx xu nt nu tp up (sep _ _ (by simp) (by simp)).symm ((d.sym _ _).trans ut))
    (d.across hy yv nu nv up vp (sep _ _ (by simp) (by simp)) uv)
    (d.across hy yv nr nv rp vp (sep _ _ (by simp) (by simp)) rv)
    uv ut rv rt

end Rules
end Wow199.AvoidClaw
