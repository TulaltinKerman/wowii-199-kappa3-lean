import ClawSix
namespace Wow199.AvoidClaw
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge
variable {V : Type} {B : V → V → Bool} {H : V → Prop} {p : List V}
variable {a m c : List V} {x y u v r t : V}
set_option maxHeartbeats 1800000
namespace Rules
variable (d : Rules B H)
include d

theorem impossible (ma : Best B H p) (e : p = a++x::(m++y::c))
    (hx : Touch B H x) (hy : Touch B H y) : False := by
  suffices aux : ∀ n : Nat, ∀ A M C : List V, M.length+2*C.length = n →
      Best B H (A++x::(M++y::C)) → False by
    exact aux _ a m c rfl (e ▸ ma)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A M C size opt
    cases M with
    | nil => exact d.nonconsec opt (a:=A) (b:=C) rfl hx hy
    | cons u M =>
      cases M with
      | nil => exact d.noSecond opt (a:=A) (u:=u) (c:=C) rfl hx hy
      | cons r M =>
        let D := A++[x,u,r]++M
        have ep : A++x::(u::r::M++y::C) = D++y::C := by simp [D]
        cases C with
        | nil => exact d.noLast opt ep hy
        | cons v C =>
          cases C with
          | nil => exact d.terminal opt ep hy
          | cons t C =>
            cases xr : B x r
            case true =>
              have b := d.swapBest opt (a:=A) (b:=M++y::v::t::C) (u:=u) rfl hx xr
              refine ih ((r::M).length+2*(v::t::C).length) ?_ (A++[u]) (r::M) (v::t::C) rfl ?_
              · simp only [List.length_cons] at *; omega
              · simpa using b
            cases yt : B y t
            case true =>
              have b := d.swapBest opt ep hy yt
              refine ih ((u::r::M++[v]).length+2*(t::C).length) ?_ A (u::r::M++[v]) (t::C) rfl ?_
              · simp only [List.length_append,List.length_cons,List.length_nil] at *; omega
              · simpa [D] using b
            exact d.position opt (a:=A) (u:=u) (m:=M) (v:=v) (c:=C) rfl hx hy xr yt

/-- A connected off-path set can touch a longest path in at most one vertex. -/
theorem boundaryUnique (ma : Best B H p)
    (mx : x ∈ p) (my : y ∈ p) (hx : Touch B H x) (hy : Touch B H y) : x = y := by
  obtain ⟨a,b,e⟩ := List.append_of_mem mx
  rw [e] at my
  rcases List.mem_append.mp my with f|g
  · obtain ⟨i,j,f⟩ := List.append_of_mem f
    exact (d.impossible ma (a:=i) (m:=j) (c:=b) (by simp [e,f]) hy hx).elim
  rcases List.mem_cons.mp g with g|g
  · exact g.symm
  obtain ⟨i,j,g⟩ := List.append_of_mem g
  exact (d.impossible ma (a:=a) (m:=i) (c:=j) (by simp [e,g]) hx hy).elim

end Rules

theorem allLongest (sym : ∀ x y, B x y = B y x)
    (loop : ∀ x, B x x = false) (conn : AvoidTwoConnected B) (free : SixTreeFree B)
    (claw : ∀ x l, ¬ IsStar (Bedge B) x l 3)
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
  obtain ⟨a,b,_,ha,hb,_,ap,bp,_,ab,_⟩ :=
    remote_component_has_three_gateways B conn (Off p) z s hz hs anti
  let H := RestrictedReach B (Off p) z
  have connected (x y) (h : H x) (g : H y) : RestrictedReach B H x y := by
    have up (u : V) (hu : H u) : RestrictedReach B H z u := by
      induction hu with
      | refl h => exact .refl _ (.refl _ h)
      | step h k e ih => exact .step ih (.step h k e) e
    exact restricted_trans (restricted_rev sym (up _ h)) (up _ g)
  have d : Rules B H := ⟨sym,loop,free,claw,connected⟩
  have best : Best B H p := ⟨maxi,fun w hw t => t.right_mem hw⟩
  obtain ⟨u,hu,ua⟩ := ha.2
  obtain ⟨v,hv,vb⟩ := hb.2
  exact ab (d.boundaryUnique best (by simpa [Off] using ap) (by simpa [Off] using bp)
    ⟨u,hu,sy ua⟩ ⟨v,hv,sy vb⟩)

#print axioms Rules.boundaryUnique
#print axioms allLongest
end Wow199.AvoidClaw
