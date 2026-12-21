import NegativeDocks
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000

variable {K : Set V}

theorem subedge (G : SimpleGraph V) (K : Set V) (x y : K) :
    adjBool (G.induce K) x y = adjBool G x.val y.val := by
  apply Bool.eq_iff_iff.mpr
  rw [adjBool_eq_true,adjBool_eq_true]
  rfl

theorem subquiet (G : SimpleGraph V) {i j k y : K} :
    Quiet (adjBool (G.induce K)) i j k y ↔ Quiet (adjBool G) i.val j.val k.val y.val := by
  simp only [Quiet,Apart,subedge,ne_eq,Subtype.val_inj]

theorem subgate (G : SimpleGraph V) {i j k x : K}
    (e : Gate (adjBool (G.induce K)) i j k x) :
    Gate (adjBool G) i.val j.val k.val x.val := by
  obtain ⟨v,u,h,z⟩ := e
  simp only [Hits,subedge] at h z
  exact ⟨v.val,(subquiet G).mp u,h,z⟩

theorem subground (g : Ground (adjBool G)) (K : Set V)
    (conn : ∀ L : List V, L.length ≤ 2 →
      ∀ x y, Live (fun v => v ∈ K) L x → Live (fun v => v ∈ K) L y →
        RestrictedReach (adjBool G) (Live (fun v => v ∈ K) L) x y) :
    Ground (adjBool (G.induce K)) := by
  refine ⟨adjBool_symm _,adjBool_loop _,?_,?_,?_⟩
  · intro f l size nd
    have n := nd.map (f := Subtype.val) Subtype.val_injective
    rw [List.map_map] at n
    simp only [subedge]
    exact g.free (Subtype.val ∘ f) l size n
  · intro x l h
    obtain ⟨size,nd,ind,near⟩ := (isStar_bool_iff _ _ _ _).mp h
    apply g.no x.val (l.map Subtype.val)
    apply (isStar_bool_iff _ _ _ _).mpr
    refine ⟨by simpa using size,nd.map Subtype.val_injective,?_,?_⟩
    · intro i hi j hj
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
      exact ind u hu v hv
    · intro i hi
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      exact near u hu
  · intro L n i j hi hj
    let M := L.map Subtype.val
    have ext (x : K) : x.val ∉ M ↔ x ∉ L := by simp [M]
    have w := conn M (by simpa [M] using n) i.val j.val ⟨i.property,(ext i).mpr hi⟩
      ⟨j.property,(ext j).mpr hj⟩
    have lift (y : V) (r : RestrictedReach (adjBool G) (Live (fun v => v ∈ K) M) i.val y) :
        RestrictedReach (adjBool (G.induce K)) (fun x => x ∉ L) i ⟨y,r.right_mem.1⟩ := by
      induction r with
      | refl => exact .refl _ hi
      | @step x y r hy xy ih =>
        exact .step ih ((ext ⟨y,hy.1⟩).mp hy.2) ((subedge _ _ _ _).trans xy)
    exact lift j.val w

theorem reduceDocks (g : Ground (adjBool G)) (f : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (sel : Selection (adjBool G) a b d K) :
    ∃ (C A D E : K), C.val = c ∧ A.val = a ∧ D.val = b ∧ E.val = d ∧
      Docks (adjBool (G.induce K)) C A D E := by
  have hk : c ∈ K := sel.1.1 _ (fun u => Bool.eq_false_iff.mp u.1.2 (g.flip f.fork.ca))
  have ha : a ∈ K := sel.1.1 _ (fun u => u.1.1 rfl)
  have hb : b ∈ K := sel.1.1 _ (fun u => u.2.1.1 rfl)
  have hd : d ∈ K := sel.1.1 _ (fun u => u.2.2.1 rfl)
  let A : K := ⟨a,ha⟩
  let D : K := ⟨b,hb⟩
  let E : K := ⟨d,hd⟩
  let C : K := ⟨c,hk⟩
  refine ⟨C,A,D,E,rfl,rfl,rfl,rfl,subground g K (robust g f reg _ sel.1),?_,?_,?_⟩
  · have part {i j : K} (h : Apart (adjBool G) i.val j.val) :
        Apart (adjBool (G.induce K)) i j := by
      simpa only [Apart,subedge,ne_eq,Subtype.val_inj] using h
    exact ⟨(subedge _ _ _ _).trans f.fork.ca,(subedge _ _ _ _).trans f.fork.cb,
      (subedge _ _ _ _).trans f.fork.cd,part f.fork.ab,part f.fork.ad,part f.fork.bd⟩
  · obtain ⟨x,rx,xk⟩ := sel.1.2 _ f.first
    obtain ⟨y,sy,yk⟩ := sel.1.2 _ f.second
    refine ⟨⟨x,xk⟩,⟨y,yk⟩,(subquiet G).mpr rx.right_mem,(subquiet G).mpr sy.right_mem,?_⟩
    intro ex
    have h : x = y := congrArg Subtype.val ex
    subst y
    exact f.diff (restricted_trans rx (restricted_rev g.sym sy))
  · intro x y u v
    rw [subedge]
    apply Bool.eq_false_iff.mpr
    intro e
    have edge : Section (adjBool G) a b d x.val y.val :=
      .step (.refl _ ((subquiet G).mp u)) ((subquiet G).mp v) e
    have h := sel.2 _ _ edge x.property y.property
    rw [h,g.loop] at e
    contradiction

#print axioms reduceDocks
end Wow199.Isle
