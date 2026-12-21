import SplitRegion
open SimpleGraph
namespace Islands
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P H U M : Finset V} {p r c a b : V}

theorem openPrefix (R : Route G H p r) (hp : p ∈ P)
    (sub : P ⊆ H) (cap : H.card + 2 ≤ 2 * P.card)
    (small : AlphaTwo G U) (link : ∀ u ∈ P, ∀ v ∈ U, G.Adj u v)
    (sep : ∀ x ∈ H, x ∉ U) (hc : c ∈ U) : Route G (U ∪ H) c r := by
  by_cases alt : ∃ t ∈ U, c ≠ t
  · obtain ⟨t,ht,ne⟩ := alt
    obtain ⟨A,D,x,y,z,E,F,ad,tot⟩ := twoPaths small hc ht ne
    have au : A ⊆ U := tot ▸ Finset.subset_union_left
    have du : D ⊆ U := tot ▸ Finset.subset_union_right
    have Q := R.insertOne F (P:=P) (fun i hi j hj => link _ hi _ (du hj))
      (fun i hi jd => sep i hi (du jd)) (by rw [Finset.inter_eq_right.mpr sub]; exact cap)
    have W := E.join Q (link _ hp _ (au E.finish)).symm (by
      intro i hi k
      exact (Finset.mem_union.mp k).elim (fun u => sep i u (au hi)) (ad i hi))
    rw [← tot,Finset.union_assoc,Finset.union_comm D H]
    exact W
  have eq : U = {c} := by
    ext i
    rw [Finset.mem_singleton]
    exact ⟨fun k => Classical.byContradiction (fun n => alt ⟨i,k,Ne.symm n⟩),fun n => n.symm ▸ hc⟩
  rw [eq]
  exact (Route.single G c).join R (link _ hp _ hc).symm (by
    intro i hi k
    obtain rfl := Finset.mem_singleton.mp hi
    exact sep _ k hc)

def bridgeSet (a b : V) (M : Finset V) : Finset V :=
  if M = ∅ then {a} else insert a (insert b M)

theorem openBridge (small : AlphaTwo G M) (na : a ∉ M) (nb : b ∉ M) (ne : a ≠ b)
    (ea : ∀ x ∈ M, G.Adj a x) (eb : ∀ x ∈ M, G.Adj b x) (ep : ∀ x ∈ M, G.Adj p x)
    (pa : G.Adj p a) (pb : G.Adj p b) :
    ∃ t, Route G (bridgeSet a b M) a t ∧ G.Adj t p := by
  classical
  unfold bridgeSet
  split
  · exact ⟨a,Route.single _ _,pa.symm⟩
  rename_i n
  obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr n
  by_cases alt : ∃ t ∈ M, u ≠ t
  · obtain ⟨t,ht,ut⟩ := alt
    obtain ⟨A,D,x,y,z,E,F,ad,tot⟩ := twoPaths small hu ht ut
    have am : A ⊆ M := tot ▸ Finset.subset_union_left
    have dm : D ⊆ M := tot ▸ Finset.subset_union_right
    have D' := (Route.single G b).join F (eb _ (dm F.start)) (by
      intro i h k; obtain rfl := Finset.mem_singleton.mp h; exact nb (dm k))
    have W := E.join D' (eb _ (am E.finish)).symm (by
      intro i h k
      rcases Finset.mem_union.mp k with l|l
      · obtain rfl := Finset.mem_singleton.mp l
        exact nb (am h)
      · exact ad _ h l)
    have R := (Route.single G a).join W (ea _ hu) (by
      intro i h k
      obtain rfl := Finset.mem_singleton.mp h
      rcases Finset.mem_union.mp k with l|l
      · exact na (am l)
      rcases Finset.mem_union.mp l with w|w
      · exact ne (Finset.mem_singleton.mp w)
      · exact na (dm w))
    refine ⟨z,?_,(ep _ (dm F.finish)).symm⟩
    have eq : {a} ∪ (A ∪ ({b} ∪ D)) = insert a (insert b M) := by
      rw [← tot]; ext; simp; tauto
    exact eq ▸ R
  have eq : M = {u} := by
    ext i
    rw [Finset.mem_singleton]
    exact ⟨fun k => Classical.byContradiction (fun n => alt ⟨i,k,Ne.symm n⟩),fun n => n.symm ▸ hu⟩
  have au : a ≠ u := fun h => na (h.symm ▸ hu)
  have bu : b ≠ u := fun h => nb (h.symm ▸ hu)
  have W := (Route.single G b).join (Route.single G u) (eb _ hu) (by simp [bu])
  have R := (Route.single G a).join W.rev (ea _ hu) (by simp [au,ne])
  refine ⟨b,?_,pb.symm⟩
  rw [eq]
  have tot : {a} ∪ ({b} ∪ ({u} : Finset V)) = insert a (insert b ({u} : Finset V)) := by
    ext; simp; tauto
  rw [tot] at R
  exact R

#print axioms openPrefix
#print axioms openBridge
end Islands
