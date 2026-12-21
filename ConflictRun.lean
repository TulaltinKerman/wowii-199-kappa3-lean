import ConflictDeck
namespace Wow199.Last
open SimpleGraph Islands Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 4700000
set_option linter.unusedSectionVars false

def Run (G : SimpleGraph V) (L : V → Prop) (x y : V) : Prop :=
  ∃ W : Finset V, (∀ v, v ∈ W ↔ L v) ∧ Islands.Route G W x y

def CliqueSet (G : SimpleGraph V) (L : V → Prop) :=
  ∀ x y, L x → L y → x ≠ y → G.Adj x y

def Bound2 (G : SimpleGraph V) (L : V → Prop) :=
  ∀ x y z, L x → L y → L z → x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

def Room (G : SimpleGraph V) (H P : V → Prop) (s : V) :=
  ∃ (X Y : Finset V) (v : V), (∀ x, x ∈ X ↔ H x) ∧ (∀ x, x ∈ Y ↔ P x) ∧
    Y ⊆ X ∧ X.card + 2 ≤ 2 * Y.card ∧ v ∈ Y ∧ s ∈ Y ∧ Islands.Route G X v s

variable {L M N H P : V → Prop}
namespace Run

theorem singleton (G : SimpleGraph V) (x : V) : Run G (fun y => y = x) x x :=
  ⟨{x},fun _ => Finset.mem_singleton,Route.single _ _⟩

theorem first (h : Run G L x y) : L x := by
  obtain ⟨_,k,r⟩ := h
  exact (k _).mp r.start

theorem last (h : Run G L x y) : L y := by
  obtain ⟨_,k,r⟩ := h
  exact (k _).mp r.finish

theorem rev (h : Run G L x y) : Run G L y x := by
  obtain ⟨W,k,r⟩ := h
  exact ⟨W,k,r.rev⟩

theorem change (h : Run G L x y) (e : ∀ i, L i ↔ M i) : Run G M x y := by
  obtain ⟨W,k,r⟩ := h
  exact ⟨W,fun i => (k i).trans (e i),r⟩

theorem join (h : Run G L x y) (k : Run G M u v)
    (edge : G.Adj y u) (sep : ∀ i, L i → M i → False) :
    Run G (fun i => L i ∨ M i) x v := by
  obtain ⟨A,f,r⟩ := h
  obtain ⟨D,g,t⟩ := k
  exact ⟨A ∪ D,fun _ => Finset.mem_union.trans (or_congr (f _) (g _)),
    r.join t edge (fun i u v => sep i ((f _).mp u) ((g _).mp v))⟩

theorem trace (h : Run G L x y) (tot : ∀ i, L i) : Traceable G := by
  obtain ⟨A,f,r⟩ := h
  have eq := Finset.eq_univ_of_forall (fun i => (f i).mpr (tot i))
  rw [eq] at r
  exact ⟨x,y,r.hamilton⟩

theorem clique (cl : CliqueSet G L) (hx : L x) : ∃ y, Run G L x y := by
  classical
  let A := Finset.univ.filter L
  have f (i) : i ∈ A ↔ L i := by simp [A]
  obtain ⟨y,r⟩ := cliqueRoute (G:=G)
    (fun _ h _ k => cl _ _ ((f _).mp h) ((f _).mp k)) ((f x).mpr hx)
  exact ⟨y,A,f,r.rev⟩

theorem prepend (h : Run G L x y) (cl : CliqueSet G M)
    (link : ∀ i, M i → G.Adj i x) (sep : ∀ i, M i → L i → False) :
    ∃ z, Run G (fun i => M i ∨ L i) z y := by
  by_cases u : ∃ i, M i
  · obtain ⟨i,k⟩ := u
    obtain ⟨z,r⟩ := clique cl k
    exact ⟨z,r.rev.join h (link i k) sep⟩
  exact ⟨x,h.change (fun i => (or_iff_right (fun k => u ⟨i,k⟩)).symm)⟩

end Run

theorem Room.add (h : Room G H P x) (small : Bound2 G L) (hi : L i)
    (link : ∀ x y, P x → L y → G.Adj x y) (sep : ∀ y, H y → L y → False) :
    Run G (fun v => L v ∨ H v) i x := by
  classical
  obtain ⟨X,Y,v,f,g,sub,cap,a,_,r⟩ := h
  let U := Finset.univ.filter L
  have b (i) : i ∈ U ↔ L i := by simp [U]
  refine ⟨U ∪ X,fun _ => Finset.mem_union.trans (or_congr (b _) (f _)),?_⟩
  exact openPrefix r a sub cap
    (fun _ k _ l _ m => small _ _ _ ((b _).mp k) ((b _).mp l) ((b _).mp m))
    (fun _ k _ l => link _ _ ((g _).mp k) ((b _).mp l))
    (fun i k l => sep i ((f _).mp k) ((b _).mp l)) ((b _).mpr hi)

theorem cliqueRoom (cl : CliqueSet G H) (hx : H x) (hy : H y) (n : x ≠ y) :
    Room G H H x := by
  obtain ⟨u,X,f,r⟩ := Run.clique cl hx
  have big := Finset.one_lt_card.mpr ⟨x,(f _).mpr hx,y,(f _).mpr hy,n⟩
  exact ⟨X,X,u,f,f,Finset.Subset.refl _,by omega,r.finish,r.start,r.rev⟩

#print axioms Room.add
end Wow199.Last
