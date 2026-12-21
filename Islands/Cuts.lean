import Islands.Route
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S H D X Y : Finset V}
  {a b u v e f : V}

/-- Paths built from outer segments and whole traversals of H.
Every join uses an actual edge and has disjoint supports. -/
inductive Piece (G : SimpleGraph V) (H : Finset V) : Finset V → V → V → Prop
| outer {X : Finset V} {a b : V} : Route G X a b → (∀ x ∈ X, x ∉ H) → Piece G H X a b
| hub {a b : V} : Route G H a b → Piece G H H a b
| join {X Y : Finset V} {a b u v : V} : Piece G H X a b → Piece G H Y u v →
    G.Adj b u → (∀ x ∈ X, x ∉ Y) → Piece G H (X ∪ Y) a v

theorem Piece.route (h : Piece G H X a b) : Route G X a b := by
  induction h with
  | outer p _ | hub p => exact p
  | join _ _ e d P Q => exact P.join Q e d

theorem Piece.rev (h : Piece G H X a b) : Piece G H X b a := by
  induction h with
  | outer p d => exact .outer p.rev d
  | hub p => exact .hub p.rev
  | join _ _ e d P Q =>
    rw [Finset.union_comm]
    exact Q.join P e.symm (by grind)

def Touch (G : SimpleGraph V) (D : Finset V) (a : V) := ∃ d ∈ D, G.Adj a d

/-- Inclusion maximality is enough. D may be any connected omitted set. -/
structure Omitted (G : SimpleGraph V) (H S D : Finset V) : Prop where
  covered : H ⊆ S
  away : ∀ x ∈ D, x ∉ S
  connected : (G.induce (D : Set V)).Connected
  maximal : ∀ T, S ⊂ T → ∀ a b, ¬ Piece G H T a b

theorem insideRoute (conn : (G.induce (D : Set V)).Connected) (ha : a ∈ D) (hb : b ∈ D) :
    ∃ T ⊆ D, Route G T a b := by
  let j := (Embedding.induce (G := G) (D : Set V)).toHom
  obtain ⟨p, hp⟩ := conn.exists_isPath ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨(p.map j).support.toFinset, ?_, p.map j, hp.map (f := j) ?_, fun _ => List.mem_toFinset.symm⟩
  · intro x hx
    rw [List.mem_toFinset, Walk.support_map, List.mem_map] at hx
    obtain ⟨y,_,rfl⟩ := hx
    exact y.property
  · exact Subtype.val_injective

namespace Omitted
variable (m : Omitted G H S D)
include m in
theorem endFree (P : Piece G H S a b) : ¬ Touch G D a := by
  rintro ⟨z,hz,az⟩
  have zn := m.away z hz
  have M : Piece G H {z} z z := .outer (.single G z) (by
    intro x hx h
    obtain rfl := Finset.mem_singleton.mp hx
    exact zn (m.covered h))
  exact m.maximal _ (Finset.ssubset_iff.mpr ⟨z,zn,by grind⟩) z b
    (M.join P az.symm (by grind))

include m in
/-- Two complementary pieces cannot both expose a contact to D.
This lemma does not require an edge between a and b. -/
theorem bridge (P : Piece G H X e a) (Q : Piece G H Y b f)
    (sep : ∀ x ∈ X, x ∉ Y) (cov : X ∪ Y = S) (ta : Touch G D a) : ¬ Touch G D b := by
  obtain ⟨x,hx,ax⟩ := ta
  rintro ⟨y,hy,by'⟩
  obtain ⟨T, sub, R⟩ := insideRoute m.connected hx hy
  have cv (z : V) : z ∈ X ∨ z ∈ Y ↔ z ∈ S := by rw [← Finset.mem_union,cov]
  have away := m.away
  have covered := m.covered
  have M : Piece G H T x y := .outer R (by grind)
  have N := (P.join M ax (by grind)).join Q by'.symm (by grind)
  have xs := R.start
  exact m.maximal _ (Finset.ssubset_iff.mpr ⟨x,away x hx,by grind⟩) e f N

include m in
/-- The new right-hand entrance a needs no edge to the old successor b. -/
theorem guard (P : Piece G H X e a) (Q : Piece G H Y b f)
    (sep : ∀ x ∈ X, x ∉ Y) (cov : X ∪ Y = S) (ta : Touch G D a) :
    ¬ Touch G D b ∧ ¬ G.Adj e b := by
  refine ⟨m.bridge P Q sep cov ta, fun eb => ?_⟩
  have h := P.rev.join Q eb sep
  rw [cov] at h
  exact m.endFree h ta
end Omitted
end Islands

