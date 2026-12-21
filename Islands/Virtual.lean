import Islands.Cuts

open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H D A B : Finset V} {a u e l h k j r f d : V}

/-- The ordered edge a-u of an arm, recorded by cutting its route at that edge. -/
def Split (G : SimpleGraph V) (A : Finset V) (e l a u : V) : Prop :=
  ∃ X Y, X ∪ Y = A ∧ (∀ x ∈ X, x ∉ Y) ∧ Route G X e a ∧ G.Adj a u ∧ Route G Y u l

def Four (G : SimpleGraph V) (e r u d : V) : Prop :=
  [e,r,u,d].Nodup ∧ [e,r,u,d].Pairwise (fun x y => ¬ G.Adj x y)

set_option maxHeartbeats 1000000 in
/-- A maximal traversal with two nonempty arms. The replacement traversal
from h to k is required only inside H. In particular k need not see r. -/
theorem virtualContact
    (m : Omitted G H (A ∪ H ∪ B) D)
    (left : Route G A e l) (hub : Route G H h j) (right : Route G B r f)
    (ah : ∀ x ∈ A, x ∉ H) (ab : ∀ x ∈ A, x ∉ B) (bh : ∀ x ∈ B, x ∉ H)
    (lh : G.Adj l h) (jr : G.Adj j r)
    (replacement : Route G H h k) (tk : Touch G D k) (ta : Touch G D a)
    (cut : Split G A e l a u ∨ Split G B r f a u) (hd : d ∈ D) :
    Four G e r u d := by
  have P : Piece G H A e l := .outer left ah
  have Q : Piece G H B r f := .outer right bh
  have F := P.join (.hub hub) lh ah
  have J := P.join (.hub replacement) lh ah
  have dis : ∀ x ∈ A ∪ H, x ∉ B := by grind
  have nte := m.endFree (F.join Q jr dis)
  obtain ⟨ntr,er⟩ := m.guard J Q dis rfl tk
  have en := left.start
  have rn := right.start
  have dn := m.away d hd
  have ed : ¬ G.Adj e d := fun w => nte ⟨d,hd,w⟩
  have rd : ¬ G.Adj r d := fun w => ntr ⟨d,hd,w⟩
  rcases cut with ⟨X,Y,rfl,sep,L,au,M⟩ | ⟨X,Y,rfl,sep,M,au,R⟩
  · -- Left arm. The original traversal gives the guard for u.
    have U : Piece G H X e a := .outer L (by grind)
    have W : Piece G H Y u l := .outer M (by grind)
    have T := (W.join (.hub hub) lh (by grind)).join Q jr (by grind)
    obtain ⟨ntu,eu⟩ := m.guard U T (by grind) (by ext; grind) ta
    have ud : ¬ G.Adj u d := fun w => ntu ⟨d,hd,w⟩
    -- If r-u is an edge, traverse the replacement backwards after D.
    have ru : ¬ G.Adj r u := by
      intro edge
      have YK := W.join (.hub replacement) lh (by grind)
      have Z := YK.rev.join Q edge.symm (by grind)
      exact m.bridge U Z (by grind) (by ext; grind) ta tk
    have ex := L.start
    have uy := M.start
    constructor
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind
    · simp [er,eu,ed,ru,rd,ud]
  · -- Right arm. Its prefix is reversed to connect the two contacts.
    have W : Piece G H X r a := .outer M (by grind)
    have Z : Piece G H Y u f := .outer R (by grind)
    have T := F.join W jr (by grind)
    obtain ⟨ntu,eu⟩ := m.guard T Z (by grind) (by ext; grind) ta
    have ud : ¬ G.Adj u d := fun w => ntu ⟨d,hd,w⟩
    have ru : ¬ G.Adj r u := by
      intro edge
      exact m.bridge J (W.rev.join Z edge sep) dis rfl tk ta
    have rx := M.start
    have uy := R.start
    constructor
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind
    · simp [er,eu,ed,ru,rd,ud]
end Islands

