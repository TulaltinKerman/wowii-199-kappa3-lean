import ForceConflict
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


variable {K : Set V} {i j k : K}

theorem restoreConflict (G : SimpleGraph V)
    (sel : Selection (adjBool G) i.val j.val k.val K)
    (h : ConflictAt (adjBool (G.induce K)) i j k) :
    ConflictAt (adjBool G) i.val j.val k.val := by
  obtain ⟨p,q,r,t,e,f,n,hp,ra,rb,rd,pr⟩ := h
  have ne : q ≠ t := fun z => n (z ▸ (show Section (adjBool (G.induce K)) i j k q q from .refl _ e.1))
  refine ⟨p.val,q.val,r.val,t.val,subEntry G e,subEntry G f,
    fun z => ne (Subtype.ext (sel.2 _ _ z q.property t.property)),?_⟩
  simpa only [Solo,subedge] using And.intro hp (And.intro ra (And.intro rb (And.intro rd pr)))

theorem turnSelection (sel : Selection B a b d K) : Selection B b d a K := by
  refine ⟨⟨fun _ e => sel.1.1 _ (fun z => e (rotateQ z)),?_⟩,?_⟩
  · intro i h
    obtain ⟨v,k,l⟩ := sel.1.2 i (rotateQ (rotateQ h))
    exact ⟨v,rotateR k,l⟩
  · intro x y e
    exact sel.2 x y (rotateR (rotateR e))

variable [Fintype V] [DecidableEq V]

theorem conflict_lift (g : Ground (adjBool G)) (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : ¬ ConflictPair (adjBool G) a b d) : Traceable G := by
  classical
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  apply traceable_of_retained G g reg K k.1
  by_contra bad
  apply h
  rcases (m.obstructed bad).conflict with u|u|u
  · exact .inl (restoreConflict G k u)
  · exact .inr (.inl (restoreConflict G (turnSelection k) u))
  · exact .inr (.inr (restoreConflict G (turnSelection (turnSelection k)) u))

/-- Quantified over *every* compressed claw, in the same induced subgraph. -/
def AllConflicts (B : V → V → Bool) :=
  Stuck B ∧ ∀ c a b d, Docks B c a b d → Obstruction B c a b d

def ConflictRemnant (G : SimpleGraph V) :=
  ∃ (W : Type) (_ : Fintype W) (dec : DecidableEq W) (H : SimpleGraph W) (f : W → V),
    Function.Injective f ∧ (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) ∧
    ¬ @Traceable W dec H ∧ AllConflicts (adjBool H)

#print axioms conflict_lift
end Wow199.Isle

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.Five Wow199.Isle
variable {V : Type} [Fintype V] [DecidableEq V]

theorem conjecture199_kappaThree_noConflict (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c a b d r s : V}
    (f : Fork (adjBool G) c a b d)
    (u : Quiet (adjBool G) a b d r) (v : Quiet (adjBool G) a b d s)
    (diff : ¬ Section (adjBool G) a b d r s)
    (reg : ∀ x, Quiet (adjBool G) a b d x → Regular (adjBool G) a b d x)
    (kind : ¬ ConflictPair (adjBool G) a b d) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  rcases residual_isles G hk hTree with t|⟨no,_⟩
  · exact t
  have g : Ground (adjBool G) := ⟨adjBool_symm G,adjBool_loop G,
    sixTreeFree_of_largest_le_five G (by omega),
    fun y l k => no y l ((isStar_bool_iff G y l 4).mp k),
    avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)⟩
  exact conflict_lift g (g.framing f u v diff) reg kind

theorem residual_all_conflicts (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian) ∨ ConflictRemnant G := by
  rcases residual_all_claws G hk hTree with t|⟨W,inst,dec,H,f,inj,adj,bad,stuck⟩
  · exact .inl t
  exact .inr ⟨W,inst,dec,H,f,inj,adj,bad,stuck,fun _ _ _ _ m => m.obstructed bad⟩

#print axioms conjecture199_kappaThree_noConflict
#print axioms residual_all_conflicts
end Wow199.MathlibBridge
