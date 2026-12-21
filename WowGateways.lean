import PaleClaw
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def SpanningMasks (B : V → V → Bool) (a b d : V) :=
  ∀ i ∈ [a,b,d], ∃ p, Gate B a b d p ∧ B p i = true

theorem thin_lift [Fintype V] [DecidableEq V] (g : Ground (adjBool G))
    (fr : Frame (adjBool G) c a b d r s)
    (reg : ∀ v, Quiet (adjBool G) a b d v → Regular (adjBool G) a b d v)
    (h : ¬ Positive (adjBool G) c a b d ∨ ¬ SpanningMasks (adjBool G) a b d) :
    Traceable G := by
  classical
  by_cases pos : Positive (adjBool G) c a b d
  swap
  · exact colors_lift g fr reg (.inr pos)
  have off := h.resolve_left (not_not.mpr pos)
  unfold SpanningMasks at off
  push Not at off
  obtain ⟨u,l,n⟩ := off
  have comp : Compatible (adjBool G) c a b d := ⟨pos,u,l,fun _ f => Bool.eq_false_iff.mpr (n _ f)⟩
  obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
  obtain ⟨C,A,D,E,rfl,rfl,rfl,rfl,m⟩ := reduceDocks g fr reg (K := K) k
  exact traceable_of_retained G g reg K k.1 (m.compatiblePath (subCompatible G comp))

#print axioms thin_lift
end Wow199.Isle

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.Five Wow199.Isle
variable {V : Type} [Fintype V] [DecidableEq V]

theorem conjecture199_kappaThree_gateways (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    {c a b d r s : V}
    (f : Fork (adjBool G) c a b d)
    (u : Quiet (adjBool G) a b d r) (v : Quiet (adjBool G) a b d s)
    (diff : ¬ Section (adjBool G) a b d r s)
    (reg : ∀ x, Quiet (adjBool G) a b d x → Regular (adjBool G) a b d x)
    (kind : OneMask (adjBool G) a b d ∨ ¬ Positive (adjBool G) c a b d ∨
      ¬ SpanningMasks (adjBool G) a b d) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  rcases residual_isles G hk hTree with t|⟨no,_⟩
  · exact t
  have g : Ground (adjBool G) := ⟨adjBool_symm G,adjBool_loop G,
    sixTreeFree_of_largest_le_five G (by omega),
    fun y l k => no y l ((isStar_bool_iff G y l 4).mp k),
    avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)⟩
  rcases kind with e|e
  · exact colors_lift g (g.framing f u v diff) reg (.inl e)
  · exact thin_lift g (g.framing f u v diff) reg e

#print axioms conjecture199_kappaThree_gateways
end Wow199.MathlibBridge
