import ConflictTable
namespace Wow199.Last
open Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r t x y : V}
set_option maxHeartbeats 19000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Frame8
variable (m : Frame8 B a b d c p q r t)
include m

private theorem pairs0 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k0)
    (hy : Row B a b d c p q r t y j) : legal .k0 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free n m.nbd m.eac (m.g.flip hx.ea) (m.g.flip hy.ea) m.eab m.ead (m.g.flip hx.ec) (m.g.flip hy.ec) (m.g.flip m.ebc) (m.g.flip m.edc) xy hx.eb hx.ed hy.eb hy.ed m.ebd).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip xy) hy.ea hy.ep hy.eb hy.ed hx.ea hx.ep hx.eb hx.ed m.eap m.eab m.ead (m.g.flip m.ebp) (m.g.flip m.edp) m.ebd).elim
  · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hy.eb) (m.g.flip hx.eb) (m.g.flip m.eab) m.ebp m.ebq (m.g.flip xy) hy.ea hy.ep hy.eq hx.ea hx.ep hx.eq m.eap m.eaq m.epq).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip hy.eb) (m.g.flip hx.eb) (m.g.flip m.eab) m.ebp (m.g.flip hy.er) (m.g.flip hx.er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip xy) hy.ea hy.ep hx.ea hx.ep m.eap).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbd hx.nq.symm (m.g.flip hy.ec) (m.g.flip m.ebc) (m.g.flip m.edc) m.ecq (m.g.flip hx.ec) hy.eb hy.ed hy.eq (m.g.flip xy) m.ebd m.ebq (m.g.flip hx.eb) m.edq (m.g.flip hx.ed) (m.g.flip hx.eq)).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip xy) hy.ea hy.ep hy.eb hy.ed hx.ea hx.ep hx.eb hx.ed m.eap m.eab m.ead (m.g.flip m.ebp) (m.g.flip m.edp) m.ebd).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.eb hy.ed hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.np.symm,(m.g.flip hx.ep)⟩⟩ hy.eb hy.ed hy.ep (m.g.flip xy)).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.eb hy.ed hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.np.symm,(m.g.flip hx.ep)⟩⟩ hy.eb hy.ed hy.ep (m.g.flip xy)).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbp,m.ebp⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.npt,m.ept⟩,⟨hx.np.symm,(m.g.flip hx.ep)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.eb hy.ep hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.ndp,m.edp⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨m.npt,m.ept⟩,⟨hx.np.symm,(m.g.flip hx.ep)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.ed hy.ep hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hy.ep hy.ea (m.g.flip xy) hy.eb hy.ed (m.g.flip m.eap) (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip hx.ea) m.eab m.ead hx.eb hx.ed m.ebd).elim
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.np.symm,(m.g.flip hx.ep)⟩⟩ hy.eb hy.ed hy.ep (m.g.flip xy)).elim

private theorem pairs1 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k1)
    (hy : Row B a b d c p q r t y j) : legal .k1 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd xy hx.ea hx.ep hx.eb hx.ed hy.ea hy.ep hy.eb hy.ed m.eap m.eab m.ead (m.g.flip m.ebp) (m.g.flip m.edp) m.ebd).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free n m.ebc m.ebp m.ebq (m.g.flip hx.eb) (m.g.flip hy.eb) m.ecp m.ecq (m.g.flip hx.ec) (m.g.flip hy.ec) m.epq (m.g.flip hx.ep) (m.g.flip hy.ep) (m.g.flip hx.eq) (m.g.flip hy.eq) xy).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hy.ea) (m.g.flip hx.ea) m.eab m.ear m.eat (m.g.flip xy) hy.eb hy.er hy.et hx.eb hx.er hx.et m.ebr m.ebt m.ert).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.ed hy.ep (m.g.flip xy) hy.eq (m.g.flip m.edc) m.ecp (m.g.flip hx.ec) m.ecq m.edp (m.g.flip hx.ed) m.edq (m.g.flip hx.ep) m.epq hx.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.eb hy.ep (m.g.flip xy) hy.eq (m.g.flip m.ebc) m.ecp (m.g.flip hx.ec) m.ecq m.ebp (m.g.flip hx.eb) m.ebq (m.g.flip hx.ep) m.epq hx.eq).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbd m.naq xy hx.eb hx.ed hx.ea hx.eq hy.eb hy.ed hy.ea hy.eq m.ebd (m.g.flip m.eab) m.ebq (m.g.flip m.ead) m.edq m.eaq).elim
  · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.ecr) (m.g.flip m.epr) (m.g.flip hy.er) (m.g.flip m.eqr) (m.g.flip hx.er) m.ecp (m.g.flip hy.ec) m.ecq (m.g.flip hx.ec) (m.g.flip hy.ep) m.epq (m.g.flip hx.ep) hy.eq (m.g.flip xy) (m.g.flip hx.eq)).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free xy hx.ep hx.er hx.eq hx.et hy.ep hy.er hy.eq hy.et m.epr m.epq m.ept (m.g.flip m.eqr) m.ert m.eqt).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hx.nt.symm hy.ec hy.ep hy.eq hy.et (m.g.flip xy) m.ecp m.ecq m.ect (m.g.flip hx.ec) m.epq m.ept (m.g.flip hx.ep) m.eqt (m.g.flip hx.eq) (m.g.flip hx.et)).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free xy hx.ep hx.er hx.eq hx.et hy.ep hy.er hy.eq hy.et m.epr m.epq m.ept (m.g.flip m.eqr) m.ert m.eqt).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hy.eb (m.g.flip xy) hy.ed hy.ea hy.et (m.g.flip hx.eb) m.ebd (m.g.flip m.eab) m.ebt hx.ed hx.ea hx.et (m.g.flip m.ead) m.edt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.et) (m.g.flip m.ept) (m.g.flip hx.et) (m.g.flip m.eqt) (m.g.flip m.edt) hy.ep (m.g.flip xy) hy.eq hy.ed (m.g.flip hx.ep) m.epq (m.g.flip m.edp) hx.eq hx.ed (m.g.flip m.edq)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hy.ed (m.g.flip xy) hy.eb hy.ea hy.et (m.g.flip hx.ed) (m.g.flip m.ebd) (m.g.flip m.ead) m.edt hx.eb hx.ea hx.et (m.g.flip m.eab) m.ebt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.et) (m.g.flip m.ept) (m.g.flip hx.et) (m.g.flip m.eqt) (m.g.flip m.ebt) hy.ep (m.g.flip xy) hy.eq hy.eb (m.g.flip hx.ep) m.epq (m.g.flip m.ebp) hx.eq hx.eb (m.g.flip m.ebq)).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free xy hx.ep hx.er hx.ea hx.et hy.ep hy.er hy.ea hy.et m.epr (m.g.flip m.eap) m.ept (m.g.flip m.ear) m.ert m.eat).elim

private theorem pairs2 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k2)
    (hy : Row B a b d c p q r t y j) : legal .k2 j (B x y) = true := by
  cases j
  · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hx.ea) (m.g.flip hy.ea) m.eab m.ear m.eat xy hx.eb hx.er hx.et hy.eb hy.er hy.et m.ebr m.ebt m.ert).elim
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨n,xy⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip hx.ec) (m.g.flip hy.ec)).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip hy.er) (m.g.flip hx.er) (m.g.flip m.ear) (m.g.flip m.edr) m.ert (m.g.flip xy) hy.ea hy.ed hy.et hx.ea hx.ed hx.et m.ead m.eat m.edt).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip hy.er) (m.g.flip hx.er) (m.g.flip m.ear) (m.g.flip m.ebr) m.ert (m.g.flip xy) hy.ea hy.eb hy.et hx.ea hx.eb hx.et m.eab m.eat m.ebt).elim
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨n,xy⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip hx.ec) (m.g.flip hy.ec)).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip xy) hy.ep hy.eq hy.eb hy.ed hx.ep hx.eq hx.eb hx.ed m.epq (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.eb hy.ed hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free hx.nq.symm m.nbd (m.g.flip hy.ep) m.epq (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip m.edp) hy.eq (m.g.flip xy) hy.eb hy.ed (m.g.flip hx.eq) (m.g.flip m.ebq) (m.g.flip m.edq) hx.eb hx.ed m.ebd).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.eb hy.ed hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free hx.nq.symm m.nbd (m.g.flip hy.ep) m.epq (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip m.edp) hy.eq (m.g.flip xy) hy.eb hy.ed (m.g.flip hx.eq) (m.g.flip m.ebq) (m.g.flip m.edq) hx.eb hx.ed m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free hx.nq.symm m.nbt (m.g.flip hy.ep) m.epq (m.g.flip hx.ep) (m.g.flip m.ebp) m.ept hy.eq (m.g.flip xy) hy.eb hy.et (m.g.flip hx.eq) (m.g.flip m.ebq) m.eqt hx.eb hx.et m.ebt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hx.nq.symm (m.g.flip hy.ep) m.epr (m.g.flip m.ebp) m.epq (m.g.flip hx.ep) hy.er hy.eb hy.eq (m.g.flip xy) (m.g.flip m.ebr) (m.g.flip m.eqr) (m.g.flip hx.er) m.ebq (m.g.flip hx.eb) (m.g.flip hx.eq)).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndq,m.edq⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nq.symm,(m.g.flip hx.eq)⟩⟩ hy.eb hy.ed hy.eq (m.g.flip xy)).elim

private theorem pairs3 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k3)
    (hy : Row B a b d c p q r t y j) : legal .k3 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hx.eb) (m.g.flip hy.eb) (m.g.flip m.eab) m.ebp m.ebq xy hx.ea hx.ep hx.eq hy.ea hy.ep hy.eq m.eap m.eaq m.epq).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.ed hx.ep xy hx.eq (m.g.flip m.edc) m.ecp (m.g.flip hy.ec) m.ecq m.edp (m.g.flip hy.ed) m.edq (m.g.flip hy.ep) m.epq hy.eq).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip hx.er) (m.g.flip hy.er) (m.g.flip m.ear) (m.g.flip m.edr) m.ert xy hx.ea hx.ed hx.et hy.ea hy.ed hy.et m.ead m.eat m.edt).elim
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.nad,m.ead⟩,⟨hx.na.symm,(m.g.flip hx.ea)⟩,⟨hy.na.symm,(m.g.flip hy.ea)⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨n,xy⟩⟩ (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip hx.ec) (m.g.flip hy.ec)).elim
    · rfl
  · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq (m.g.flip xy) hy.er hy.ed hy.ea hy.eq hx.er hx.ed hx.ea hx.eq (m.g.flip m.edr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.ead) m.edq m.eaq).elim
  · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.ep xy hx.eq hx.et m.ecp (m.g.flip hy.ec) m.ecq m.ect (m.g.flip hy.ep) m.epq m.ept hy.eq hy.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.ed) (m.g.flip m.ebd) m.edp (m.g.flip hx.ed) m.edq hy.eb hy.ep (m.g.flip xy) hy.eq m.ebp (m.g.flip hx.eb) m.ebq (m.g.flip hx.ep) m.epq hx.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.ep xy hx.eq hx.et m.ecp (m.g.flip hy.ec) m.ecq m.ect (m.g.flip hy.ep) m.epq m.ept hy.eq hy.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.ed) (m.g.flip m.ebd) m.edp (m.g.flip hx.ed) m.edq hy.eb hy.ep (m.g.flip xy) hy.eq m.ebp (m.g.flip hx.eb) m.ebq (m.g.flip hx.ep) m.epq hx.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.et) (m.g.flip m.ebt) (m.g.flip m.ept) (m.g.flip hx.et) (m.g.flip m.eqt) hy.eb hy.ep (m.g.flip xy) hy.eq m.ebp (m.g.flip hx.eb) m.ebq (m.g.flip hx.ep) m.epq hx.eq).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨hx.na.symm,(m.g.flip hx.ea)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.ea hy.ed hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.ed) (m.g.flip m.ebd) m.edp (m.g.flip hx.ed) (m.g.flip m.ead) hy.eb hy.ep (m.g.flip xy) hy.ea m.ebp (m.g.flip hx.eb) (m.g.flip m.eab) (m.g.flip hx.ep) (m.g.flip m.eap) hx.ea).elim
    · rfl

private theorem pairs4 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k4)
    (hy : Row B a b d c p q r t y j) : legal .k4 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip hx.eb) (m.g.flip hy.eb) (m.g.flip m.eab) m.ebp (m.g.flip hx.er) (m.g.flip hy.er) (m.g.flip m.ear) (m.g.flip m.epr) xy hx.ea hx.ep hy.ea hy.ep m.eap).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.eb hx.ep xy hx.eq (m.g.flip m.ebc) m.ecp (m.g.flip hy.ec) m.ecq m.ebp (m.g.flip hy.eb) m.ebq (m.g.flip hy.ep) m.epq hy.eq).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip hx.er) (m.g.flip hy.er) (m.g.flip m.ear) (m.g.flip m.ebr) m.ert xy hx.ea hx.eb hx.et hy.ea hy.eb hy.et m.eab m.eat m.ebt).elim
  · rfl
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨hx.na.symm,(m.g.flip hx.ea)⟩,⟨hy.na.symm,(m.g.flip hy.ea)⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨n,xy⟩⟩ (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip hx.ec) (m.g.flip hy.ec)).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq (m.g.flip xy) hy.er hy.eb hy.ea hy.eq hx.er hx.eb hx.ea hx.eq (m.g.flip m.ebr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.eab) m.ebq m.eaq).elim
  · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.ep xy hx.eq hx.et m.ecp (m.g.flip hy.ec) m.ecq m.ect (m.g.flip hy.ep) m.epq m.ept hy.eq hy.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.eb) m.ebd m.ebp (m.g.flip hx.eb) m.ebq hy.ed hy.ep (m.g.flip xy) hy.eq m.edp (m.g.flip hx.ed) m.edq (m.g.flip hx.ep) m.epq hx.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.ep xy hx.eq hx.et m.ecp (m.g.flip hy.ec) m.ecq m.ect (m.g.flip hy.ep) m.epq m.ept hy.eq hy.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.eb) m.ebd m.ebp (m.g.flip hx.eb) m.ebq hy.ed hy.ep (m.g.flip xy) hy.eq m.edp (m.g.flip hx.ed) m.edq (m.g.flip hx.ep) m.epq hx.eq).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nat,m.eat⟩,⟨hx.na.symm,(m.g.flip hx.ea)⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.ea hy.eb hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hx.nb.symm (m.g.flip hy.er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip m.ebr) (m.g.flip hx.er) hy.ep hy.eq hy.eb (m.g.flip xy) m.epq (m.g.flip m.ebp) (m.g.flip hx.ep) (m.g.flip m.ebq) (m.g.flip hx.eq) (m.g.flip hx.eb)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.eb) m.ebd m.ebp (m.g.flip hx.eb) (m.g.flip m.eab) hy.ed hy.ep (m.g.flip xy) hy.ea m.edp (m.g.flip hx.ed) (m.g.flip m.ead) (m.g.flip hx.ep) (m.g.flip m.eap) hx.ea).elim
    · rfl

private theorem pairs5 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k5)
    (hy : Row B a b d c p q r t y j) : legal .k5 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbd hy.nq.symm (m.g.flip hx.ec) (m.g.flip m.ebc) (m.g.flip m.edc) m.ecq (m.g.flip hy.ec) hx.eb hx.ed hx.eq xy m.ebd m.ebq (m.g.flip hy.eb) m.edq (m.g.flip hy.ed) (m.g.flip hy.eq)).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.naq m.nbd xy hx.ea hx.eq hx.eb hx.ed hy.ea hy.eq hy.eb hy.ed m.eaq m.eab m.ead (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨n,xy⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip hx.ec) (m.g.flip hy.ec)).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq xy hx.er hx.ed hx.ea hx.eq hy.er hy.ed hy.ea hy.eq (m.g.flip m.edr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.ead) m.edq m.eaq).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq xy hx.er hx.eb hx.ea hx.eq hy.er hy.eb hy.ea hy.eq (m.g.flip m.ebr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.eab) m.ebq m.eaq).elim
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨n,xy⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip hx.ec) (m.g.flip hy.ec)).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.naq m.nbd xy hx.ea hx.eq hx.eb hx.ed hy.ea hy.eq hy.eb hy.ed m.eaq m.eab m.ead (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.eb hy.ed hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hy.ea (m.g.flip xy) hy.eq hy.eb hy.ed (m.g.flip hx.ea) m.eaq m.eab m.ead hx.eq hx.eb hx.ed (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip hx.eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip hx.ed)⟩,⟨hx.nt.symm,(m.g.flip hx.et)⟩⟩ hy.eb hy.ed hy.et (m.g.flip xy)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hy.ea (m.g.flip xy) hy.eq hy.eb hy.ed (m.g.flip hx.ea) m.eaq m.eab m.ead hx.eq hx.eb hx.ed (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt hy.ea (m.g.flip xy) hy.eq hy.eb hy.et (m.g.flip hx.ea) m.eaq m.eab m.eat hx.eq hx.eb hx.et (m.g.flip m.ebq) m.eqt m.ebt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip hy.eb) (m.g.flip m.eab) (m.g.flip hx.eb) m.ebq (m.g.flip hy.er) (m.g.flip m.ear) (m.g.flip hx.er) (m.g.flip m.eqr) hy.ea (m.g.flip xy) hy.eq (m.g.flip hx.ea) m.eaq hx.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hy.eq (m.g.flip xy) hy.ea hy.eb hy.ed (m.g.flip hx.eq) (m.g.flip m.eaq) (m.g.flip m.ebq) (m.g.flip m.edq) hx.ea hx.eb hx.ed m.eab m.ead m.ebd).elim
    · rfl

private theorem pairs6 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k6)
    (hy : Row B a b d c p q r t y j) : legal .k6 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd xy hx.ea hx.ep hx.eb hx.ed hy.ea hy.ep hy.eb hy.ed m.eap m.eab m.ead (m.g.flip m.ebp) (m.g.flip m.edp) m.ebd).elim
  · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd xy hx.ep hx.eq hx.eb hx.ed hy.ep hy.eq hy.eb hy.ed m.epq (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
  · rfl
  · rfl
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbd m.naq xy hx.eb hx.ed hx.ea hx.eq hy.eb hy.ed hy.ea hy.eq m.ebd (m.g.flip m.eab) m.ebq (m.g.flip m.ead) m.edq m.eaq).elim
  · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.ep xy hx.eq hx.et m.ecp (m.g.flip hy.ec) m.ecq m.ect (m.g.flip hy.ep) m.epq m.ept hy.eq hy.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hx.nt.symm (m.g.flip hy.er) (m.g.flip m.epr) (m.g.flip m.eqr) m.ert (m.g.flip hx.er) hy.ep hy.eq hy.et (m.g.flip xy) m.epq m.ept (m.g.flip hx.ep) m.eqt (m.g.flip hx.eq) (m.g.flip hx.et)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hx.ec hx.ep xy hx.eq hx.et m.ecp (m.g.flip hy.ec) m.ecq m.ect (m.g.flip hy.ep) m.epq m.ept hy.eq hy.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hx.nt.symm (m.g.flip hy.er) (m.g.flip m.epr) (m.g.flip m.eqr) m.ert (m.g.flip hx.er) hy.ep hy.eq hy.et (m.g.flip xy) m.epq m.ept (m.g.flip hx.ep) m.eqt (m.g.flip hx.eq) (m.g.flip hx.et)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hy.eb (m.g.flip xy) hy.ed hy.ea hy.et (m.g.flip hx.eb) m.ebd (m.g.flip m.eab) m.ebt hx.ed hx.ea hx.et (m.g.flip m.ead) m.edt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.et) (m.g.flip m.ept) (m.g.flip hx.et) (m.g.flip m.eqt) (m.g.flip m.edt) hy.ep (m.g.flip xy) hy.eq hy.ed (m.g.flip hx.ep) m.epq (m.g.flip m.edp) hx.eq hx.ed (m.g.flip m.edq)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hy.ed (m.g.flip xy) hy.eb hy.ea hy.et (m.g.flip hx.ed) (m.g.flip m.ebd) (m.g.flip m.ead) m.edt hx.eb hx.ea hx.et (m.g.flip m.eab) m.ebt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hy.et) (m.g.flip m.ept) (m.g.flip hx.et) (m.g.flip m.eqt) (m.g.flip m.ebt) hy.ep (m.g.flip xy) hy.eq hy.eb (m.g.flip hx.ep) m.epq (m.g.flip m.ebp) hx.eq hx.eb (m.g.flip m.ebq)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hx.nt.symm (m.g.flip hy.er) (m.g.flip m.epr) (m.g.flip m.ear) m.ert (m.g.flip hx.er) hy.ep hy.ea hy.et (m.g.flip xy) (m.g.flip m.eap) m.ept (m.g.flip hx.ep) m.eat (m.g.flip hx.ea) (m.g.flip hx.et)).elim
    · rfl

private theorem pairs7 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k7)
    (hy : Row B a b d c p q r t y j) : legal .k7 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.eb hx.ed hx.et xy).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.ecr) (m.g.flip m.epr) (m.g.flip hx.er) (m.g.flip m.eqr) (m.g.flip hy.er) m.ecp (m.g.flip hx.ec) m.ecq (m.g.flip hy.ec) (m.g.flip hx.ep) m.epq (m.g.flip hy.ep) hx.eq xy (m.g.flip hy.eq)).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.eb hx.ed hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.ep (m.g.flip xy) hy.eq hy.et m.ecp (m.g.flip hx.ec) m.ecq m.ect (m.g.flip hx.ep) m.epq m.ept hx.eq hx.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.ep (m.g.flip xy) hy.eq hy.et m.ecp (m.g.flip hx.ec) m.ecq m.ect (m.g.flip hx.ep) m.epq m.ept hx.eq hx.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.eb hx.ed hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.ep (m.g.flip xy) hy.eq hy.et m.ecp (m.g.flip hx.ec) m.ecq m.ect (m.g.flip hx.ep) m.epq m.ept hx.eq hx.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.nar,m.ear⟩,⟨hx.na.symm,(m.g.flip hx.ea)⟩,⟨hy.na.symm,(m.g.flip hy.ea)⟩,⟨hx.nr.symm,(m.g.flip hx.er)⟩,⟨hy.nr.symm,(m.g.flip hy.er)⟩,⟨n,xy⟩⟩ (m.g.flip m.eac) m.ecr (m.g.flip hx.ec) (m.g.flip hy.ec)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hy.eq) (m.g.flip m.ebq) (m.g.flip hx.eq) m.eqt (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip hx.ep) m.ept hy.eb (m.g.flip xy) hy.et (m.g.flip hx.eb) m.ebt hx.et).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hy.eq) (m.g.flip m.ebq) (m.g.flip hx.eq) m.eqt (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip hx.ep) m.ept hy.eb (m.g.flip xy) hy.et (m.g.flip hx.eb) m.ebt hx.et).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hx.ed) (m.g.flip m.ebd) (m.g.flip hy.ed) m.edp m.edq hx.eb xy hx.ep hx.eq (m.g.flip hy.eb) m.ebp m.ebq hy.ep hy.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hx.eb) m.ebd (m.g.flip hy.eb) m.ebp m.ebq hx.ed xy hx.ep hx.eq (m.g.flip hy.ed) m.edp m.edq hy.ep hy.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip hy.ea) m.eab (m.g.flip hx.ea) m.eat (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip hx.ep) m.ept hy.eb (m.g.flip xy) hy.et (m.g.flip hx.eb) m.ebt hx.et).elim
    · rfl

private theorem pairs8 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k8)
    (hy : Row B a b d c p q r t y j) : legal .k8 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndp,m.edp⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.np.symm,(m.g.flip hy.ep)⟩⟩ hx.eb hx.ed hx.ep xy).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip xy) hy.ep hy.er hy.eq hy.et hx.ep hx.er hx.eq hx.et m.epr m.epq m.ept (m.g.flip m.eqr) m.ert m.eqt).elim
  · cases xy : B x y
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free hy.nq.symm m.nbd (m.g.flip hx.ep) m.epq (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip m.edp) hx.eq xy hx.eb hx.ed (m.g.flip hy.eq) (m.g.flip m.ebq) (m.g.flip m.edq) hy.eb hy.ed m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.ed) (m.g.flip m.ebd) m.edp (m.g.flip hy.ed) m.edq hx.eb hx.ep xy hx.eq m.ebp (m.g.flip hy.eb) m.ebq (m.g.flip hy.ep) m.epq hy.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.eb) m.ebd m.ebp (m.g.flip hy.eb) m.ebq hx.ed hx.ep xy hx.eq m.edp (m.g.flip hy.ed) m.edq (m.g.flip hy.ep) m.epq hy.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hx.ea xy hx.eq hx.eb hx.ed (m.g.flip hy.ea) m.eaq m.eab m.ead hy.eq hy.eb hy.ed (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hy.nt.symm (m.g.flip hx.er) (m.g.flip m.epr) (m.g.flip m.eqr) m.ert (m.g.flip hy.er) hx.ep hx.eq hx.et xy m.epq m.ept (m.g.flip hy.ep) m.eqt (m.g.flip hy.eq) (m.g.flip hy.et)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip m.ebq) (m.g.flip hy.eq) m.eqt (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip hy.ep) m.ept hx.eb xy hx.et (m.g.flip hy.eb) m.ebt hy.et).elim
    · rfl
  · cases xy : B x y
    · exact (m.g.noStar ⟨⟨m.ncq,m.ecq⟩,⟨hx.nc.symm,(m.g.flip hx.ec)⟩,⟨hy.nc.symm,(m.g.flip hy.ec)⟩,⟨hx.nq.symm,(m.g.flip hx.eq)⟩,⟨hy.nq.symm,(m.g.flip hy.eq)⟩,⟨n,xy⟩⟩ (m.g.flip m.ecp) m.epq (m.g.flip hx.ep) (m.g.flip hy.ep)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip m.ebq) (m.g.flip hy.eq) m.eqt (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip hy.ep) m.ept hx.eb xy hx.et (m.g.flip hy.eb) m.ebt hy.et).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) (m.g.flip m.edq) m.eqt (m.g.flip hx.ep) (m.g.flip hy.ep) (m.g.flip m.edp) m.ept xy hx.ed hx.et hy.ed hy.et m.edt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) (m.g.flip m.ebq) m.eqt (m.g.flip hx.ep) (m.g.flip hy.ep) (m.g.flip m.ebp) m.ept xy hx.eb hx.et hy.eb hy.et m.ebt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.ert) (m.g.flip hx.et) (m.g.flip hy.et) (m.g.flip m.eat) (m.g.flip m.eqt) (m.g.flip hx.er) (m.g.flip hy.er) (m.g.flip m.ear) (m.g.flip m.eqr) xy hx.ea hx.eq hy.ea hy.eq m.eaq).elim
    · rfl

private theorem pairs9 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k9)
    (hy : Row B a b d c p q r t y j) : legal .k9 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.eb hx.ed hx.et xy).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hy.nt.symm hx.ec hx.ep hx.eq hx.et xy m.ecp m.ecq m.ect (m.g.flip hy.ec) m.epq m.ept (m.g.flip hy.ep) m.eqt (m.g.flip hy.eq) (m.g.flip hy.et)).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.eb hx.ed hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.ep (m.g.flip xy) hy.eq hy.et m.ecp (m.g.flip hx.ec) m.ecq m.ect (m.g.flip hx.ep) m.epq m.ept hx.eq hx.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.ep (m.g.flip xy) hy.eq hy.et m.ecp (m.g.flip hx.ec) m.ecq m.ect (m.g.flip hx.ep) m.epq m.ept hx.eq hx.et m.eqt).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.eb hx.ed hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free hy.ec hy.ep (m.g.flip xy) hy.eq hy.et m.ecp (m.g.flip hx.ec) m.ecq m.ect (m.g.flip hx.ep) m.epq m.ept hx.eq hx.et m.eqt).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hy.eq) (m.g.flip m.ebq) (m.g.flip hx.eq) m.eqt (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip hx.ep) m.ept hy.eb (m.g.flip xy) hy.et (m.g.flip hx.eb) m.ebt hx.et).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hy.eq) (m.g.flip m.ebq) (m.g.flip hx.eq) m.eqt (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip hx.ep) m.ept hy.eb (m.g.flip xy) hy.et (m.g.flip hx.eb) m.ebt hx.et).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hx.ed) (m.g.flip m.ebd) (m.g.flip hy.ed) m.edp m.edq hx.eb xy hx.ep hx.eq (m.g.flip hy.eb) m.ebp m.ebq hy.ep hy.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hx.eb) m.ebd (m.g.flip hy.eb) m.ebp m.ebq hx.ed xy hx.ep hx.eq (m.g.flip hy.ed) m.edp m.edq hy.ep hy.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip hy.ea) m.eab (m.g.flip hx.ea) m.eat (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip hx.ep) m.ept hy.eb (m.g.flip xy) hy.et (m.g.flip hx.eb) m.ebt hx.et).elim
    · rfl

private theorem pairs10 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k10)
    (hy : Row B a b d c p q r t y j) : legal .k10 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndp,m.edp⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.np.symm,(m.g.flip hy.ep)⟩⟩ hx.eb hx.ed hx.ep xy).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip xy) hy.ep hy.er hy.eq hy.et hx.ep hx.er hx.eq hx.et m.epr m.epq m.ept (m.g.flip m.eqr) m.ert m.eqt).elim
  · cases xy : B x y
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free hy.nq.symm m.nbd (m.g.flip hx.ep) m.epq (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip m.edp) hx.eq xy hx.eb hx.ed (m.g.flip hy.eq) (m.g.flip m.ebq) (m.g.flip m.edq) hy.eb hy.ed m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.ed) (m.g.flip m.ebd) m.edp (m.g.flip hy.ed) m.edq hx.eb hx.ep xy hx.eq m.ebp (m.g.flip hy.eb) m.ebq (m.g.flip hy.ep) m.epq hy.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.eb) m.ebd m.ebp (m.g.flip hy.eb) m.ebq hx.ed hx.ep xy hx.eq m.edp (m.g.flip hy.ed) m.edq (m.g.flip hy.ep) m.epq hy.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hx.ea xy hx.eq hx.eb hx.ed (m.g.flip hy.ea) m.eaq m.eab m.ead hy.eq hy.eb hy.ed (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hy.nt.symm (m.g.flip hx.er) (m.g.flip m.epr) (m.g.flip m.eqr) m.ert (m.g.flip hy.er) hx.ep hx.eq hx.et xy m.epq m.ept (m.g.flip hy.ep) m.eqt (m.g.flip hy.eq) (m.g.flip hy.et)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip m.ebq) (m.g.flip hy.eq) m.eqt (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip hy.ep) m.ept hx.eb xy hx.et (m.g.flip hy.eb) m.ebt hy.et).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip m.ebq) (m.g.flip hy.eq) m.eqt (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip hy.ep) m.ept hx.eb xy hx.et (m.g.flip hy.eb) m.ebt hy.et).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) (m.g.flip m.edq) m.eqt (m.g.flip hx.ep) (m.g.flip hy.ep) (m.g.flip m.edp) m.ept xy hx.ed hx.et hy.ed hy.et m.edt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) (m.g.flip m.ebq) m.eqt (m.g.flip hx.ep) (m.g.flip hy.ep) (m.g.flip m.ebp) m.ept xy hx.eb hx.et hy.eb hy.et m.ebt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.ert) (m.g.flip hx.et) (m.g.flip hy.et) (m.g.flip m.eat) (m.g.flip m.eqt) (m.g.flip hx.er) (m.g.flip hy.er) (m.g.flip m.ear) (m.g.flip m.eqr) xy hx.ea hx.eq hy.ea hy.eq m.eaq).elim
    · rfl

private theorem pairs11 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k11)
    (hy : Row B a b d c p q r t y j) : legal .k11 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbp,m.ebp⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.npt,m.ept⟩,⟨hy.np.symm,(m.g.flip hy.ep)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.eb hx.ep hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hx.eb xy hx.ed hx.ea hx.et (m.g.flip hy.eb) m.ebd (m.g.flip m.eab) m.ebt hy.ed hy.ea hy.et (m.g.flip m.ead) m.edt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.et) (m.g.flip m.ept) (m.g.flip hy.et) (m.g.flip m.eqt) (m.g.flip m.edt) hx.ep xy hx.eq hx.ed (m.g.flip hy.ep) m.epq (m.g.flip m.edp) hy.eq hy.ed (m.g.flip m.edq)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free hy.nq.symm m.nbt (m.g.flip hx.ep) m.epq (m.g.flip hy.ep) (m.g.flip m.ebp) m.ept hx.eq xy hx.eb hx.et (m.g.flip hy.eq) (m.g.flip m.ebq) m.eqt hy.eb hy.et m.ebt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.et) (m.g.flip m.ebt) (m.g.flip m.ept) (m.g.flip hy.et) (m.g.flip m.eqt) hx.eb hx.ep xy hx.eq m.ebp (m.g.flip hy.eb) m.ebq (m.g.flip hy.ep) m.epq hy.eq).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nat,m.eat⟩,⟨hy.na.symm,(m.g.flip hy.ea)⟩,⟨m.nbt,m.ebt⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.ea hx.eb hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt hx.ea xy hx.eq hx.eb hx.et (m.g.flip hy.ea) m.eaq m.eab m.eat hy.eq hy.eb hy.et (m.g.flip m.ebq) m.eqt m.ebt).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hx.eb xy hx.ed hx.ea hx.et (m.g.flip hy.eb) m.ebd (m.g.flip m.eab) m.ebt hy.ed hy.ea hy.et (m.g.flip m.ead) m.edt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.et) (m.g.flip m.ept) (m.g.flip hy.et) (m.g.flip m.eqt) (m.g.flip m.edt) hx.ep xy hx.eq hx.ed (m.g.flip hy.ep) m.epq (m.g.flip m.edp) hy.eq hy.ed (m.g.flip m.edq)).elim
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hy.ed) (m.g.flip m.ebd) (m.g.flip hx.ed) m.edp m.edq hy.eb (m.g.flip xy) hy.ep hy.eq (m.g.flip hx.eb) m.ebp m.ebq hx.ep hx.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) m.eqt (m.g.flip m.edq) (m.g.flip hx.ep) (m.g.flip hy.ep) m.ept (m.g.flip m.edp) xy hx.et hx.ed hy.et hy.ed (m.g.flip m.edt)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hy.ed) (m.g.flip m.ebd) (m.g.flip hx.ed) m.edp m.edq hy.eb (m.g.flip xy) hy.ep hy.eq (m.g.flip hx.eb) m.ebp m.ebq hx.ep hx.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) m.eqt (m.g.flip m.edq) (m.g.flip hx.ep) (m.g.flip hy.ep) m.ept (m.g.flip m.edp) xy hx.et hx.ed hy.et hy.ed (m.g.flip m.edt)).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) (m.g.flip m.ebq) (m.g.flip m.edq) (m.g.flip hx.ep) (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip m.edp) xy hx.eb hx.ed hy.eb hy.ed m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndq hy.eb (m.g.flip xy) hy.ea hy.ed hy.eq (m.g.flip hx.eb) (m.g.flip m.eab) m.ebd m.ebq hx.ea hx.ed hx.eq m.ead m.eaq m.edq).elim
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nat m.ndq xy hx.ea hx.et hx.ed hx.eq hy.ea hy.et hy.ed hy.eq m.eat m.ead m.eaq (m.g.flip m.edt) (m.g.flip m.eqt) m.edq).elim

private theorem pairs12 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k12)
    (hy : Row B a b d c p q r t y j) : legal .k12 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.ndp,m.edp⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨m.npt,m.ept⟩,⟨hy.np.symm,(m.g.flip hy.ep)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.ed hx.ep hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hx.ed xy hx.eb hx.ea hx.et (m.g.flip hy.ed) (m.g.flip m.ebd) (m.g.flip m.ead) m.edt hy.eb hy.ea hy.et (m.g.flip m.eab) m.ebt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.et) (m.g.flip m.ept) (m.g.flip hy.et) (m.g.flip m.eqt) (m.g.flip m.ebt) hx.ep xy hx.eq hx.eb (m.g.flip hy.ep) m.epq (m.g.flip m.ebp) hy.eq hy.eb (m.g.flip m.ebq)).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hy.nq.symm (m.g.flip hx.ep) m.epr (m.g.flip m.ebp) m.epq (m.g.flip hy.ep) hx.er hx.eb hx.eq xy (m.g.flip m.ebr) (m.g.flip m.eqr) (m.g.flip hy.er) m.ebq (m.g.flip hy.eb) (m.g.flip hy.eq)).elim
    · rfl
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨hy.na.symm,(m.g.flip hy.ea)⟩,⟨m.ndt,m.edt⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nt.symm,(m.g.flip hy.et)⟩⟩ hx.ea hx.ed hx.et xy).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hy.nb.symm (m.g.flip hx.er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip m.ebr) (m.g.flip hy.er) hx.ep hx.eq hx.eb xy m.epq (m.g.flip m.ebp) (m.g.flip hy.ep) (m.g.flip m.ebq) (m.g.flip hy.eq) (m.g.flip hy.eb)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip hx.eb) (m.g.flip m.eab) (m.g.flip hy.eb) m.ebq (m.g.flip hx.er) (m.g.flip m.ear) (m.g.flip hy.er) (m.g.flip m.eqr) hx.ea xy hx.eq (m.g.flip hy.ea) m.eaq hy.eq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nat hx.ed xy hx.eb hx.ea hx.et (m.g.flip hy.ed) (m.g.flip m.ebd) (m.g.flip m.ead) m.edt hy.eb hy.ea hy.et (m.g.flip m.eab) m.ebt m.eat).elim
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.et) (m.g.flip m.ept) (m.g.flip hy.et) (m.g.flip m.eqt) (m.g.flip m.ebt) hx.ep xy hx.eq hx.eb (m.g.flip hy.ep) m.epq (m.g.flip m.ebp) hy.eq hy.eb (m.g.flip m.ebq)).elim
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hy.eb) m.ebd (m.g.flip hx.eb) m.ebp m.ebq hy.ed (m.g.flip xy) hy.ep hy.eq (m.g.flip hx.ed) m.edp m.edq hx.ep hx.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) m.eqt (m.g.flip m.ebq) (m.g.flip hx.ep) (m.g.flip hy.ep) m.ept (m.g.flip m.ebp) xy hx.et hx.eb hy.et hy.eb (m.g.flip m.ebt)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip hy.eb) m.ebd (m.g.flip hx.eb) m.ebp m.ebq hy.ed (m.g.flip xy) hy.ep hy.eq (m.g.flip hx.ed) m.edp m.edq hx.ep hx.eq m.epq).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) m.eqt (m.g.flip m.ebq) (m.g.flip hx.ep) (m.g.flip hy.ep) m.ept (m.g.flip m.ebp) xy hx.et hx.eb hy.et hy.eb (m.g.flip m.ebt)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip hx.eq) (m.g.flip hy.eq) (m.g.flip m.edq) (m.g.flip m.ebq) (m.g.flip hx.ep) (m.g.flip hy.ep) (m.g.flip m.edp) (m.g.flip m.ebp) xy hx.ed hx.eb hy.ed hy.eb (m.g.flip m.ebd)).elim
    · rfl
  · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbq hy.ed (m.g.flip xy) hy.ea hy.eb hy.eq (m.g.flip hx.ed) (m.g.flip m.ead) (m.g.flip m.ebd) m.edq hx.ea hx.eb hx.eq m.eab m.eaq m.ebq).elim
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nat m.nbq xy hx.ea hx.et hx.eb hx.eq hy.ea hy.et hy.eb hy.eq m.eat m.eab m.eaq (m.g.flip m.ebt) (m.g.flip m.eqt) m.ebq).elim

private theorem pairs13 {j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x .k13)
    (hy : Row B a b d c p q r t y j) : legal .k13 j (B x y) = true := by
  cases j
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hx.ep hx.ea xy hx.eb hx.ed (m.g.flip m.eap) (m.g.flip hy.ep) (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip hy.ea) m.eab m.ead hy.eb hy.ed m.ebd).elim
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndp,m.edp⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.np.symm,(m.g.flip hy.ep)⟩⟩ hx.eb hx.ed hx.ep xy).elim
  · cases xy : B x y
    · rfl
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip xy) hy.ep hy.er hy.ea hy.et hx.ep hx.er hx.ea hx.et m.epr (m.g.flip m.eap) m.ept (m.g.flip m.ear) m.ert m.eat).elim
  · cases xy : B x y
    · rfl
    · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨hy.nb.symm,(m.g.flip hy.eb)⟩,⟨m.ndq,m.edq⟩,⟨hy.nd.symm,(m.g.flip hy.ed)⟩,⟨hy.nq.symm,(m.g.flip hy.eq)⟩⟩ hx.eb hx.ed hx.eq xy).elim
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.ed) (m.g.flip m.ebd) m.edp (m.g.flip hy.ed) (m.g.flip m.ead) hx.eb hx.ep xy hx.ea m.ebp (m.g.flip hy.eb) (m.g.flip m.eab) (m.g.flip hy.ep) (m.g.flip m.eap) hy.ea).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip hx.eb) m.ebd m.ebp (m.g.flip hy.eb) (m.g.flip m.eab) hx.ed hx.ep xy hx.ea m.edp (m.g.flip hy.ed) (m.g.flip m.ead) (m.g.flip hy.ep) (m.g.flip m.eap) hy.ea).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd hx.eq xy hx.ea hx.eb hx.ed (m.g.flip hy.eq) (m.g.flip m.eaq) (m.g.flip m.ebq) (m.g.flip m.edq) hy.ea hy.eb hy.ed m.eab m.ead m.ebd).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hy.nt.symm (m.g.flip hx.er) (m.g.flip m.epr) (m.g.flip m.ear) m.ert (m.g.flip hy.er) hx.ep hx.ea hx.et xy (m.g.flip m.eap) m.ept (m.g.flip hy.ep) m.eat (m.g.flip hy.ea) (m.g.flip hy.et)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip hx.ea) m.eab (m.g.flip hy.ea) m.eat (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip hy.ep) m.ept hx.eb xy hx.et (m.g.flip hy.eb) m.ebt hy.et).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.ert) (m.g.flip hx.et) (m.g.flip hy.et) (m.g.flip m.eqt) (m.g.flip m.eat) (m.g.flip hx.er) (m.g.flip hy.er) (m.g.flip m.eqr) (m.g.flip m.ear) xy hx.eq hx.ea hy.eq hy.ea (m.g.flip m.eaq)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip hx.ea) m.eab (m.g.flip hy.ea) m.eat (m.g.flip hx.ep) (m.g.flip m.ebp) (m.g.flip hy.ep) m.ept hx.eb xy hx.et (m.g.flip hy.eb) m.ebt hy.et).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.ert) (m.g.flip hx.et) (m.g.flip hy.et) (m.g.flip m.eqt) (m.g.flip m.eat) (m.g.flip hx.er) (m.g.flip hy.er) (m.g.flip m.eqr) (m.g.flip m.ear) xy hx.eq hx.ea hy.eq hy.ea (m.g.flip m.eaq)).elim
    · rfl
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndq hx.eb xy hx.ea hx.ed hx.eq (m.g.flip hy.eb) (m.g.flip m.eab) m.ebd m.ebq hy.ea hy.ed hy.eq m.ead m.eaq m.edq).elim
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.ndq m.nat xy hx.ed hx.eq hx.ea hx.et hy.ed hy.eq hy.ea hy.et m.edq (m.g.flip m.ead) m.edt (m.g.flip m.eaq) m.eqt m.eat).elim
  · cases xy : B x y
    · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbq hx.ed xy hx.ea hx.eb hx.eq (m.g.flip hy.ed) (m.g.flip m.ead) (m.g.flip m.ebd) m.edq hy.ea hy.eb hy.eq m.eab m.eaq m.ebq).elim
    · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbq m.nat xy hx.eb hx.eq hx.ea hx.et hy.eb hy.eq hy.ea hy.et m.ebq (m.g.flip m.eab) m.ebt (m.g.flip m.eaq) m.eqt m.eat).elim
  · rfl

theorem pair {i j : Kind} (n : x ≠ y) (hx : Row B a b d c p q r t x i)
    (hy : Row B a b d c p q r t y j) : legal i j (B x y) = true := by
  cases i
  · exact m.pairs0 n hx hy
  · exact m.pairs1 n hx hy
  · exact m.pairs2 n hx hy
  · exact m.pairs3 n hx hy
  · exact m.pairs4 n hx hy
  · exact m.pairs5 n hx hy
  · exact m.pairs6 n hx hy
  · exact m.pairs7 n hx hy
  · exact m.pairs8 n hx hy
  · exact m.pairs9 n hx hy
  · exact m.pairs10 n hx hy
  · exact m.pairs11 n hx hy
  · exact m.pairs12 n hx hy
  · exact m.pairs13 n hx hy

#print axioms pair
end Frame8
end Wow199.Last
