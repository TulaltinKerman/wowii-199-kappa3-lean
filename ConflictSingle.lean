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

private theorem single1 (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False)
    (ea : B x a = true) (eb : B x b = false) (ed : B x d = false) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ec : B x c
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact ⟨.k0,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip m.eac) (m.g.flip ec) m.ect (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip ea) m.eat m.eab m.ead et eb ed (m.g.flip m.ebt) (m.g.flip m.edt) m.ebd).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.nt.symm,(m.g.flip et)⟩⟩ (m.g.flip m.ebr) (m.g.flip m.edr) m.ert (m.g.flip er)).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip m.eac) (m.g.flip ec) m.ect (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip ea) m.eat m.eab m.ead et eb ed (m.g.flip m.ebt) (m.g.flip m.edt) m.ebd).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip m.eac) (m.g.flip ec) m.ecq (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip ea) m.eaq m.eab m.ead eq eb ed (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.nt.symm,(m.g.flip et)⟩⟩ (m.g.flip m.ebr) (m.g.flip m.edr) m.ert (m.g.flip er)).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbd hx.nq.symm m.ecp (m.g.flip m.ebc) (m.g.flip m.edc) m.ecq (m.g.flip ec) (m.g.flip m.ebp) (m.g.flip m.edp) m.epq (m.g.flip ep) m.ebd m.ebq (m.g.flip eb) m.edq (m.g.flip ed) (m.g.flip eq)).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip m.eac) (m.g.flip ec) m.ect (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip ea) m.eat m.eab m.ead et eb ed (m.g.flip m.ebt) (m.g.flip m.edt) m.ebd).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.nt.symm,(m.g.flip et)⟩⟩ (m.g.flip m.ebr) (m.g.flip m.edr) m.ert (m.g.flip er)).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip m.eac) (m.g.flip ec) m.ect (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip ea) m.eat m.eab m.ead et eb ed (m.g.flip m.ebt) (m.g.flip m.edt) m.ebd).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip m.eac) (m.g.flip ec) m.ecq (m.g.flip m.ebc) (m.g.flip m.edc) (m.g.flip ea) m.eaq m.eab m.ead eq eb ed (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.nt.symm,(m.g.flip et)⟩⟩ (m.g.flip m.ebr) (m.g.flip m.edr) m.ert (m.g.flip er)).elim
          · exact (sep eq et).elim
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.np.symm,(m.g.flip ep)⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) m.ecp (m.g.flip ec)).elim
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.np.symm,(m.g.flip ep)⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) m.ecp (m.g.flip ec)).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.np.symm,(m.g.flip ep)⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) m.ecp (m.g.flip ec)).elim
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.np.symm,(m.g.flip ep)⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) m.ecp (m.g.flip ec)).elim
      · cases er : B x r
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.np.symm,(m.g.flip ep)⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) m.ecp (m.g.flip ec)).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndp,m.edp⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.np.symm,(m.g.flip ep)⟩⟩ (m.g.flip m.ebc) (m.g.flip m.edc) m.ecp (m.g.flip ec)).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact ⟨.k2,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd m.ert (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.ebr) (m.g.flip m.edr) (m.g.flip et) (m.g.flip m.eat) (m.g.flip m.ebt) (m.g.flip m.edt) ea eb ed m.eab m.ead m.ebd).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.nt.symm,(m.g.flip et)⟩⟩ (m.g.flip m.ebr) (m.g.flip m.edr) m.ert (m.g.flip er)).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip m.ebr) (m.g.flip m.edr) ep eq eb ed m.epq (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
      · cases er : B x r
        · cases et : B x t
          · exact ⟨.k5,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨hx.nb.symm,(m.g.flip eb)⟩,⟨m.ndt,m.edt⟩,⟨hx.nd.symm,(m.g.flip ed)⟩,⟨hx.nt.symm,(m.g.flip et)⟩⟩ (m.g.flip m.ebr) (m.g.flip m.edr) m.ert (m.g.flip er)).elim
          · exact (sep eq et).elim

private theorem single2 (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False)
    (ea : B x a = false) (eb : B x b = true) (ed : B x d = false) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ec : B x c
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.edc (m.g.flip m.ebd) m.edp (m.g.flip ed) m.edq (m.g.flip m.ebc) m.ecp (m.g.flip ec) m.ecq m.ebp (m.g.flip eb) m.ebq (m.g.flip ep) m.epq eq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebt (m.g.flip m.eab) m.ebd et ea ed (m.g.flip m.eat) (m.g.flip m.edt) m.ead).elim
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.edc (m.g.flip m.ebd) m.edp (m.g.flip ed) m.edq (m.g.flip m.ebc) m.ecp (m.g.flip ec) m.ecq m.ebp (m.g.flip eb) m.ebq (m.g.flip ep) m.epq eq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebt (m.g.flip m.eab) m.ebd et ea ed (m.g.flip m.eat) (m.g.flip m.edt) m.ead).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebq (m.g.flip m.eab) m.ebd eq ea ed (m.g.flip m.eaq) (m.g.flip m.edq) m.ead).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebq (m.g.flip m.eab) m.ebd eq ea ed (m.g.flip m.eaq) (m.g.flip m.edq) m.ead).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.eab m.ear m.ead (m.g.flip ep) (m.g.flip m.ebp) m.epr (m.g.flip m.edp) eb er ed m.ebr m.ebd (m.g.flip m.edr)).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebt (m.g.flip m.eab) m.ebd et ea ed (m.g.flip m.eat) (m.g.flip m.edt) m.ead).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq (m.g.flip ep) m.epr (m.g.flip m.edp) (m.g.flip m.eap) m.epq er ed ea eq (m.g.flip m.edr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.ead) m.edq m.eaq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebt (m.g.flip m.eab) m.ebd et ea ed (m.g.flip m.eat) (m.g.flip m.edt) m.ead).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebq (m.g.flip m.eab) m.ebd eq ea ed (m.g.flip m.eaq) (m.g.flip m.edq) m.ead).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nad (m.g.flip m.ebc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.edc) (m.g.flip eb) m.ebq (m.g.flip m.eab) m.ebd eq ea ed (m.g.flip m.eaq) (m.g.flip m.edq) m.ead).elim
          · exact (sep eq et).elim
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free ec ep er eq et m.ecp m.ecr m.ecq m.ect m.epr m.epq m.ept (m.g.flip m.eqr) m.ert m.eqt).elim
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.edc m.edp (m.g.flip ed) m.edq m.edt m.ecp (m.g.flip ec) m.ecq m.ect (m.g.flip ep) m.epq m.ept eq et m.eqt).elim
        · cases et : B x t
          · exact ⟨.k3,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.edc m.edp (m.g.flip ed) m.edq m.edt m.ecp (m.g.flip ec) m.ecq m.ect (m.g.flip ep) m.epq m.ept eq et m.eqt).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap m.eaq (m.g.flip ea) m.eab m.ear m.epq (m.g.flip ep) (m.g.flip m.ebp) m.epr (m.g.flip eq) (m.g.flip m.ebq) m.eqr eb er m.ebr).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap m.eaq (m.g.flip ea) m.ear m.ead m.epq (m.g.flip ep) m.epr (m.g.flip m.edp) (m.g.flip eq) m.eqr (m.g.flip m.edq) er ed (m.g.flip m.edr)).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.eab m.ear m.ead (m.g.flip ep) (m.g.flip m.ebp) m.epr (m.g.flip m.edp) eb er ed m.ebr m.ebd (m.g.flip m.edr)).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.eab m.ear m.ead (m.g.flip ep) (m.g.flip m.ebp) m.epr (m.g.flip m.edp) eb er ed m.ebr m.ebd (m.g.flip m.edr)).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq (m.g.flip ep) m.epr (m.g.flip m.edp) (m.g.flip m.eap) m.epq er ed ea eq (m.g.flip m.edr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.ead) m.edq m.eaq).elim
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.naq m.nbt (m.g.flip ep) (m.g.flip m.eap) m.epq (m.g.flip m.ebp) m.ept ea eq eb et m.eaq m.eab m.eat (m.g.flip m.ebq) m.eqt m.ebt).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.eab m.ear m.ead (m.g.flip ep) (m.g.flip m.ebp) m.epr (m.g.flip m.edp) eb er ed m.ebr m.ebd (m.g.flip m.edr)).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.ear) (m.g.flip m.edr) m.ert ep ea ed et (m.g.flip m.eap) (m.g.flip m.edp) m.ept m.ead m.eat m.edt).elim
          · exact (sep eq et).elim

private theorem single3 (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False)
    (ea : B x a = true) (eb : B x b = true) (ed : B x d = false) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ec : B x c
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) (m.g.flip m.ead) m.edp (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip eb) (m.g.flip m.eab) m.ebp ea ep m.eap).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) (m.g.flip m.ead) m.edp (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip eb) (m.g.flip m.eab) m.ebp ea ep m.eap).elim
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip ed) (m.g.flip m.ead) m.edp m.edq (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.eqr) ea ep eq m.eap m.eaq m.epq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt ea ep eq eb et m.eap m.eaq m.eab m.eat m.epq (m.g.flip m.ebp) m.ept (m.g.flip m.ebq) m.eqt m.ebt).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) (m.g.flip m.ead) m.edp (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip eb) (m.g.flip m.eab) m.ebp ea ep m.eap).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.edr) m.ert ea ep ed et m.eap m.ead m.eat (m.g.flip m.edp) m.ept m.edt).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.edr) m.ert (m.g.flip eb) (m.g.flip m.eab) m.ebd m.ebt ea ed et m.ead m.eat m.edt).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) m.edp m.edq (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip eb) m.ebp m.ebq ep eq m.epq).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip m.edr) m.ert ep eq ed et m.epq (m.g.flip m.edp) m.ept (m.g.flip m.edq) m.eqt m.edt).elim
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip m.ecq) (m.g.flip eq) (m.g.flip m.edq) m.eqt (m.g.flip m.ecp) (m.g.flip ep) (m.g.flip m.edp) m.ept (m.g.flip ec) (m.g.flip m.edc) m.ect ed et m.edt).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq eb er ed ea eq m.ebr m.ebd (m.g.flip m.eab) m.ebq (m.g.flip m.edr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.ead) m.edq m.eaq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.ndt m.naq (m.g.flip er) (m.g.flip m.edr) m.ert (m.g.flip m.ear) (m.g.flip m.eqr) ed et ea eq m.edt (m.g.flip m.ead) m.edq (m.g.flip m.eat) (m.g.flip m.eqt) m.eaq).elim
          · exact (sep eq et).elim
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) (m.g.flip m.ead) m.edp (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip eb) (m.g.flip m.eab) m.ebp ea ep m.eap).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) (m.g.flip m.ead) m.edp (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip eb) (m.g.flip m.eab) m.ebp ea ep m.eap).elim
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip ed) (m.g.flip m.ead) m.edp m.edq (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.eqr) ea ep eq m.eap m.eaq m.epq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt ea ep eq eb et m.eap m.eaq m.eab m.eat m.epq (m.g.flip m.ebp) m.ept (m.g.flip m.ebq) m.eqt m.ebt).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) (m.g.flip m.ead) m.edp (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip eb) (m.g.flip m.eab) m.ebp ea ep m.eap).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.edr) m.ert ea ep ed et m.eap m.ead m.eat (m.g.flip m.edp) m.ept m.edt).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.edr) m.ert (m.g.flip eb) (m.g.flip m.eab) m.ebd m.ebt ea ed et m.ead m.eat m.edt).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.edr (m.g.flip m.ebd) (m.g.flip ed) m.edp m.edq (m.g.flip m.ebr) (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip eb) m.ebp m.ebq ep eq m.epq).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.ndt (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip m.edr) m.ert ep eq ed et m.epq (m.g.flip m.edp) m.ept (m.g.flip m.edq) m.eqt m.edt).elim
          · exact ⟨.k11,hx,ea,eb,ed,ec,ep,eq,er,et⟩
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq eb er ed ea eq m.ebr m.ebd (m.g.flip m.eab) m.ebq (m.g.flip m.edr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.ead) m.edq m.eaq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.ndt m.naq (m.g.flip er) (m.g.flip m.edr) m.ert (m.g.flip m.ear) (m.g.flip m.eqr) ed et ea eq m.edt (m.g.flip m.ead) m.edq (m.g.flip m.eat) (m.g.flip m.eqt) m.eaq).elim
          · exact (sep eq et).elim

private theorem single4 (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False)
    (ea : B x a = false) (eb : B x b = false) (ed : B x d = true) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ec : B x c
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.ebc m.ebd m.ebp (m.g.flip eb) m.ebq (m.g.flip m.edc) m.ecp (m.g.flip ec) m.ecq m.edp (m.g.flip ed) m.edq (m.g.flip ep) m.epq eq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edt (m.g.flip m.ead) (m.g.flip m.ebd) et ea eb (m.g.flip m.eat) (m.g.flip m.ebt) m.eab).elim
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.ebc m.ebd m.ebp (m.g.flip eb) m.ebq (m.g.flip m.edc) m.ecp (m.g.flip ec) m.ecq m.edp (m.g.flip ed) m.edq (m.g.flip ep) m.epq eq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edt (m.g.flip m.ead) (m.g.flip m.ebd) et ea eb (m.g.flip m.eat) (m.g.flip m.ebt) m.eab).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edq (m.g.flip m.ead) (m.g.flip m.ebd) eq ea eb (m.g.flip m.eaq) (m.g.flip m.ebq) m.eab).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edq (m.g.flip m.ead) (m.g.flip m.ebd) eq ea eb (m.g.flip m.eaq) (m.g.flip m.ebq) m.eab).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.ead m.ear m.eab (m.g.flip ep) (m.g.flip m.edp) m.epr (m.g.flip m.ebp) ed er eb m.edr (m.g.flip m.ebd) (m.g.flip m.ebr)).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edt (m.g.flip m.ead) (m.g.flip m.ebd) et ea eb (m.g.flip m.eat) (m.g.flip m.ebt) m.eab).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq (m.g.flip ep) m.epr (m.g.flip m.ebp) (m.g.flip m.eap) m.epq er eb ea eq (m.g.flip m.ebr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.eab) m.ebq m.eaq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ect (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edt (m.g.flip m.ead) (m.g.flip m.ebd) et ea eb (m.g.flip m.eat) (m.g.flip m.ebt) m.eab).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edq (m.g.flip m.ead) (m.g.flip m.ebd) eq ea eb (m.g.flip m.eaq) (m.g.flip m.ebq) m.eab).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nab (m.g.flip m.edc) (m.g.flip ec) m.ecq (m.g.flip m.eac) (m.g.flip m.ebc) (m.g.flip ed) m.edq (m.g.flip m.ead) (m.g.flip m.ebd) eq ea eb (m.g.flip m.eaq) (m.g.flip m.ebq) m.eab).elim
          · exact (sep eq et).elim
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free ec ep er eq et m.ecp m.ecr m.ecq m.ect m.epr m.epq m.ept (m.g.flip m.eqr) m.ert m.eqt).elim
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.ebc m.ebp (m.g.flip eb) m.ebq m.ebt m.ecp (m.g.flip ec) m.ecq m.ect (m.g.flip ep) m.epq m.ept eq et m.eqt).elim
        · cases et : B x t
          · exact ⟨.k4,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free m.ebc m.ebp (m.g.flip eb) m.ebq m.ebt m.ecp (m.g.flip ec) m.ecq m.ect (m.g.flip ep) m.epq m.ept eq et m.eqt).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap m.eaq (m.g.flip ea) m.ead m.ear m.epq (m.g.flip ep) (m.g.flip m.edp) m.epr (m.g.flip eq) (m.g.flip m.edq) m.eqr ed er m.edr).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap m.eaq (m.g.flip ea) m.ear m.eab m.epq (m.g.flip ep) m.epr (m.g.flip m.ebp) (m.g.flip eq) m.eqr (m.g.flip m.ebq) er eb (m.g.flip m.ebr)).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.ead m.ear m.eab (m.g.flip ep) (m.g.flip m.edp) m.epr (m.g.flip m.ebp) ed er eb m.edr (m.g.flip m.ebd) (m.g.flip m.ebr)).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.ead m.ear m.eab (m.g.flip ep) (m.g.flip m.edp) m.epr (m.g.flip m.ebp) ed er eb m.edr (m.g.flip m.ebd) (m.g.flip m.ebr)).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq (m.g.flip ep) m.epr (m.g.flip m.ebp) (m.g.flip m.eap) m.epq er eb ea eq (m.g.flip m.ebr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.eab) m.ebq m.eaq).elim
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq (m.g.flip ep) m.epr (m.g.flip m.ebp) (m.g.flip m.eap) m.epq er eb ea eq (m.g.flip m.ebr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.eab) m.ebq m.eaq).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.ead m.ear m.eab (m.g.flip ep) (m.g.flip m.edp) m.epr (m.g.flip m.ebp) ed er eb m.edr (m.g.flip m.ebd) (m.g.flip m.ebr)).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.ear) (m.g.flip m.ebr) m.ert ep ea eb et (m.g.flip m.eap) (m.g.flip m.ebp) m.ept m.eab m.eat m.ebt).elim
          · exact (sep eq et).elim

private theorem single5 (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False)
    (ea : B x a = true) (eb : B x b = false) (ed : B x d = true) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ec : B x c
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) (m.g.flip m.eab) m.ebp (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip ed) (m.g.flip m.ead) m.edp ea ep m.eap).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) (m.g.flip m.eab) m.ebp (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip ed) (m.g.flip m.ead) m.edp ea ep m.eap).elim
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip eb) (m.g.flip m.eab) m.ebp m.ebq (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.eqr) ea ep eq m.eap m.eaq m.epq).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip eb) (m.g.flip m.eab) m.ebp m.ebq (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.eqr) ea ep eq m.eap m.eaq m.epq).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) (m.g.flip m.eab) m.ebp (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip ed) (m.g.flip m.ead) m.edp ea ep m.eap).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.ebr) m.ert ea ep eb et m.eap m.eab m.eat (m.g.flip m.ebp) m.ept m.ebt).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.ebr) m.ert (m.g.flip ed) (m.g.flip m.ead) (m.g.flip m.ebd) m.edt ea eb et m.eab m.eat m.ebt).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) m.ebp m.ebq (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip ed) m.edp m.edq ep eq m.epq).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip m.ebr) m.ert ep eq eb et m.epq (m.g.flip m.ebp) m.ept (m.g.flip m.ebq) m.eqt m.ebt).elim
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip m.ecq) (m.g.flip eq) (m.g.flip m.ebq) m.eqt (m.g.flip m.ecp) (m.g.flip ep) (m.g.flip m.ebp) m.ept (m.g.flip ec) (m.g.flip m.ebc) m.ect eb et m.ebt).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq ed er eb ea eq m.edr (m.g.flip m.ebd) (m.g.flip m.ead) m.edq (m.g.flip m.ebr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.eab) m.ebq m.eaq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbt m.naq (m.g.flip er) (m.g.flip m.ebr) m.ert (m.g.flip m.ear) (m.g.flip m.eqr) eb et ea eq m.ebt (m.g.flip m.eab) m.ebq (m.g.flip m.eat) (m.g.flip m.eqt) m.eaq).elim
          · exact (sep eq et).elim
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) (m.g.flip m.eab) m.ebp (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip ed) (m.g.flip m.ead) m.edp ea ep m.eap).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) (m.g.flip m.eab) m.ebp (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip ed) (m.g.flip m.ead) m.edp ea ep m.eap).elim
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip eb) (m.g.flip m.eab) m.ebp m.ebq (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.eqr) ea ep eq m.eap m.eaq m.epq).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr (m.g.flip eb) (m.g.flip m.eab) m.ebp m.ebq (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.eqr) ea ep eq m.eap m.eaq m.epq).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) (m.g.flip m.eab) m.ebp (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip ed) (m.g.flip m.ead) m.edp ea ep m.eap).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.epr) (m.g.flip m.ebr) m.ert ea ep eb et m.eap m.eab m.eat (m.g.flip m.ebp) m.ept m.ebt).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.ebr) m.ert (m.g.flip ed) (m.g.flip m.ead) (m.g.flip m.ebd) m.edt ea eb et m.eab m.eat m.ebt).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.ebr m.ebd (m.g.flip eb) m.ebp m.ebq (m.g.flip m.edr) (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip ed) m.edp m.edq ep eq m.epq).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbt (m.g.flip er) (m.g.flip m.epr) (m.g.flip m.eqr) (m.g.flip m.ebr) m.ert ep eq eb et m.epq (m.g.flip m.ebp) m.ept (m.g.flip m.ebq) m.eqt m.ebt).elim
          · exact ⟨.k12,hx,ea,eb,ed,ec,ep,eq,er,et⟩
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.naq ed er eb ea eq m.edr (m.g.flip m.ebd) (m.g.flip m.ead) m.edq (m.g.flip m.ebr) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip m.eab) m.ebq m.eaq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.nbt m.naq (m.g.flip er) (m.g.flip m.ebr) m.ert (m.g.flip m.ear) (m.g.flip m.eqr) eb et ea eq m.ebt (m.g.flip m.eab) m.ebq (m.g.flip m.eat) (m.g.flip m.eqt) m.eaq).elim
          · exact (sep eq et).elim

private theorem single6 (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False)
    (ea : B x a = false) (eb : B x b = true) (ed : B x d = true) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ec : B x c
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact ⟨.k1,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip m.ecq) (m.g.flip m.ebq) (m.g.flip eq) m.eqt (m.g.flip m.ecp) (m.g.flip m.ebp) (m.g.flip ep) m.ept (m.g.flip m.ebc) (m.g.flip ec) m.ect (m.g.flip eb) m.ebt et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free hx.nt.symm (m.g.flip m.ecr) (m.g.flip m.epr) (m.g.flip m.eqr) m.ert (m.g.flip er) m.ecp m.ecq m.ect (m.g.flip ec) m.epq m.ept (m.g.flip ep) m.eqt (m.g.flip eq) (m.g.flip et)).elim
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip m.ecq) (m.g.flip m.ebq) (m.g.flip eq) m.eqt (m.g.flip m.ecp) (m.g.flip m.ebp) (m.g.flip ep) m.ept (m.g.flip m.ebc) (m.g.flip ec) m.ect (m.g.flip eb) m.ebt et).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd eq ep ea eb ed (m.g.flip m.epq) (m.g.flip m.eaq) (m.g.flip m.ebq) (m.g.flip m.edq) (m.g.flip m.eap) (m.g.flip m.ebp) (m.g.flip m.edp) m.eab m.ead m.ebd).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd eq ep ea eb ed (m.g.flip m.epq) (m.g.flip m.eaq) (m.g.flip m.ebq) (m.g.flip m.edq) (m.g.flip m.eap) (m.g.flip m.ebp) (m.g.flip m.edp) m.eab m.ead m.ebd).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.naq m.nbd (m.g.flip ep) (m.g.flip m.eap) m.epq (m.g.flip m.ebp) (m.g.flip m.edp) ea eq eb ed m.eaq m.eab m.ead (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨m.nbt,m.ebt⟩,⟨m.ndp,m.edp⟩,⟨m.ndt,m.edt⟩,⟨m.npt,m.ept⟩⟩ eb ed ep et).elim
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.naq m.nbd (m.g.flip ep) (m.g.flip m.eap) m.epq (m.g.flip m.ebp) (m.g.flip m.edp) ea eq eb ed m.eaq m.eab m.ead (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨m.nbt,m.ebt⟩,⟨m.ndp,m.edp⟩,⟨m.ndt,m.edt⟩,⟨m.npt,m.ept⟩⟩ eb ed ep et).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.eab m.ear m.eat (m.g.flip ep) (m.g.flip m.ebp) m.epr m.ept eb er et m.ebr m.ebt m.ert).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free (m.g.flip m.ert) (m.g.flip m.ect) (m.g.flip et) (m.g.flip m.eat) (m.g.flip m.eqt) (m.g.flip m.ecr) (m.g.flip er) (m.g.flip m.ear) (m.g.flip m.eqr) (m.g.flip ec) (m.g.flip m.eac) m.ecq ea eq m.eaq).elim
          · exact (sep eq et).elim
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Five.twigs m.g.sym m.g.loop m.g.free ec ep er eq et m.ecp m.ecr m.ecq m.ect m.epr m.epq m.ept (m.g.flip m.eqr) m.ert m.eqt).elim
          · exact ⟨.k7,hx,ea,eb,ed,ec,ep,eq,er,et⟩
        · cases et : B x t
          · exact ⟨.k6,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact ⟨.k9,hx,ea,eb,ed,ec,ep,eq,er,et⟩
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd eq ep ea eb ed (m.g.flip m.epq) (m.g.flip m.eaq) (m.g.flip m.ebq) (m.g.flip m.edq) (m.g.flip m.eap) (m.g.flip m.ebp) (m.g.flip m.edp) m.eab m.ead m.ebd).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd eq ep ea eb ed (m.g.flip m.epq) (m.g.flip m.eaq) (m.g.flip m.ebq) (m.g.flip m.edq) (m.g.flip m.eap) (m.g.flip m.ebp) (m.g.flip m.edp) m.eab m.ead m.ebd).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.naq m.nbd (m.g.flip ep) (m.g.flip m.eap) m.epq (m.g.flip m.ebp) (m.g.flip m.edp) ea eq eb ed m.eaq m.eab m.ead (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨m.nbt,m.ebt⟩,⟨m.ndp,m.edp⟩,⟨m.ndt,m.edt⟩,⟨m.npt,m.ept⟩⟩ eb ed ep et).elim
        · cases et : B x t
          · exact (Wow199.Multi.double m.g.sym m.g.loop m.g.free m.naq m.nbd (m.g.flip ep) (m.g.flip m.eap) m.epq (m.g.flip m.ebp) (m.g.flip m.edp) ea eq eb ed m.eaq m.eab m.ead (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nbd,m.ebd⟩,⟨m.nbp,m.ebp⟩,⟨m.nbt,m.ebt⟩,⟨m.ndp,m.edp⟩,⟨m.ndt,m.edt⟩,⟨m.npt,m.ept⟩⟩ eb ed ep et).elim
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free m.eap (m.g.flip ea) m.eab m.ear m.eat (m.g.flip ep) (m.g.flip m.ebp) m.epr m.ept eb er et m.ebr m.ebt m.ert).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact ⟨.k13,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (sep eq et).elim

private theorem single7 (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False)
    (ea : B x a = true) (eb : B x b = true) (ed : B x d = true) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ec : B x c
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd ea ep eq eb ed m.eap m.eaq m.eab m.ead m.epq (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd ea ep eq eb ed m.eap m.eaq m.eab m.ead m.epq (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
      · cases er : B x r
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip eq) (m.g.flip m.ebq) m.eqr m.eqt (m.g.flip ep) (m.g.flip m.ebp) m.epr m.ept eb er et m.ebr m.ebt m.ert).elim
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
        · cases et : B x t
          · exact ⟨.k8,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
      · cases er : B x r
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim
  · cases ep : B x p
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd ea ep eq eb ed m.eap m.eaq m.eab m.ead m.epq (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
        · cases et : B x t
          · exact (Wow199.Multi.broom m.g.sym m.g.loop m.g.free m.nbd ea ep eq eb ed m.eap m.eaq m.eab m.ead m.epq (m.g.flip m.ebp) (m.g.flip m.edp) (m.g.flip m.ebq) (m.g.flip m.edq) m.ebd).elim
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
      · cases er : B x r
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim
    · cases eq : B x q
      · cases er : B x r
        · cases et : B x t
          · exact (Wow199.Claw.chordless m.g.sym m.g.loop m.g.free (m.g.flip m.epq) (m.g.flip eq) (m.g.flip m.ebq) m.eqr m.eqt (m.g.flip ep) (m.g.flip m.ebp) m.epr m.ept eb er et m.ebr m.ebt m.ert).elim
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
        · cases et : B x t
          · exact ⟨.k10,hx,ea,eb,ed,ec,ep,eq,er,et⟩
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.nat,m.eat⟩,⟨m.nbd,m.ebd⟩,⟨m.nbt,m.ebt⟩,⟨m.ndt,m.edt⟩⟩ ea eb ed et).elim
      · cases er : B x r
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim
        · cases et : B x t
          · exact (m.g.noStar ⟨⟨m.nab,m.eab⟩,⟨m.nad,m.ead⟩,⟨m.naq,m.eaq⟩,⟨m.nbd,m.ebd⟩,⟨m.nbq,m.ebq⟩,⟨m.ndq,m.edq⟩⟩ ea eb ed eq).elim
          · exact (sep eq et).elim

theorem single (hx : Extra a b d c p q r t x)
    (hit : Hits B a b d x) (sep : B x q = true → B x t = true → False) :
    ∃ i, Row B a b d c p q r t x i := by
  cases ea : B x a
  · cases eb : B x b
    · cases ed : B x d
      · exact (hit.elim (Bool.eq_false_iff.mp ea) (fun v => v.elim (Bool.eq_false_iff.mp eb) (Bool.eq_false_iff.mp ed))).elim
      · exact m.single4 hx hit sep ea eb ed
    · cases ed : B x d
      · exact m.single2 hx hit sep ea eb ed
      · exact m.single6 hx hit sep ea eb ed
  · cases eb : B x b
    · cases ed : B x d
      · exact m.single1 hx hit sep ea eb ed
      · exact m.single5 hx hit sep ea eb ed
    · cases ed : B x d
      · exact m.single3 hx hit sep ea eb ed
      · exact m.single7 hx hit sep ea eb ed

#print axioms single
end Frame8
end Wow199.Last
