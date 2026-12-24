# Exact T240 mass adapter: incomplete proof checkpoint

Ownership: issue481/8023622618, direct reply to494839/8023528585.
Status: complete Lean proof draft, NOT YET COMPILED. No mass cut is in the
live producer. The distinct alternating mod11 adapter remains494839-owned.

For a complete accepted original edge define S=sum(src), S'=sum(dst),
L=leftLow(t,cut t), H=leftHigh(t,cut t), d=scalarDigit(t),
p=leftHighDigit(t,cut t+19), a=advance(t), g=clock(t), and
b=leftRow((t+1)%240)(cut(t)%20). The intended exact equation is

S' + H + g*d + a*b + 9*K = 2*S + L + g*p + 2*a*d,

where K is the sum of the two ACTUAL outgoing carry masses from src
normalized at L and reverse(src) normalized at scalarCarry(t).
Thus S'+massDebit(t) = 2*S+massCredit(t) modulo9 at every actual edge.

The mathematical derivation imports PaperMultiBand.norm_sum_exact twice.
Their boundary scalar carries cancel, giving
sum(low)+sum(high)+H+9*K=2*S+L.
The full raw window has mass sum(low)+sum(high)+2*d if g=0,
and sum(low)+sum(high)+d+p if g=1.
A moving crop removes b; a stationary crop removes scalar(next)=2*d.
The existing Tail.scalar_facts supplies the latter identity. No free
boundary carry is substituted. Independent240 rows and239→0 remain literal.

New pending endpoints in Mass.lean:
- W20ScalarT240.edge_mass_exact
- W20ScalarT240.edge_mass_mod9
- W20ScalarT240.caps_mass_mod9

Reused inputs:
- Penult public aliases, now verified at1a3d8d26ea029b4cf2f652d9f03b87520a718bae;
  exact Tail source stays a351479a.
- W20ScalarGauge.rawR_window and edge_raw_eq in GaugeLists.lean,
  compiled source26b9de32491579e513472d4f2825954cf32676394b04bad56fbd78a6116487ce
  atd7e8eaaf6ab68db36e9b690c8fd5753275a73714; independent helper replay
  and source-bound object export are still being completed by orbit_research.
  The list representation is reused, not rewritten here.
- Existing canonical PaperMultiBand.Normalization source
   867c9e175fd5b6a4f4be1f5c793149c62dc172dba3eb97f27b4453c3d72c1080.
  Missing local objects are being recovered from unchanged source. Model
  compilation passed; official replay and Normalization recovery were still
  active when this checkpoint was taken. This is dependency recovery, not
  new mathematics.

Actual local work is /workspace/scratch/4363bdac4ce9/t240-mass/.
The initial dependency compile failed because Lean chose the first P196
root and did not find TemplateStep there. The exact existing TemplateStep
and ExteriorCharge objects were then copied after canonical source-byte
comparison. Their mathematical source is unchanged:
TemplateStep source76ad132fec23f9da8733f72a6baf22c3dbfe68d402a8165766bd8d163549d2ed,
objectef9d0ac552ff163ffd402dd27ee79bfa362129f55953ad2f74b2122c62815deb;
ExteriorCharge source32e9c2bdf3f632b42ebce9a4fcda09856e4d3389e352a54a2e00904895be93b2,
object1eb81542f13579e8c28224e87a88f6603dfadf51da14dcf09e914f5e49e2f1d7.
The recovery runner is preserved separately and requires these exact
source/object locations or equivalent restored artifacts.

Mass.lean stays outside the checkpoint's lake build until all dependencies,
compilation, replay, axiom audit and source review pass. No sorry, admit,
custom axiom or assumed physical mass equation is inserted.
The aggregate mod9 ledger already existed and passes for this target.
This adapter does not claim a modular contradiction or a P196 resolution.
