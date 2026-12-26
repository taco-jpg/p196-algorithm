from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
raw = (ROOT.parent / 'after_first_four_next/PROFILE_DEFINITIONS.lean.txt').read_text()
parts = []
replacements = []
for kind in ['Four', 'Seven', 'Eight']:
    old = 'AfterFourNine' + kind + 'Outgoing'
    start = raw.index('def ' + old + ' ')
    end = raw.index('\ndef ', start + 1)
    body = raw[start:end]
    new = kind + 'CenterOutgoing'
    assert body.count(old) == 1
    parts.append(body.replace(old, new))
    replacements.append({'old': old, 'new': new, 'original_body': body})
profiles = '\n'.join(parts) + '''
def FourCenterIncoming (e u : Nat → Nat) (E w : Nat) : Prop :=
  ((u w=9 ∧ e w=9 ∧ carry e (w+1)=1 ∧ carry e (E-(w+1))=0) ∨
   (u w=14 ∧ e w=4 ∧ carry e (w+1)=0) ∨
   (u w=17 ∧ e w=7 ∧ carry e (w+1)=0) ∨
   (u w=18 ∧ e w=8 ∧ carry e (w+1)=0)) ∧ carry e (E-w)=0

def SevenCenterIncoming (e u : Nat → Nat) (E w : Nat) : Prop :=
  e w+2=u w ∧ carry e (E-w)=0 ∧ carry e (w+1)=0

def EightCenterIncoming (e u : Nat → Nat) (E w : Nat) : Prop :=
  (u w=9 ∧ e w=6 ∧ carry e (E-w)=0 ∧ carry e (w+1)=0) ∨
  (u w=12 ∧ e w=9 ∧ carry e (E-w)=0 ∧ carry e (E-(w+1))=0 ∧ carry e (w+1)=0) ∨
  (u w=13 ∧ e w=9 ∧ carry e (E-w)=1 ∧ carry e (E-(w+1))=1 ∧ carry e (w+1)=0)

def ContinuationCenterProfile (e u : Nat → Nat) (E L w : Nat) : Prop :=
  (FourCenterOutgoing u L w ∧ FourCenterIncoming e u E w) ∨
  (SevenCenterOutgoing u L w ∧ SevenCenterIncoming e u E w) ∨
  (EightCenterOutgoing u L w ∧ EightCenterIncoming e u E w)

def OrdinaryCenterPorts (q : Nat → Nat) (L w : Nat) : Prop :=
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  q (w-1)=9 ∧ carry q w=1 ∧ carry q (L-(w-1))=0 ∧ carry q (L-w)=0 ∧
  carry S w=0 ∧ carry S (L+1-w)=1 ∧ carry Z w=1 ∧ carry Z (L+1-w)=0

def OddCResidual (e u : Nat → Nat) (E L w : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  e w=6 ∧ carry e (w+1)=0 ∧ carry e (E-w)=0 ∧
  u w=9 ∧ T w=9 ∧ R w=9 ∧ Q w=0 ∧
  carry u (w+1)=0 ∧ carry u (L-(w+1))=1 ∧
  carry T (w+1)=1 ∧ carry T (L-(w+1))=0 ∧
  carry R (w+1)=1 ∧ carry R (L-(w+1))=1

'''
(ROOT / 'PROFILES.lean.txt').write_text(profiles)
(ROOT / 'PROFILE_COPY_RECORD.json').write_text(json.dumps({'source_sha256': hashlib.sha256(raw.encode()).hexdigest(), 'outgoing_copies': replacements, 'scope': 'Three literal outgoing definitions renamed; only inherited E projection added. No A phase alias is restricted.'}, ensure_ascii=False, indent=2) + '\n')
print(len(profiles.encode()), hashlib.sha256(profiles.encode()).hexdigest())
