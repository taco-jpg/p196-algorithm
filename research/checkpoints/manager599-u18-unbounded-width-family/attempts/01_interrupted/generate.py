"""Generate a fixed-row strip certificate; output is untrusted until Lean checks it."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
base = '1499' + '8' * 7 + '7' * 7 + '5300'
values = [int(base)]
for _ in range(15):
    values.append(values[-1] + int(str(values[-1])[::-1]))

def word(n):
    digits = list(map(int, str(n)[::-1]))
    q = [a + b for a, b in zip(digits, reversed(digits))]
    return q[:len(q)//2], q[len(q)//2] if len(q)%2 else None, q

def state(q, i):
    carries = [0]
    out = []
    for x in q:
        out.append((x + carries[-1]) % 10)
        carries.append((x + carries[-1]) // 10)
    flag = carries[-1]
    ext = out + [flag]
    return [flag, carries[i], carries[len(q)-i], -1 if flag == 0 else ext[len(q)-i], i > 0]

def fmt_state(s):
    return '⟨' + ','.join(str(x).lower() for x in s) + '⟩'
def fmt(xs):
    return str(xs).replace(' ', '')
def option(x):
    return 'none' if x is None else 'some ' + str(x)

cut = 8
words = [word(n) for n in values]
strips = []
for pairs, center, q in words:
    strips.append(dict(pre=pairs[:cut], letter=q[cut], post=pairs[cut:], cen=center))
cert = []
for t in range(14):
    p, c, q = words[t]
    target, target_center, _ = words[t+1]
    mid = state(q, cut)
    assert state(q, cut+1) == mid, (t, mid, state(q,cut+1))
    assert (q[cut]+mid[1]) % 10 + ((q[cut]+mid[2]) % 10 if mid[0] == 0 else mid[3]) == strips[t+1]['letter']
    rec = dict(flag=mid[0], mid=mid, last=state(q,len(p)), left=[state(q,i+1)[2] for i in range(cut)],
        right=[state(q,i+1)[2] for i in range(cut,len(p))], emitted=target[cut:len(p)])
    cert.append(rec)

out = ['import Arithmetic622', '', 'namespace P196.Direct196Nongrowth.U18WidthFamily599',
       'open Agent107.FoldedTransducer Agent107.FoldedDFA',
       'open Agent104.DFASafety.FinitePrefixCertificate',
       'open Fusion196.Loops Fusion196.OrbitCuts Fusion196.ArithmeticConflict622',
       'set_option autoImplicit false', 'set_option Elab.async false',
       'set_option maxRecDepth 5000', 'set_option maxHeartbeats 4000000', '']
for t, a in enumerate(strips[:15]):
    out.append(f'def a{t} : Strip := ⟨{fmt(a["pre"])},{a["letter"]},{fmt(a["post"])},{option(a["cen"])}⟩')
for t, v in enumerate(cert):
    out.extend([f'def e{t} : Witness := ⟨{v["flag"]},{fmt_state(v["mid"])},{fmt_state(v["last"])},{fmt(v["left"])},{fmt(v["right"])},{fmt(v["emitted"])}⟩',
      f'theorem edge{t} : Fusion196.Loops.legal a{t} a{t+1} e{t} = true := by decide +kernel'])
out.append('\nend P196.Direct196Nongrowth.U18WidthFamily599\n')
(root/'U18WidthData.lean').write_text('\n'.join(out))
(root/'DIAGNOSTIC.json').write_text(json.dumps(dict(status='UNTRUSTED_GENERATOR_OUTPUT_PENDING_LEAN',base=base,values=values,
    cut=cut,strips=strips,witnesses=cert,base_widths=[len(str(n)) for n in values]),indent=2)+'\n')
print(json.dumps(dict(base=base,cut=cut,edges=len(cert),prefixes=[a['pre'] for a in strips],
                     source_sha256=hashlib.sha256((root/'U18WidthData.lean').read_bytes()).hexdigest())))
