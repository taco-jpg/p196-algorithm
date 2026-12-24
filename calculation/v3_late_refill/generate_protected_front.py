#!/usr/bin/env python3
"""Generate explicit Lean rows from the independently audited supplied subset.

The output must pass Lean kernel checking before it is a verified certificate.
No finite-state census or mathematical search is performed here.
"""
import argparse
import hashlib
import json
from pathlib import Path
from audit_recovered_capture import fixed_four
import full_correlated_trace as d


def generate(receipt, header):
    result = json.loads(receipt.read_text())
    rows = result['originalClosedStates']
    assert len(rows) == 943
    assert len({tuple(r['state']) for r in rows}) == 943
    assert all(0 <= r['potential'] <= 51 for r in rows)
    out = header.read_text()
    out += '\n-- Recovery audit SHA256: '+hashlib.sha256(receipt.read_bytes()).hexdigest()+'\n'
    out += '-- ZIP SHA256: 0ef2089d7869673d56a15fa1849ec5bf9d6d0e3b5addb755d1eb925dcf75d1ac\n'
    out += '-- Archive recurrent.json SHA256: 9796f65263ce8cc3b32a9edc0955e0a23d0a6956721e23180eb019d1f24e5b5c\n'
    out += 'def rows (p : Fin 8) : List Row :=\n  match p.val with\n'
    for t in range(8):
        part = [r for r in rows if r['state'][0] == t]
        tuples = ['⟨'+','.join(map(str, r['state'][1:]+[r['potential']]))+'⟩' for r in part]
        out += '  | '+str(t)+' => [\n'
        out += ',\n'.join('      '+','.join(tuples[i:i+6]) for i in range(0, len(tuples), 6))
        out += ']\n'
    out += '  | _ => []\n\nend V3LateRefill.ProtectedFrontCertificate\n'
    parts = [[r for r in rows if r['state'][0] == t] for t in range(8)]
    indices = [{tuple(r['state']):i for i,r in enumerate(part)} for part in parts]
    successor_source = '\ndef successors (p : Fin 8) : List (Nat × Nat) :=\n  match p.val with\n'
    for t,part in enumerate(parts):
        witnesses = []
        for row in part:
            pair = []
            for port in (0,1):
                target,shift = fixed_four([d.U(i) for i in range(8)],
                                         [d.growth(i) for i in range(8)],row['state'],port)
                j=indices[(t+1)%8][target]
                assert parts[(t+1)%8][j]['potential']-row['potential']==22*shift+5
                pair.append(j)
            witnesses.append('('+','.join(map(str,pair))+')')
        successor_source += '  | '+str(t)+' => [\n'
        successor_source += ',\n'.join('      '+','.join(witnesses[i:i+12]) for i in range(0,len(witnesses),12))
        successor_source += ']\n'
    successor_source += '  | _ => []\n'
    out=out.replace('\nend V3LateRefill.ProtectedFrontCertificate\n',successor_source+'\nend V3LateRefill.ProtectedFrontCertificate\n')
    return out, [len(p) for p in parts]


def generate_certificate(counts, prefix, suffix):
    out=prefix.read_text()
    for t,count in enumerate(counts):
        p='⟨'+str(t)+',by decide⟩'
        n=(count+31)//32
        for k in range(n):
            out += f'private theorem phase_{t}_batch_{k} :\n'
            out += f'    (((entries {p}).drop {32*k}).take 32).all (checkEntry {p})=true := by\n  decide +kernel\n\n'
        out += f'private theorem phase_{t}_checked : (entries {p}).all (checkEntry {p})=true := by\n'
        out += f'  have h{n} : ((entries {p}).drop {32*n}).all (checkEntry {p})=true := by\n    decide +kernel\n'
        for k in reversed(range(n)):
            out += f'  have h{k} := all_from_slice (entries {p}) (checkEntry {p}) {32*k} 32\n'
            out += f'    phase_{t}_batch_{k} h{k+1}\n'
        out += '  simpa only [List.drop_zero] using h0\n\n'
        out += f'private theorem phase_{t}_coverage : (entries {p}).map Prod.fst=rows {p} := by\n  decide +kernel\n\n'
    for name,statement in [('checked','(entries p).all (checkEntry p)=true'),
                           ('coverage','(entries p).map Prod.fst=rows p')]:
        visibility='' if name=='checked' else 'private '
        out += f'{visibility}theorem {name} (p : Fin 8) : {statement} := by\n'
        out += '  rcases p with ⟨p,hp⟩\n'
        out += '  have h : '+' ∨ '.join(f'p={i}' for i in range(8))+' := by omega\n'
        out += '  rcases h with '+' | '.join(['rfl']*8)+'\n'
        for t in range(8):out += f'  · exact phase_{t}_{name}\n'
        out += '\n'
    return out+suffix.read_text()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--receipt', type=Path, required=True)
    parser.add_argument('--header', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--certificate-out', type=Path)
    parser.add_argument('--check-prefix', type=Path)
    parser.add_argument('--check-suffix', type=Path)
    args = parser.parse_args()
    source, counts = generate(args.receipt, args.header)
    args.out.write_text(source)
    print(json.dumps({'path':str(args.out),'bytes':len(source.encode()),
                      'sha256':hashlib.sha256(source.encode()).hexdigest(),'phaseRows':counts}))
    if args.certificate_out:
        assert args.check_prefix and args.check_suffix
        certificate=generate_certificate(counts,args.check_prefix,args.check_suffix)
        args.certificate_out.write_text(certificate)
        print(json.dumps({'path':str(args.certificate_out),'bytes':len(certificate.encode()),
                          'sha256':hashlib.sha256(certificate.encode()).hexdigest()}))
