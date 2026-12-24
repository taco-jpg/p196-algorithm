"""Generate compact per-phase data and bounded numeric source chunks.
Every numerical result is pending its Lean kernel gate. No graph is rebuilt.
"""
from pathlib import Path
import argparse, hashlib, json, sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from deduplicate_prefix_inputs import archived_potential, domains, decode, PRODUCER
from generate_prefix_certificate import lit, tree, write_new_or_equal
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    for flag,default in [('cut',1),('depth',7),('phase',84),('chunk-prefixes',16),('chunks',1)]:
        ap.add_argument('--'+flag,type=int,default=default)
    a=ap.parse_args();s,k,t=a.cut,a.depth,a.phase;nxt=(t+1)%228
    assert 0<=s<4 and 1<=k<=7 and 0<=t<228 and a.chunk_prefixes>0
    catalog=PRODUCER/'SPATIAL8_CERTIFICATE_CATALOG.json'
    entry=next(e for e in json.loads(catalog.read_text())['certificates'] if e['cut']==s and e['depth']==k)
    pot=archived_potential(entry);M=pot['M'];bits=(2*M).bit_length()
    kept=domains(PRODUCER/entry['graph'],entry['graph_sha256'])
    prior=([[0] for _ in range(228)] if k==1 else domains(PRODUCER/pot['prior'],pot['prior_sha256']))
    base=ROOT/'lean/P196/N228SpatialEightB/PrefixCertificates'
    rows=base/f'Cut{s}Rows.lean';assert rows.exists()
    ns=f'Cut{s}Depth{k}';full='N228SpatialEightB.PrefixCertificates.'+ns
    files=[rows]
    for j in sorted({t,nxt}):
        assert len(pot['potentialRows'][j])==19*len(prior[j])
        blocks=[]
        for i,p in enumerate(prior[j]):
            vs=pot['potentialRows'][j][19*i:19*i+19]
            assert all(0<=v<2**bits for v in vs)
            blocks.append((p,sum(v<<(bits*d) for d,v in enumerate(vs))))
        lines=['import P196.N228SpatialEightB.PrefixCertificates.Packed',f'namespace {full}',
            'set_option Elab.async false','set_option maxRecDepth 10000',
            f'/- Frozen potential SHA256 {entry["potential_sha256"]}; phase {j}. -/',
            f'def label{j:03} : Labels := ⟨{lit([decode(p,k-1) for p in prior[j]])},'+
                f'{lit([decode(p,k) for p in kept[j]])},expandPacked {bits} {tree(blocks)}⟩',
            f'def priorIndex{j:03} : PotentialTree := {tree([(p,1) for p in prior[j]])}',
            f'end {full}','']
        path=base/ns/'Data'/f'Phase{j:03}.lean'
        write_new_or_equal(path,'\n'.join(lines));files.append(path)
    chunks=[prior[t][i:i+a.chunk_prefixes] for i in range(0,len(prior[t]),a.chunk_prefixes)]
    selected=chunks[:a.chunks] if a.chunks else chunks
    chunkns=f'{ns}.Phase{t:03}'
    for j,part in enumerate(selected):
        lines=['import P196.N228SpatialEightB.PrefixCertificates.CompressedCheck',
            f'import P196.N228SpatialEightB.PrefixCertificates.Cut{s}Rows',
            f'import P196.N228SpatialEightB.PrefixCertificates.{ns}.Data.Phase{t:03}',
            f'import P196.N228SpatialEightB.PrefixCertificates.{ns}.Data.Phase{nxt:03}']
        if j:lines.append(f'import P196.N228SpatialEightB.PrefixCertificates.{chunkns}.Chunk000')
        lines += [f'namespace N228SpatialEightB.PrefixCertificates.{chunkns}',
            'set_option Elab.async false','set_option maxRecDepth 100000',
            'set_option maxHeartbeats 8000000',
            f'def block{j:03} : List (List Nat) := {lit([decode(p,k-1) for p in part])}']
        if j==0:
            lines.append(f'theorem target_cover : priorCoverB label{nxt:03} priorIndex{nxt:03}=true := by decide')
        original=f'Cut{s}Rows.row{t:03} {k-1} {M} (withPrior label{t:03} block{j:03}) label{nxt:03}'
        args=original+f' priorIndex{nxt:03}'
        lines += [f'theorem block{j:03}_optimized : optimizedRowB {args}=true := by decide',
            f'theorem block{j:03}_checked : rowCheckB {original}=true :=',
            f'  optimizedRowB_sound {args} target_cover block{j:03}_optimized',
            f'#print axioms block{j:03}_checked',
            f'end N228SpatialEightB.PrefixCertificates.{chunkns}','']
        path=base/ns/f'Phase{t:03}'/f'Chunk{j:03}.lean'
        write_new_or_equal(path,'\n'.join(lines));files.append(path)
    meta={'status':'UNVERIFIED SPLIT DATA AND NUMERIC CHUNK SOURCE',
        'cut':s,'depth':k,'phase':t,'M':M,'packed_bits':bits,
        'catalog_sha256':sha(catalog),'graph_sha256':entry['graph_sha256'],
        'potential_sha256':entry['potential_sha256'],'generator_sha256':sha(Path(__file__)),
        'prior_prefixes':len(prior[t]),'chunk_prefixes':a.chunk_prefixes,
        'emitted_chunks':len(selected),'total_chunks':len(chunks),
        'emitted_source_states':sum(map(len,selected))*19,
        'files':[{'path':str(p),'repo_path':'lean/'+str(p.relative_to(ROOT/'lean')),
            'sha256':sha(p),'bytes':p.stat().st_size} for p in files]}
    out=ROOT/f'prefix_split_cut{s}_depth{k}_phase{t:03}.json'
    out.write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta),flush=True)

if __name__=='__main__':main()
