#!/usr/bin/env python3
"""Preview five certificate-loader repairs. Only --apply writes repository sources."""
import argparse, ast, copy, difflib, hashlib, io, json, os, re, subprocess, tempfile
from pathlib import Path
S=Path('/workspace/scratch/1384172684a8')
R=S/'p196-algorithm'
L=Path('/workspace/library-files/.p196-migration106/source')
HEAD='dfacc8ba1d6b459a3a1c22752bcadd315acda2d6'
BASE='4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1'
FINAL='de3bd027b4960c59863bef98179d682c41637a1a'
MANIFEST='docs/audit/migrations/computations.json'
LEAN_MAP='docs/audit/migrations/lean-subjects.json'
PREVIEW=S/'neutral_lean_loader_repairs_preview.json'
EVIDENCE=S/'neutral_lean_loader_extraction_evidence.json'
INVENTORY=S/'neutral_lean_loader_inventory.json'
PATCH=S/'neutral_lean_loader_repairs.patch'
TARGETS=['lean/P196/Nondecimal/PowerOfTwo/NeutralBandCalibration/PowerTwo.lean','lean/P196/Nondecimal/NeutralBands/KnownBases/KnownBases.lean']
ACCEPTED=['calculation/bands/neutral/neutral_band_search.py','calculation/bands/neutral/bases/nb_mirror.py']
REPAIRS=['calculation/bands/neutral-template-theory/mirror.py','calculation/dynamics/orbit-regularity/nbs.py','calculation/certificates/reach-exterior-correspondence/src/neutral_band_search.py','calculation/periodic/decimal-exteriors/clock0001-multiples-of12/py/neutral_band_search.py','calculation/periodic/decimal-exteriors/periods49-56/py/neutral_band_search.py']
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def dump(p,d): p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
def head(p): return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
class GitBatch:
    def __init__(self,p): self.p=subprocess.Popen(['git','-C',str(p),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def get(self,ref):
        self.p.stdin.write(ref.encode()+b'\n');self.p.stdin.flush()
        h=self.p.stdout.readline().decode().strip().split();assert len(h)==3 and h[1]=='blob',(ref,h)
        b=self.p.stdout.read(int(h[2]));assert self.p.stdout.read(1)==b'\n' and blob(b)==h[0];return b
    def close(self): self.p.stdin.close();self.p.wait()
def span(b,n):
    lines=b.splitlines(keepends=True)
    return sum(map(len,lines[:n.lineno-1]))+n.col_offset,sum(map(len,lines[:n.end_lineno-1]))+n.end_col_offset
def seg(b,n):
    a,z=span(b,n);return b[a:z]
def loader(t):
    ns=[n for n in t.body if isinstance(n,ast.FunctionDef) and n.name=='_lean_certs'];assert len(ns)==1;return ns[0]
def joins(fn):
    ns=[n for n in ast.walk(fn) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='join' and n.args and isinstance(n.args[0],ast.Name) and n.args[0].id=='root'];assert len(ns)==2
    return sorted(ns,key=lambda n:(n.lineno,n.col_offset))
def reduced(t,added_import):
    t=copy.deepcopy(t)
    if added_import:
        ns=[n for n in t.body if isinstance(n,ast.ImportFrom) and n.module=='pathlib' and len(n.names)==1 and n.names[0].name=='Path' and n.names[0].asname is None];assert len(ns)==1;t.body.remove(ns[0])
    fn=loader(t);assert isinstance(fn.body[0],ast.Assign) and len(fn.body[0].targets)==1 and isinstance(fn.body[0].targets[0],ast.Name) and fn.body[0].targets[0].id=='root'
    fn.body[0].value=ast.Constant(value='APPROVED_REPOSITORY_ROOT_EXPRESSION')
    for i,n in enumerate(joins(fn)): n.args=[ast.Constant(value=f'APPROVED_CERTIFICATE_INPUT_{i}')]
    return ast.dump(t,include_attributes=False)
def parser_bytes(b,fn):
    a,z=span(b,fn);out=b[a:z]
    for start,end in sorted([span(b,fn.body[0].value)]+[span(b,n) for n in joins(fn)],reverse=True): out=out[:start-a]+b'<APPROVED_PATH_EXPRESSION>'+out[end-a:]
    return out
def forward(b,edits):
    for e in sorted(edits,key=lambda e:e['offset'],reverse=True):
        a=e['offset'];old=e['old'].encode();new=e['new'].encode();assert b[a:a+len(old)]==old;b=b[:a]+new+b[a+len(old):]
    return b
def inverse(b,edits):
    shift=0;positions=[]
    for e in sorted(edits,key=lambda e:e['offset']):
        positions.append((e['offset']+shift,e));shift+=len(e['new'].encode())-len(e['old'].encode())
    for a,e in reversed(positions):
        old=e['old'].encode();new=e['new'].encode();assert b[a:a+len(new)]==new;b=b[:a]+old+b[a+len(new):]
    return b
def extract(fn,file_path,inputs=None,override_root=None):
    fn=copy.deepcopy(fn)
    if override_root is not None: fn.body[0].value=ast.copy_location(ast.Constant(value=override_root),fn.body[0].value)
    module=ast.fix_missing_locations(ast.Module(body=[fn],type_ignores=[]));reads=[]
    def tracked_open(path,*args,**kwargs):
        assert not args and not kwargs;p=os.path.normpath(os.fspath(path))
        if inputs is None: raw=Path(p).read_bytes()
        else: assert p in inputs,('unexpected input',p);raw=inputs[p]
        reads.append({'path':p,'sha256':sha(raw),'git_blob':blob(raw)});return io.StringIO(raw.decode('utf-8'))
    env={'__file__':str(file_path),'os':os,'Path':Path,'re':re,'open':tracked_open}
    exec(compile(module,'<isolated _lean_certs extraction>','exec'),env)
    result=env['_lean_certs']();assert len(reads)==2;return result,reads
def inventory(scope,frozen):
    rows=[];consumers=[];mentions=[];count=0
    for p in sorted(scope-frozen):
        if not p.endswith('.py'): continue
        count+=1;b=(R/p).read_bytes();s=b.decode()
        if not any(x in s for x in ('_lean_certs','A120PowerTwo.lean','KnownBases.lean')): continue
        t=ast.parse(b);defs=[n for n in ast.walk(t) if isinstance(n,ast.FunctionDef) and n.name=='_lean_certs']
        js=[n for n in ast.walk(t) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='join' and any(isinstance(a,ast.Constant) and a.value in ('A120PowerTwo.lean','PowerTwo.lean','KnownBases.lean') for a in n.args)]
        if defs or js: rows.append({'path':p,'sha256':sha(b),'blob':blob(b),'loader_definition_count':len(defs),'classification':'repair required' if p in REPAIRS else 'accepted current loader','target_joins':[{'line':n.lineno,'source':seg(b,n).decode()} for n in js]})
        elif '_lean_certs' in s: consumers.append({'path':p,'sha256':sha(b),'classification':'consumer; no loader or certificate input join'})
        else: mentions.append({'path':p,'sha256':sha(b),'classification':'filename mention without the bounded certificate-loader construction'})
    assert {x['path'] for x in rows}==set(REPAIRS)|set(ACCEPTED)
    return {'source_commit':HEAD,'scope_paths':len(scope),'explicit_frozen_inputs':len(frozen),'active_python_files_scanned':count,'loader_files':len(rows),'target_join_count':sum(len(x['target_joins']) for x in rows),'repair_files':len(REPAIRS),'already_correct_files':len(ACCEPTED),'loaders':rows,'consumer_only_files':consumers,'other_target_mentions':mentions,'errors':[]}
def apply_frozen():
    d=json.loads(PREVIEW.read_text());assert d['source_commit']==head(R)==HEAD
    assert d['script_sha256']==sha(Path(__file__).read_bytes())
    assert d['computational_manifest_sha256']==sha((R/MANIFEST).read_bytes())
    for item in d['unchanged_accepted_helpers']+d['unchanged_explicit_frozen_inputs']: assert sha((R/item['path']).read_bytes())==item['sha256']
    for p in d['proposals']:
        b=(R/p['path']).read_bytes();assert b.decode()==p['before'] and sha(b)==p['before_sha256'];assert forward(b,p['content_edits']).decode()==p['after']
    for p in d['proposals']: (R/p['path']).write_bytes(p['after'].encode())
    result={'source_commit':HEAD,'preview_sha256':sha(PREVIEW.read_bytes()),'applied':True,'source_files_written':len(d['proposals']),'manifest_writes':0,'mathematical_searches':0}
    dump(S/'neutral_lean_loader_repairs_applied.json',result);print(json.dumps(result))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--apply',action='store_true');args=ap.parse_args()
    if args.apply: apply_frozen();return
    assert head(R)==HEAD and head(L)==FINAL
    mr=(R/MANIFEST).read_bytes();m=json.loads(mr);mapping={x['new_path']:x for x in m['moves']}
    scope=set(mapping)|{'calculation/README.md','results/README.md'}|{x['path'] for x in m['additions']};frozen=set(m['historical_inputs']);assert len(scope)==6143 and len(frozen)==49
    dump(INVENTORY,inventory(scope,frozen));gs=GitBatch(R);gl=GitBatch(L)
    try:
        lmr=gl.get(FINAL+':'+LEAN_MAP);lm=json.loads(lmr);lrows={x['new_path']:x for x in lm['moves']}
        target_evidence=[];original_inputs={};final_inputs={}
        for target in TARGETS:
            row=lrows[target];old=gl.get(BASE+':'+row['old_path']);new=gl.get(FINAL+':'+target)
            assert blob(old)==row['old_blob'] and blob(new)==row['new_blob']
            strip_imports=lambda b:b''.join(x for x in b.splitlines(keepends=True) if not x.startswith(b'import '))
            assert strip_imports(old)==strip_imports(new)
            original_inputs[row['old_path']]=old;final_inputs[target]=new
            target_evidence.append({'original_path':row['old_path'],'canonical_path':target,'original_commit':BASE,'canonical_commit':FINAL,'original_blob':blob(old),'canonical_blob':blob(new),'original_sha256':sha(old),'canonical_sha256':sha(new),'non_import_bytes_identical':True,'non_import_sha256':sha(strip_imports(old)),'original_imports':[x.decode().rstrip('\n') for x in old.splitlines(keepends=True) if x.startswith(b'import ')],'canonical_imports':[x.decode().rstrip('\n') for x in new.splitlines(keepends=True) if x.startswith(b'import ')],'mapped_source_row':row})
        accepted=(R/ACCEPTED[0]).read_bytes();assert gs.get(HEAD+':'+ACCEPTED[0])==accepted
        afn=loader(ast.parse(accepted));aroot=seg(accepted,afn.body[0].value);ajs=[seg(accepted,n) for n in joins(afn)]
        proposals=[];extraction_rows=[];patches=[];common_output=None
        for path in REPAIRS:
            before=(R/path).read_bytes();assert gs.get(HEAD+':'+path)==before
            original=gs.get(BASE+':'+mapping[path]['old_path']);tree=ast.parse(before);fn=loader(tree)
            nodes=[(fn.body[0].value,aroot,'repository-root expression')]+[(n,b,'canonical certificate input') for n,b in zip(joins(fn),ajs)];edits=[]
            for n,new,kind in nodes:
                start,end=span(before,n);edits.append({'offset':start,'old':before[start:end].decode(),'new':new.decode(),'kind':kind})
            imp=[n for n in tree.body if isinstance(n,ast.Import) and [a.name for a in n.names]==['itertools','collections','re','sys','os']]
            assert len(imp)==1 and not any(isinstance(n,ast.ImportFrom) and n.module=='pathlib' for n in tree.body)
            end=span(before,imp[0])[1];assert before[end:end+1]==b'\n'
            edits.append({'offset':end+1,'old':'','new':'from pathlib import Path\n','kind':'standard-library root-discovery import'});edits.sort(key=lambda e:e['offset'])
            after=forward(before,edits);assert inverse(after,edits)==before
            atree=ast.parse(after);nfn=loader(atree)
            assert reduced(tree,False)==reduced(atree,True)
            assert parser_bytes(before,fn)==parser_bytes(after,nfn)==parser_bytes(original,loader(ast.parse(original)))
            assert seg(after,nfn)==seg(accepted,afn)
            other_functions=[]
            for n in tree.body:
                if isinstance(n,ast.FunctionDef) and n.name!='_lean_certs':
                    nn=next(x for x in atree.body if isinstance(x,ast.FunctionDef) and x.name==n.name);assert seg(before,n)==seg(after,nn)
                    other_functions.append({'name':n.name,'unchanged_source_sha256':sha(seg(before,n))})
            fake_root='/__p196_exact_original_inputs__/lean/P196'
            ow={os.path.join(fake_root,p.removeprefix('lean/P196/')):b for p,b in original_inputs.items()}
            oo,oreads=extract(loader(ast.parse(original)),'/__p196_original__/'+mapping[path]['old_path'],ow,override_root=fake_root)
            cw={str(R/p):b for p,b in final_inputs.items()};co,creads=extract(nfn,R/path,cw);assert oo==co
            with tempfile.TemporaryDirectory(prefix='p196-loader-relocated-',dir=S) as temp:
                relocated=Path(temp)/'relocated-repository';relocated.mkdir();(relocated/'AGENTS.md').write_text('Isolated path-resolution fixture.\n')
                for target,b in final_inputs.items():
                    dest=relocated/target;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
                file_path=relocated/path;file_path.parent.mkdir(parents=True,exist_ok=True);file_path.write_bytes(after)
                ro,rreads=extract(nfn,file_path);assert ro==oo
                assert [Path(x['path']).relative_to(relocated).as_posix() for x in rreads]==TARGETS
                for item in rreads: item['path']='<relocated-repository>/'+Path(item['path']).relative_to(relocated).as_posix()
            if common_output is None: common_output=oo
            assert common_output==oo
            extraction_rows.append({'path':path,'original_source_path':mapping[path]['old_path'],'original_source_blob':blob(original),'original_source_sha256':sha(original),'original_reads':oreads,'current_root_reads':creads,'relocated_root_reads':rreads,'original_and_current_extraction_equal':True,'original_and_relocated_extraction_equal':True,'current_root_inputs_supplied_from_final_git_tree':True,'relocated_root_inputs_read_from_actual_fixture_files':True})
            proposals.append({'path':path,'original_path':mapping[path]['old_path'],'old_blob':blob(before),'new_blob':blob(after),'before_sha256':sha(before),'after_sha256':sha(after),'before':before.decode(),'after':after.decode(),'old_mode':oct((R/path).stat().st_mode&0o777),'new_mode':oct((R/path).stat().st_mode&0o777),'content_edits':edits,'inverse_bytes_verified':True,'target_evidence':target_evidence,'validation':{'python_parse':True,'approved_nodes_only_ast_equivalence':True,'allowed_added_import':'from pathlib import Path','allowed_expression_replacements':3,'loader_matches_accepted_function_byte_for_byte':True,'accepted_loader_sha256':sha(seg(accepted,afn)),'unchanged_parser_bytes_sha256':sha(parser_bytes(before,fn)),'original4caa_parser_bytes_identical':True,'unchanged_other_functions':other_functions}})
            patches.extend(difflib.unified_diff(before.decode().splitlines(keepends=True),after.decode().splitlines(keepends=True),fromfile='a/'+path,tofile='b/'+path))
        ob=json.dumps(common_output,ensure_ascii=False,separators=(',',':')).encode()
        evidence={'schema_version':1,'source_commit':HEAD,'original_commit':BASE,'final_lean_commit':FINAL,'final_lean_store':str(L),'final_lean_map_sha256':sha(lmr),'verification_scope':'Only isolated _lean_certs extraction and root discovery. No module main, selftest, orbit, search, generation or native execution.','original_extraction_setup':'Exact original function AST; only initial root binding redirected to a virtual whitelist of exact original4caa input blobs.','current_extraction_setup':'Exact proposed function with actual repository markers; reads restricted to canonical paths and supplied exact finalde3bd blobs.','relocated_extraction_setup':'Exact proposed function in a temporary relocated repository with real marker and exact canonical files; actual fixture-file reads, all files removed afterward.','targets':target_evidence,'checks':extraction_rows,'certificate_count':len(common_output),'bases':[x[0] for x in common_output],'edge_counts':[{'base':x[0],'edges':len(x[1])} for x in common_output],'extraction_output_sha256':sha(ob),'extraction_output':common_output,'mathematical_searches':0,'repository_writes':0,'errors':[]}
        dump(EVIDENCE,evidence)
        unchanged=lambda paths:[{'path':p,'sha256':sha((R/p).read_bytes()),'blob':blob((R/p).read_bytes())} for p in sorted(paths)]
        result={'schema_version':1,'source_commit':HEAD,'map_commit':FINAL,'map_sha256':sha(lmr),'computational_manifest_sha256':sha(mr),'script_sha256':sha(Path(__file__).read_bytes()),'applied':False,'scope_paths_scanned':len(scope),'explicit_frozen_inputs':len(frozen),'content_edits_offset_unit':'UTF-8 byte offsets into original before body; inserted spans have old=""; inverse adjusts cumulative byte deltas.','proposed_files':len(proposals),'proposed_edit_blocks':sum(len(x['content_edits']) for x in proposals),'proposals':proposals,'unchanged_accepted_helpers':unchanged(ACCEPTED),'unchanged_explicit_frozen_inputs':unchanged(frozen),'bounded_inventory':{'path':str(INVENTORY),'sha256':sha(INVENTORY.read_bytes())},'extraction_evidence':{'path':str(EVIDENCE),'sha256':sha(EVIDENCE.read_bytes())},'errors':[],'repository_writes':0,'mathematical_searches':0}
        assert head(R)==HEAD
        for p in proposals: assert (R/p['path']).read_text()==p['before']
        dump(PREVIEW,result);PATCH.write_text(''.join(patches))
        print(json.dumps({'preview':str(PREVIEW),'sha256':sha(PREVIEW.read_bytes()),'script_sha256':sha(Path(__file__).read_bytes()),'proposed_files':len(proposals),'edit_blocks':result['proposed_edit_blocks'],'certificate_count':len(common_output),'bases':evidence['bases'],'extraction_sha256':evidence['extraction_output_sha256'],'errors':[],'repository_writes':0}))
    finally: gs.close();gl.close()
if __name__=='__main__': main()
