from pathlib import Path
import hashlib, json, re

HERE=Path(__file__).resolve().parent
ROOT=Path('/dev/shm/p196_2fda_native149/recovered160-orbit-nine-nine-predecessors')
OLD=Path('/dev/shm/p196_2fda_native149/recovered159-orbit-eighteen-nongrowing')
AUTHOR=Path('/dev/shm/p196_2fda_native149/orbit-eighteen-nongrowing-author160')
MODULE='P196.Actual196OneGrowthFirstHitNineNinePredecessors'
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def write(p,b):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);p.chmod(0o444)
def data(p,x):write(p,(json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode())
assert not ROOT.exists()
base=json.loads((OLD/'reports/import-closure.json').read_text())
gate=json.loads((OLD/'attempt002/result.json').read_text())
assert gate['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
parent_module='P196.Actual196OneGrowthFirstHitEighteenNongrowing'
inherited=base['rows']+[{'module':parent_module,'source':gate['source'],'object':gate['object'],'imports':base['candidate_imports'],'source_path':str(OLD/'sources/P196/Actual196OneGrowthFirstHitEighteenNongrowing.lean'),'object_path':str(OLD/'attempt002/candidate.olean'),'qualification':'EXACT_NATIVE_PASS4_PARENT_CURRENT_INDEPENDENT_PEER_AND_CANONICAL_ADOPTION_PENDING'}]
rows=[]
for old in inherited:
 row={'module':old['module'],'imports':old['imports']}
 for kind,folder,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
  src=Path(old[kind+'_path']);before=src.stat();b=src.read_bytes();after=src.stat()
  assert (before.st_size,before.st_ino,before.st_mtime_ns)==(after.st_size,after.st_ino,after.st_mtime_ns)
  assert pin(b)==old[kind]
  dest=ROOT/folder/(old['module'].replace('.','/')+suffix);write(dest,b)
  row[kind]=old[kind];row[kind+'_path']=str(dest);row['reused_'+kind+'_path']=str(src)
 rows.append(row)
source=(HERE/'Actual196OneGrowthFirstHitNineNinePredecessors.lean').read_bytes()
write(ROOT/'sources/P196/Actual196OneGrowthFirstHitNineNinePredecessors.lean',source)
endpoints=['Actual196OneGrowthFirstHitNineNinePredecessors.'+x for x in re.findall(r'^#print axioms (\w+)\s*$',source.decode(),re.M)]
assert len(endpoints)==5
old_driver=(OLD/'run_gate.py').read_text();driver=old_driver
edits=[{'old':"MODULE='P196.Actual196OneGrowthFirstHitEighteenNongrowing'",'new':"MODULE='P196.Actual196OneGrowthFirstHitNineNinePredecessors'"},{'old':'p196.orbit.global-k1-eighteen-nongrowing.strict-plan.v1','new':'p196.orbit.global-k1-nine-nine-predecessors.strict-plan.v1'},{'old':'p196.orbit.global-k1-eighteen-nongrowing.strict-result.v1','new':'p196.orbit.global-k1-nine-nine-predecessors.strict-result.v1'}]
for e in edits:assert driver.count(e['old'])==1;driver=driver.replace(e['old'],e['new'])
write(ROOT/'run_gate.py',driver.encode())
data(ROOT/'reports/driver-derivative.json',{'prior':pin(old_driver.encode()),'current':pin(driver.encode()),'edits':edits,'full_prior':old_driver,'full_current':driver})
closure={'schema':'p196.NineNinePredecessors160.ExactTenParentClosure.v1','status':'CURRENT_SOURCE001_UNEXECUTED','author':'/root/orbit_route','module':MODULE,'candidate_source':pin(source),'candidate_imports':[parent_module],'candidate_object':None,'rows':rows,'inherited_complete_parent_rows':inherited,'project_edges':[[r['module'],x] for r in rows for x in r['imports'] if x.startswith('P196.')]+[[MODULE,parent_module]],'standard_edges':[[r['module'],x] for r in rows for x in r['imports'] if not x.startswith('P196.')],'expected_input_pairs':10,'expected_input_members':20,'nodes_with_candidate':11,'source_bytes':sum(r['source']['bytes'] for r in rows),'object_bytes':sum(r['object']['bytes'] for r in rows),'compiler':base['compiler'],'checker':base['checker'],'limits':base['limits'],'toolchain':base['toolchain'],'endpoints':endpoints,'driver':pin(driver.encode()),'reused_parent_native':pin((OLD/'attempt002/result.json').read_bytes()),'current_parent_author_intake':pin((AUTHOR/'final-intake.json').read_bytes()),'current_parent_author_index':pin((AUTHOR/'final-index.json').read_bytes()),'current_parent_independent_peer':'PENDING_ROOT_ASSIGNMENT','accepted_rebuilds':0,'parent_proof_replays':0,'parent_codecs':0,'scope':'All actual incoming modes of the same [9,9,0 or5] row and every old witness remain. No triple exclusion or global result is claimed.'}
data(ROOT/'reports/import-closure.json',closure);data(ROOT/'reports/current-endpoints.json',endpoints)
receipt={'status':'EXACT_TEN_PARENT_MATERIALIZATION_NO_NATIVE_INVOCATION','source':pin(source),'closure':pin((ROOT/'reports/import-closure.json').read_bytes()),'driver':pin(driver.encode()),'parent_pairs':10,'native_invocations':0,'codec_invocations':0,'parent_proofs':0,'new_source_math_status':'UNEXECUTED_CANDIDATE'}
data(HERE/'preparation.json',receipt);print(json.dumps(receipt))
