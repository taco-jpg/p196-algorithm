from pathlib import Path
import json,hashlib,sys
R=Path(__file__).resolve().parent.parent
def fp(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def dump(n,x):(R/n).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
if len(sys.argv)==1:
 excluded={'AUTHOR_DATA_INPUT_RECIPE.json','AUTHOR_DATA_CHECKS.json','BODY_BINDINGS.json','SOURCE_MANIFEST.json'}
 rows=[dict(file=p.relative_to(R).as_posix(),**fp(p)) for p in sorted(R.rglob('*')) if p.is_file() and p.relative_to(R).as_posix() not in excluded]
 dump('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'execution':'PURE_DATA_ONLY','entrypoint':'verifyThreeNineSeventeenthPacket(files,H)','hash_interface':'H = {fingerprint,canon}, from DATA_HASH_HELPERS.js','ordered_paths':True,'rows':rows,'extra_input':'AUTHOR_DATA_INPUT_RECIPE.json itself','reproduce':'node REPRODUCE_DATA.cjs /absolute/path/to/packet','limitations':'No Lean/model/controller/helper/original-provider execution. Historical failures are read as inert text.'})
 print(json.dumps({'recipe_rows':len(rows)}))
else:
 report=json.loads((R/'AUTHOR_DATA_CHECKS.json').read_text());assert report['failed']==[]
 excluded={'BODY_BINDINGS.json','SOURCE_MANIFEST.json'}
 rows=[dict(file=p.relative_to(R).as_posix(),**fp(p)) for p in sorted(R.rglob('*')) if p.is_file() and p.relative_to(R).as_posix() not in excluded]
 dump('BODY_BINDINGS.json',{'schema':1,'rows':rows,'excluded':sorted(excluded),'qualification':'Full exact text identities; self/outer manifest are sealed by Git tree identity.'})
 rows.append(dict(file='BODY_BINDINGS.json',**fp(R/'BODY_BINDINGS.json')))
 rows.sort(key=lambda x:x['file'])
 dump('SOURCE_MANIFEST.json',{'schema':1,'rows':rows,'excluded':['SOURCE_MANIFEST.json'],'qualification':'Manifest self identity is external in the actual Git tree and readback receipt.'})
 print(json.dumps({'files':len(rows)+1,'total_bytes':sum(p.stat().st_size for p in R.rglob('*') if p.is_file()),'checks':report['check_count']}))
