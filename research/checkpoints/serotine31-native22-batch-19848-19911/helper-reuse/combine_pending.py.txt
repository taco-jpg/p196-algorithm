#!/usr/bin/env python3
"""Combine frozen pending namespace bodies; no Lean or solver invocation."""
from pathlib import Path
import argparse
import hashlib
import json

SOURCE=Path('/workspace/scratch/e102c19e4b8e/rup19848_19911')
MODULE='P196.FoldedDFAMonitor.Native22Refutation.SavedRupRemaining19848_19909'
HELPER='P196.FoldedDFAMonitor.Native22Refutation.SavedRupClausePermutationTransport'
PLANS=['generation_literal.json','generation_external19600_19665.json','generation_permutation.json']
EXPECTED=[19848,19849,19850,19851,19852,19861,19862,19866,19867,19868]+list(range(19898,19910))

def sha(raw):return hashlib.sha256(raw).hexdigest()
def save(path,raw):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():assert path.read_bytes()==raw,'Refusing changed-file overwrite: '+str(path)
 else:path.write_bytes(raw)
def dump(path,obj):save(path,(json.dumps(obj,indent=2)+'\n').encode())

def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--source-root',type=Path,default=SOURCE)
 parser.add_argument('--output-root',type=Path,default=Path(__file__).resolve().parent)
 args=parser.parse_args();root=args.source_root;out=args.output_root
 modules=[];bindings=[]
 for name in PLANS:
  path=root/'data'/name;raw=path.read_bytes();manifest=json.loads(raw)
  modules+=manifest['modules'];bindings.append({'path':str(path),'sha256':sha(raw)})
 helpers=[m for m in modules if m['module']==HELPER]
 targets=[m for m in modules if m['module']!=HELPER]
 assert len(helpers)==1 and len(targets)==22
 assert sorted(s for m in targets for s in m['saved_actions'])==EXPECTED
 ordered=helpers+sorted(targets,key=lambda m:m['saved_actions'][0])
 imports=sorted({i for m in ordered for i in m['imports'] if i!=HELPER})
 assert not any(i.endswith('SavedRupDirect'+str(s)) for s in EXPECTED for i in imports)
 header=('\n'.join('import '+i for i in imports)+'\n\n/-! Pending local saved-action consumers. Original namespace bodies are\nretained verbatim; the helper is inlined once. Accepted42 targets are\nimports or outside this source and are not re-proved. This source remains\nuncompiled until its own actual gate succeeds. -/\n\n').encode()
 chunks=[header];body_bindings=[];endpoints=[];steps=[]
 for m in ordered:
  raw=(root/m['path']).read_bytes();assert sha(raw)==m['source_sha256']
  starts=[i for i in range(len(raw)) if raw.startswith(b'namespace ',i) and (i==0 or raw[i-1:i]==b'\n')]
  assert starts
  body=raw[starts[0]:]
  assert body.startswith(b'namespace ') and b'\nimport ' not in body
  start=sum(len(c) for c in chunks)
  chunks.append(body);chunks.append(b'\n')
  body_bindings.append({'module':m['module'],'source_path':str(root/m['path']),
   'source_sha256':sha(raw),'body_sha256':sha(body),'body_bytes':len(body),
   'combined_start_byte':start,'combined_end_byte_exclusive':start+len(body),
   'saved_actions':m['saved_actions'],'endpoints':m['endpoints']})
  endpoints+=m['endpoints'];steps+=m['steps']
 combined=b''.join(chunks)
 assert len(endpoints)==83 and len(set(endpoints))==83
 for b in body_bindings:
  body=combined[b['combined_start_byte']:b['combined_end_byte_exclusive']]
  assert sha(body)==b['body_sha256']
 relative='lean/'+MODULE.replace('.','/')+'.lean'
 save(out/relative,combined)
 record={'module':MODULE,'path':relative,'source_sha256':sha(combined),'source_bytes':len(combined),
   'kind':'pending_combined','saved_actions':EXPECTED,
   'representative_saved_ids':sorted({s for m in ordered for s in m['representative_saved_ids']}),
   'endpoints':endpoints,'imports':imports,'steps':steps,'status':'GENERATED_UNCOMPILED'}
 report={'schema':'p196-pending-exact-namespace-body-combination-v1','status':'BODY_EQUALITY_PASS_SOURCE_ONLY',
  'combined_module':MODULE,'source_sha256':sha(combined),'source_bytes':len(combined),
  'input_plans':bindings,'namespace_body_count':len(body_bindings),'action_count':22,'endpoint_count':83,
  'body_bindings':body_bindings,'accepted_targets_included':[],
  'scope':'Exact namespace preservation only; no compiler, solver or new acceptance claim.'}
 dump(out/'body_equality_report.json',report)
 dump(out/'verification_plan.json',{'schema':'p196-r31-pending-combined-plan-v1',
  'status':'GENERATED_UNCOMPILED','generator_sha256':sha(Path(__file__).read_bytes()),
  'modules':[record],'input_plans':bindings,
  'scope':'One pending helper plus22 pending action consumers. Existing65-source plan/history unchanged.'})
 print(json.dumps({'source':str(out/relative),'source_sha256':sha(combined),'source_bytes':len(combined),
  'actions':22,'endpoints':83,'imports':imports,'body_equality':'PASS'},indent=2))
if __name__=='__main__':main()
