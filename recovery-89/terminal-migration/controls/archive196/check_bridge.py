#!/usr/bin/env python3
"""Bounded actual native bridge; no archive, research or runtime execution."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path

P = Path(__file__).resolve().parent
BASE = {"commit":"0886440bddc6a87cfeac3353a676a6f7660dd6d5","tree":"0b5e71af522a511b1c1b7427c71b92d2fd94c8a9","files":159306}
TARGET = {"commit":"18d00dc8c0c0256c04342c958f11bd659db863f2","tree":"e11559d6d1289929feb02dc67ea48b9e16b02ba0","files":159502}
PREFIX = "reproduction/verification/source-migration-checks/"
INPUTS = {
 "ACTUAL.json":{"bytes":222857,"git_blob":"78ce8a90757a4957082e22624528b42538f2468d","sha256":"5df703d7986da49637c72b657eb5a1b67ec4b7d3c5a40fd51f2865f6394f8388"},
 "WORK.json":{"bytes":245076,"git_blob":"794652e9004fe8f752b1545ea7d8f5d23dcea05a","sha256":"d68dafcc1ffe1e7f1d2361a60f4a688d42237e62f8941234600c8b825016c79f"},
 "FRESH_COMMIT.json":{"bytes":1238,"git_blob":"b3ee5f1c130e30609f70a914d6fcfeed0f3d53a6","sha256":"1e9f9d92bd4df8371d23445f223fbab0ba92f15227cd782acee8fc4ee458bd7e"},
 "FRESH_ROOT.json":{"bytes":2980,"git_blob":"570ab08aa6e5d7f7e20f5a0158e7176e53ef8d75","sha256":"0b0005ef4bb1a1e96aa85ef29e2819e6b641720b68aaba10d6e331dac2d67976"},
 "NATIVE_HELPER":{"bytes":30576,"git_blob":"9e99c2abd53750ef0a1f6bd769c72f8e46935c91","sha256":"e1161f023e63bdde62a03e3f56fd9ef8c3f4dc323c9116a882a00726b046b64a"}
}


def identity(raw):
 return {"bytes":len(raw),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest()}


def main():
 helper=P.parent/'native172-review/check172.py'
 if not helper.exists():helper=P/'NATIVE_HELPER.py'
 assert identity(helper.read_bytes())==INPUTS['NATIVE_HELPER']
 spec=importlib.util.spec_from_file_location('literal172_native_helpers',helper)
 h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
 # The antecedent main() is never called. Only its literal pure native primitives are reused.
 need=h.need;parse=h.parse;pin=h.pin;maps=h.rows_map;tree=h.tree_id
 raw={n:(P/n).read_bytes() for n in INPUTS if n!='NATIVE_HELPER'}
 for n,b in raw.items():need(pin(b)==INPUTS[n],'Exact whole input '+n,'inputs')
 a,w=parse(raw['ACTUAL.json']),parse(raw['WORK.json'])
 need(a['base']==w['base']==BASE and a['target']==TARGET,'Exact actual endpoints')
 need(w['expected_tree']==TARGET['tree'] and w['expected_files']==TARGET['files'],'Exact target root/count')
 need(a['counts']==w['counts']=={'A':196,'M':0,'D':0,'R':0},'Exact addition-only operation scope')
 need(a['work']==INPUTS['WORK.json'],'Actual work identity')
 c=a['actual_commit'];fresh=parse(raw['FRESH_COMMIT.json'])
 need(c['complete_provider_utf8'].encode()==raw['FRESH_COMMIT.json'] and c['identity']==INPUTS['FRESH_COMMIT.json'] and c['parsed']==fresh,'Fresh whole immutable commit')
 need(fresh['sha']==TARGET['commit'] and fresh['tree']['sha']==TARGET['tree'] and [x['sha'] for x in fresh['parents']]==[BASE['commit']],'Actual commit/root/sole-parent binding')
 frames,dirs=a['actual_native_frames'],w['directories']
 need(frames['']['complete_provider_utf8'].encode()==raw['FRESH_ROOT.json'],'Fresh whole immutable root provider')
 ops={r['path']:r for r in w['operations']}
 need(len(ops)==len(w['operations'])==196,'Unique complete operation domain')
 for path,op in ops.items():
  need(path.startswith(PREFIX) and op['kind']=='A' and op['before'] is None,'Exact archive addition')
  h.normalize({'path':path,'mode':op['after']['mode'],'type':op['after']['type'],'sha':op['after']['git_blob'],'size':op['after']['bytes']},False)
  h.typed_leaf(path.rpartition('/')[2],op['after'])
 need(set(frames)==set(dirs)==h.ancestors(ops) and len(dirs)==56,'Every and only affected native ancestor')
 before_maps={};after_maps={};summaries=[];siblings=immediate=recursive=0
 for path in sorted(dirs,key=lambda q:(-q.count('/'),-len(q),q)):
  d,f=dirs[path],frames[path];need(d['path']==path,'Native frame path')
  before=maps(d['before_entries'])
  if d['before_sha'] is None:need(d['provider'] is None and not before,'Exact directory absence')
  else:need(h.verify_provider(d['provider'],d['before_sha'])[1]==before,'Complete before native provider')
  _,after,rows,nested=h.verify_provider(f['complete_provider_utf8'],d['after_sha'],f['parsed'],f['identity'])
  need(after==maps(d['after_entries']),'Actual complete intended afterimage')
  children={q.rpartition('/')[2]:q for q in dirs if q and q.rpartition('/')[0]==path}
  leaves={q.rpartition('/')[2]:op for q,op in ops.items() if q.rpartition('/')[0]==path}
  need(d['children']==children and d['leaves']==leaves,'Complete immediate operation projection')
  forward=copy.deepcopy(before)
  for name,child in children.items():
   if dirs[child]['before_sha'] is None:need(name not in before,'New child absent')
   else:need(before[name]['type']=='tree' and before[name]['sha']==dirs[child]['before_sha'],'Exact child beforeimage')
   forward[name]={'path':name,'mode':'040000','type':'tree','sha':dirs[child]['after_sha']}
  for name,op in leaves.items():
   need(name not in before,'Selected leaf absent');forward[name]=h.typed_leaf(name,op['after'])
  need(forward==after and tree(forward)==d['after_sha'],'Whole native forward transition')
  inverse=copy.deepcopy(after)
  for name in leaves:del inverse[name]
  for name,child in children.items():
   if dirs[child]['before_sha'] is None:del inverse[name]
   else:inverse[name]=before[name]
  need(inverse==before and (not inverse if d['before_sha'] is None else tree(inverse)==d['before_sha']),'Whole native inverse')
  unchanged=set(before)-set(children)-set(leaves)
  for name in unchanged:need(before[name]==after[name],'Literal untouched sibling')
  siblings+=len(unchanged);immediate+=len(after);recursive+=nested
  before_maps[path],after_maps[path]=before,after
  summaries.append({'path':path,'before':d['before_sha'],'after':d['after_sha'],'immediate_rows':len(after),'literal_siblings':len(unchanged),'actual_provider':f['identity']})
 need(tree(before_maps[''])==BASE['tree'] and tree(after_maps[''])==TARGET['tree'],'Both complete native root hashes')
 need(BASE['files']+len(ops)==TARGET['files'],'Exact relative full file count')
 need(set(before_maps[''])==set(after_maps['']),'Literal root child name domain')
 need({n for n in before_maps[''] if before_maps[''][n]!=after_maps[''][n]}=={'reproduction'},'Sole changed root child')
 protected={}
 for name in ('research','docs','lean','tools','.github'):
  need(before_maps[''][name]==after_maps[''][name],'Literal protected subtree '+name);protected[name]=before_maps[''][name]
 journal=a['construction_journal']
 need(len(journal)==56 and {j['path'] for j in journal}==set(dirs),'Complete acknowledged write domain')
 for j in journal:need(j['status']=='CREATE_ACK' and j['expected']==j['actual']==dirs[j['path']]['after_sha'],'Write/provider identity correspondence')
 result={'schema':'p196.tail624.archive196-native-bridge.v1','status':'PASS_BOUNDED_ACTUAL_NATIVE_BRIDGE','base':BASE,'target':TARGET,'inputs':INPUTS,'counts':w['counts'],'conditions':sum(h.CHECKS.values()),'check_groups':dict(h.CHECKS),'affected_directories':56,'new_directories':sum(d['before_sha'] is None for d in dirs.values()),'actual_immediate_rows':immediate,'recursive_children':recursive,'literal_siblings':siblings,'full_native_forward_inverse':True,'protected_subtrees':protected,'frames':summaries,'archive_source_semantics':'REUSED_ROOT_QUALIFIED_SOURCE_NOT_INDEPENDENTLY_EXECUTED_OR_REREAD','whole_repository_or_native_acceptance':False,'original_endpoint_requests':0,'ref_writes':0}
 (P/'BRIDGE.json').write_bytes(h.encoded(result))
 print(json.dumps({'status':result['status'],'conditions':result['conditions'],'rows':immediate,'siblings':siblings,'bridge':pin(h.encoded(result))},indent=2))


if __name__=='__main__':main()
