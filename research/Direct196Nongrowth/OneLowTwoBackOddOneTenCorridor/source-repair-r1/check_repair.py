#!/usr/bin/env python3
"""Exact observed proof delta and failure binding; no native execution."""
import argparse,json,re
from pathlib import Path
from data_parser import pin,decls
from build_repair import MODULE,TARGET,OLD,NEW

def check(root):
    read=lambda n:(root/n).read_text();checks=[]
    def require(n,ok):
      checks.append({'name':n,'passed':bool(ok)})
      if not ok:raise AssertionError(n)
    old=read('history/OriginalSource.lean.txt');new=read('OneLowTwoBackOddOneTenCorridor.lean.txt')
    audit=read('ImportedAudit.lean.txt');packetraw=read('history/OriginalSourcePacket.json')
    packet=json.loads(packetraw);delta=json.loads(read('REPAIR.json'))
    o=decls(old);n=decls(new)
    require('Exact original a3a5 packet',pin(packetraw)=={'bytes':984913,
      'sha256':'78fd25b16828a0dd99455884e63ad7735bececc12a44ed54fce60d72848452c6',
      'git_blob':'a3a5b9daddba5ae5edded3bdf30fdf74c90f3a1b'})
    require('Whole original source retained',old==packet['files']['OneLowTwoBackOddOneTenCorridor.lean.txt']['content'])
    require('Original metadata retained',read('history/OriginalEndpoints.json')==packet['files']['ENDPOINTS.json']['content'])
    require('Complete original imported audit remains byte-identical',audit==packet['files']['ImportedAudit.lean.txt']['content'])
    require('Exactly one old span',old.count(OLD)==1)
    require('Exactly one current span',new.count(NEW)==1)
    require('Complete forward delta',new==old.replace(OLD,NEW,1))
    require('Complete inverse delta',new.replace(NEW,OLD,1)==old)
    require('Exact13-byte growth',pin(new)['bytes']-pin(old)['bytes']==13)
    require('Declaration order unchanged',list(o)==list(n))
    for name in o:
      require('Unchanged complete header '+name,o[name]['header']==n[name]['header'])
      if name!=TARGET:require('Unchanged whole declaration '+name,o[name]['text']==n[name]['text'])
      else:require('Only observed target proof span changed',n[name]['text']==o[name]['text'].replace(OLD,NEW,1))
    endpoints=json.loads(read('ENDPOINTS.json'));oldmeta=json.loads(read('history/OriginalEndpoints.json'))
    expected=dict(oldmeta);expected['source']=pin(new)
    require('Current endpoint metadata changes only source pin',endpoints==expected)
    require('All4 literal endpoint types retained',endpoints['endpoints']==oldmeta['endpoints'])
    require('Unchanged full4 count and arguments',endpoints['full_endpoint_count']==4 and [e['argument_count'] for e in endpoints['endpoints']]==[15,24,19,29])
    require('Full audit remains94133 bytes',pin(audit)=={'bytes':94133,
      'sha256':'a34211fa9990c5a26c2661a09cf1931bb60b5c24298faeabf3c5a662cdd9058e',
      'git_blob':'4456cb3bd3921d14af4733ba6332c08c84d92319'})
    require('No trust escape',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',new))
    require('Observed simplification is exact Nat.add_zero','rw [hTLow,Nat.add_zero]' in n[TARGET]['text'])
    result=json.loads(read('failure/RESULT.json'));receipt=json.loads(read('failure/compile.json'));log=read('failure/compile.log')
    require('Failure log exact supplied identity',pin(log)['sha256']=='2c9a9a8a4a126b4033d853e4b1bdfd05eb1257996a2d3ec056ecaa1135f3f617')
    require('Only one actual error diagnostic',log.count(': error:')==1 and ':511:2: error:' in log)
    require('Observed residual goal retained','⊢ (T p + 0) / 10 = T p / 10' in log)
    require('Actual failed source/audit match original',result['source_sha256']==pin(old)['sha256'] and result['audit_sha256']==pin(audit)['sha256'])
    require('Original failure source owner retained',result['source_commit']=='f22f88475fc3791651e3d83034880b5a985e092e')
    require('Original compile-only failure retained',result['status']=='FAILED' and result['native_processes']==1 and result['old_native']==0 and result['acceptance_credit']==0)
    require('No original replay/audit credited',len(result['stages'])==1 and result['stages'][0]['stage']=='compile' and result['stages'][0]['exit_code']==1)
    require('Exact original log receipt',result['stages'][0]['log_sha256']==pin(log)['sha256'])
    require('Exact actual compile receipt',receipt==result['stages'][0])
    require('Original resource caps retained',receipt['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200})
    require('Repair metadata binds current source',delta['old_source']==pin(old) and delta['current_source']==pin(new))
    require('Repair metadata binds literal spans',delta['old_span']==OLD and delta['new_span']==NEW and delta['occurrences']==1)
    require('Repair metadata binds actual originals',all(delta['observed_failure'][key]==pin(read(path)) for key,path in [
      ('result','failure/RESULT.json'),('compile_receipt','failure/compile.json'),('compile_log','failure/compile.log')]))
    findings=[
      'The original a3a5 module actually failed one compile with the exact trailing-zero goal.',
      'The repair adds Nat.add_zero to one existing rw list, with13 new bytes only.',
      'Every public/private header and every other declaration remains byte-identical.',
      'The complete94133-byte full4 audit remains unchanged.',
      'Current endpoint metadata changes only the source pin; type inventory is unchanged.',
      'Original source packet, source metadata and raw compile/result/receipt remain exact.',
      'No mathematical premise, row, witness, selected bound or proof limit changes.',
      'The old source-only406+23 peer report remains baseline authority, not a current repair review.',
      'The d4cd descendant keeps its source/audit bytes; an explicit API mapping supplies the current parent source.',
      'No native execution, old object read, provider-original request or ref action occurs in this author lane.'
    ]
    report={'schema':'p196-odd-one-ten-corridor-r1-author-checks-v1','status':'PASS_NARROW_SOURCE_DELTA_NATIVE_PENDING',
      'module':MODULE,'source':pin(new),'audit':pin(audit),'original_source':pin(old),
      'full_endpoints':4,'argument_counts':[15,24,19,29],
      'check_count':len(checks),'finding_count':len(findings),'checks':checks,'findings':findings,
      'execution':{'python_data_only':True,'native':0,'provider_original_reads':0,'ref_changes':0}}
    (root/'AUTHOR_CHECKS.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'checks':len(checks),'findings':len(findings),'source':pin(new),'audit':pin(audit)}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    check(Path(ap.parse_args().root))
