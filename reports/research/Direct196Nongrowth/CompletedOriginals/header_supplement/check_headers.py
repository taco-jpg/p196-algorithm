#!/usr/bin/env python3
import argparse,hashlib,json,re,sys
from pathlib import Path
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('Data-only '+e)
sys.addaudithook(guard)
p=argparse.ArgumentParser();p.add_argument('--inputs',required=True);p.add_argument('--output',required=True);a=p.parse_args();raw=Path(a.inputs).read_bytes();x=json.loads(raw);checks=[]
def ok(n,v):
 checks.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
for k,v in x.items():ok('Exact original '+k,pin(v['content'].encode())==v['pin'])
s=x['source']['content'];audit=x['audit']['content'];meta=json.loads(x['metadata']['content']);old=json.loads(x['original_report']['content'])
ok('Original immutable report',x['original_report']['pin']['git_blob']=='6bcfbc95cbfc6b68c95603db51508cd073bf5f18')
ok('Exact unchanged source',x['source']['pin']==old['source'] and old['source']['git_blob']=='b22f7e08e45d0496f355b0b35c9ef734ed648f19')
ok('Exact unchanged audited source',x['audit']['pin']==old['corrected_audit'] and old['corrected_audit']['git_blob']=='5fa2cfab28660e9e958d5f506d3795411f660908')
def binders(t,prefix):
 assert t.startswith(prefix);i=len(prefix);items=[];pairs={'(':')','{':'}','[':']'}
 while True:
  while t[i].isspace():i+=1
  if t[i]==':':return items,t[i+1:].strip()
  assert t[i] in pairs;start=i;stack=[pairs[t[i]]];i+=1
  while stack:
   c=t[i]
   if c in pairs:stack.append(pairs[c])
   elif c in ')}]':assert c==stack.pop()
   i+=1
  clause=t[start:i];items.append({'names':clause[1:clause.index(':')].split(),'literal':clause})
rows=[]
ok('Exact two metadata endpoints',[q['name'] for q in old['full_endpoint_table']]==meta['endpoints'] and len(meta['endpoints'])==2)
for name,example,prior in zip(meta['endpoints'],meta['type_examples'],old['full_endpoint_table']):
 short=name.split('.')[-1];matches=list(re.finditer(r'^theorem\s+'+re.escape(short)+r'\b',s,re.M));ok('One declaration '+name,len(matches)==1);start=matches[0].start();end=s.index(':= by',start);header=s[start:end].rstrip();args,conclusion=binders(header,'theorem '+short);eargs,_=binders(example,'example')
 ok('Complete proof-delimited header '+name,s[end:end+5]==':= by' and bool(conclusion))
 ok('Full metadata audit example remains exact '+name,example==prior['complete_literal_audit'] and example in audit)
 ok('Every public argument matches metadata '+name,[v['names'] for v in args]==[v['names'] for v in eargs])
 ok('Non-profile premise types match metadata '+name,all(v['literal']==w['literal'] for v,w in zip(args,eargs) if 'hstate' not in v['names']))
 rows.append({'name':name,'complete_public_header':header,'complete_literal_audit':example,'argument_names':[n for v in args for n in v['names']],'argument_count':sum(len(v['names']) for v in args),'original_report_header':prior['complete_public_header'],'source_start_character':start,'proof_start_character':end,'public_conclusion':conclusion})
ok('Original truncated first header disclosed',old['full_endpoint_table'][0]['complete_public_header'].rstrip().endswith('(hNextQ : let Q') and rows[0]['complete_public_header'].startswith(old['full_endpoint_table'][0]['complete_public_header'].rstrip()))
ok('Complete hNextQ premise recovered',any('hNextQ' in v['names'] and ':=' in v['literal'] and v['literal'].endswith(')') for v in binders(rows[0]['complete_public_header'],'theorem '+meta['endpoints'][0].split('.')[-1])[0]))
ok('All original qualified queries exact',re.findall(r'^#print axioms (\S+)',audit,re.M)==meta['endpoints'])
out={'schema':'p196-after-first-four-public-header-report-supplement-v1','status':'PASS_PURE_DATA_HEADER_CORRECTION','reviewer':'verification_route','original_report':x['original_report']['pin'],'source':x['source']['pin'],'audit':x['audit']['pin'],'metadata':x['metadata']['pin'],'scope':'Replace only complete_public_header fields when reading the original report; original source/audit/object/receipts/report remain immutable.','disclosure':'The first original report header stopped at a premise-internal :=. Its complete literal audit was intact. Both corrected headers end at := by.','full_endpoint_table':rows,'check_count':len(checks),'checks':checks,'original133_file_review_repeated':False,'source_changes':0,'native_processes':0,'provider_original_acquisitions':0,'ref_actions':0,'inputs':pin(raw)}
b=(json.dumps(out,ensure_ascii=False,indent=2)+'\n').encode();Path(a.output).write_bytes(b);print(json.dumps({'report':pin(b),'checks':len(checks),'native':0}))
