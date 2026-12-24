from pathlib import Path
import re,hashlib,json
p=Path('/tmp/p196_r77_word40_review');info=json.loads((p/'original_readback_binding.json').read_text())
for f in info['sources']:
 b=(p/f['name']).read_bytes();g=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest();assert g==f['git_blob'],(f['name'],g)
jp=p/'original_job159712362464.log';s=jp.read_text()
if not info['raw_job_ends_newline'] and len(s)==info['raw_job_characters']+1 and s.endswith('\n'):s=s[:-1];jp.write_text(s)
assert len(s)==info['raw_job_characters']
a=(p/'WordImportedTypeAudit.lean.txt').read_text();lines=a.splitlines();endpoints=[]
for i,line in enumerate(lines,1):
 m=re.match(r'-- Endpoint (\d+): (\S+)',line)
 if m:endpoints.append({'ordinal':int(m[1]),'endpoint':m[2],'marker_line':i,'diagnostics':[]})
assert len(endpoints)==40
matches=list(re.finditer(r'ImportedAudit\.lean:(\d+):(\d+): error: unused variable `([^`]+)`',s));errors=[line for line in s.splitlines() if 'error:' in line]
assert len(matches)==len(errors)==120
records=[]
for m in matches:
 row,col,name=int(m[1]),int(m[2]),m[3];line=lines[row-1];assert line[col:col+len(name)]==name,(row,col,name,line)
 endpoint=max((e for e in endpoints if e['marker_line']<row),key=lambda e:e['marker_line'])
 assert re.search(r'\b'+re.escape(name)+r'\s*:',line[col:]),(row,name)
 d={'source_line':row,'source_column_zero_based':col,'binder':name,'endpoint':endpoint['endpoint'],'diagnostic':m[0]};records.append(d);endpoint['diagnostics'].append({'line':row,'column_zero_based':col,'binder':name})
assert len({(d['source_line'],d['source_column_zero_based']) for d in records})==120
for i,e in enumerate(endpoints):
 end=endpoints[i+1]['marker_line']-1 if i+1<len(endpoints) else len(lines)
 block='\n'.join(lines[e['marker_line']:end]);proof=re.search(r':=\s*([A-Za-z0-9_.]+)\s*\n',block);assert proof and proof[1]==e['endpoint'];e['original_rhs']=proof[1];e['example_block']=block.split('#print axioms')[0].strip()
 for d in e['diagnostics']:
  n=d['binder'];assert len(re.findall(r'\b'+re.escape(n)+r'\b',e['example_block']))==1,(e['endpoint'],n,'name appears outside its unused declaration')
result={'schema':'p196-r77-word40-original-diagnostic-correspondence-v1','status':'PASS_ORIGINAL120_DIAGNOSTICS_BOUND_TO_EXACT40_INTENDED_AUDIT','run':info['run'],'job':info['job'],'source_commit':info['source_commit'],'audit':{'sha256':hashlib.sha256(a.encode()).hexdigest(),'bytes':len(a.encode()),'git_blob':'b09542aeb8e596565f50f922e3dcc83c590a7653'},'raw_provider_job_log':{'sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode()),'characters':len(s),'original_provider_bytes_preserved':True},'error_count':120,'all_errors_are_unused_binders':True,'all120_positions_match_exact_original_source':True,'all120_binder_names_have_no_other_occurrence_in_their_example':True,'endpoint_count':40,'endpoints_with_diagnostics':sum(bool(e['diagnostics']) for e in endpoints),'source_file_git_blobs_verified':info['sources'],'endpoints':endpoints,'diagnostics':records,'corrected_audit_review':'Await current owner88 corrected source; no replacement created here.','native_gate_conclusion':'Original final audit failed; no new acceptance claimed.','operations':{'native_calls':0,'producer_source_edits':0,'audit_edits':0,'object_decodes':0,'workflow_or_ref_mutations':0},'mathematical_scope':'Only exact intended-type and diagnostic binding; no signed-C++ execution/overflow correctness or original196 all-time entry conclusion.'}
q=p/'original_diagnostic_correspondence.json';q.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['endpoints','diagnostics','source_file_git_blobs_verified']},indent=2))
print('endpoint-counts',[(e['ordinal'],len(e['diagnostics'])) for e in endpoints])
