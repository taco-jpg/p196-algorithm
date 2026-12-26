from pathlib import Path
import json,hashlib,re
root=Path(__file__).resolve().parent
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def put(n,t):
 p=root/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(t.encode());return {'path':n,**pin(p.read_bytes())}
def types(t):
 return {m.group(1):t[m.start():t.index(':= by',m.end())] for m in re.finditer(r'^theorem (\w+)',t,re.M)}
rows=[];files=[];api=[]
for x in json.loads((root/'INPUTS.json').read_text())['rows']:
 old=x['source_text'];assert pin(old.encode())==x['source']
 short=x['module'].split('.')[-1]
 if 'Scaffold' in short:
  edits=[{'old':'have prefix :','new':'have hprefix :'},
   {'old':'(phase22Ten V K) prefix','new':'(phase22Ten V K) hprefix'}]
  reason='Original reserved prefix parser failure'
 else:
  edits=[{'old':'simp only [List.all_append, Bool.and_eq_true]','new':'simp only [List.all_append, Bool.and_eq_true, and_assoc]'}]
  terms=re.findall(r'part[0-9]+_[0-9]+ c',old);assert len(terms)>=3 and len(set(terms))==len(terms)
  reason='Original left-associated goal/right-associated constructor mismatch' if x['diagnostic'] else 'Same exact unqualified conjunction pattern; original outcome not observed'
 new=old
 for e in edits:
  assert new.count(e['old'])==1;new=new.replace(e['old'],e['new'],1)
 inverse=new
 for e in reversed(edits):inverse=inverse.replace(e['new'],e['old'],1)
 assert inverse==old and types(new)==types(old)
 original=put('original/'+short+'.lean.txt',old);current=put('source/'+short+'.lean.txt',new);files.extend([original,current])
 diagnostic=None
 if x['diagnostic']:
  assert pin(x['diagnostic_text'].encode())==x['diagnostic']
  diagnostic=put('diagnostics/'+short+'.stdout.txt',x['diagnostic_text']);files.append(diagnostic)
 prints=re.findall(r'^#print axioms (\S+)',new,re.M);assert prints==re.findall(r'^#print axioms (\S+)',old,re.M)
 assert not re.search(r'\b(sorry|admit|native_decide)\b|^\s*axiom\b',new,re.M)
 row={'module':x['module'],'original':original,'repair':current,'diagnostic':diagnostic,'reason':reason,'inverse_edits':edits,'whole_inverse_exact':True,'all_public_types_exact':True,'prints':prints,'native_status':'REPAIRED_SOURCE_NOT_COMPILED','imports':re.findall(r'^import (\S+)',new,re.M)}
 rows.append(row)
 for name,ty in types(new).items():api.append({'module':x['module'],'name':name,'type':ty,'type_pin':pin(ty.encode()),'old_type_exact':True})
manifest={'schema':'p196-native195-root-proof-only-repairs-v1','status':'SOURCE_ONLY_NOT_INVOKED','baseline_manifest':'e5b04abce6bab93c4e7291b336f759659f3e794c','diagnostic_handoff':'a4ffeecacd603f4a177a902cdaff34644da1bfb6','counts':{'sources':len(rows),'observed_error_repairs':sum(x['diagnostic'] is not None for x in rows),'same_pattern_without_original_outcome':sum(x['diagnostic'] is None for x in rows),'public_types':len(api),'prints':sum(len(x['prints']) for x in rows)},'rows':rows,'source_or_Lean_invocations':0,'old_leaf_certificate_changes':0,'new_axioms':0,'resource_changes':0,'previous_native_results_rewritten':False}
files.append(put('MANIFEST.json',json.dumps(manifest,indent=2)+'\n'))
files.append(put('PUBLIC_TYPES.json',json.dumps({'schema':'p196-native195-root-repair-public-types-v1','declarations':api},indent=2)+'\n'))
for n in ['INPUTS.json','prepare_repairs.py']:files.append({'path':n,**pin((root/n).read_bytes())})
index=put('INDEX.json',json.dumps({'schema':'p196-native195-root-repair-index-v1','files':files},indent=2)+'\n')
print(json.dumps({'counts':manifest['counts'],'index':index,'manifest':files[-4]}))
