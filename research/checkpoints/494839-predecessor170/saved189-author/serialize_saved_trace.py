from pathlib import Path
import hashlib,json,re
P=Path(__file__).resolve().parent
R=P.parent/'execution01/RESULT_DATA.json'
OUT=P/'generated01';OUT.mkdir(exist_ok=False)
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
raw=R.read_bytes();assert pin(raw)=={'git_blob':'840d4399766b4cb3bf6d69eb4508495c7458546b','bytes':1248669,'sha256':'af0c2f5e68380837ce85b8ed62877678f565795f9df5e13ee9eae522c675fb25'}
result=json.loads(raw);assert result['complete'] and result['counts']=={'selected_decisions':189,'lifted':0,'chosen_path_failures':189,'unknown':0}
rows=result['results'];assert len(rows)==189
def ns(xs):return '['+','.join(str(x) for x in xs)+']'
bindings=[];files=[];groups=[];decls=[]
header='import P196.W20ScalarT240.SavedPathLiftCertificate\n\nnamespace W20ScalarT240.SavedPathLiftGroup{g:02d}\nopen SavedPathLiftCertificate\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
for g in range(21):
 names=[];text=header.format(g=g)
 for i in range(g*9,(g+1)*9):
  row=rows[i];cut=row['first_empty_phase']-22
  assert 2<=cut<=25 and row['frontiers'][cut]==[]
  assert all(row['frontiers'][j] for j in range(cut))
  assert row['lifted'] is False and row['witness'] is None
  frames=[]
  for j in range(cut+1):
   old=row['old_path'][j];domain=row['frontiers'][j]
   assert old['phase']==22+j and old['old_inward'] in (0,1)
   assert len(domain)==len(set(domain)) and all(0<=x<=18 for x in domain)
   frames.append('⟨'+str(old['phase'])+','+ns(old['prefix'])+','+str(old['old_inward'])+','+ns(domain)+'⟩')
  n=f'case{i:03d}';names.append(n)
  text+=f'def {n} : List Frame :=\n  ['+',\n   '.join(frames)+']\n\n'
  text+=f'theorem {n}_checked : checkB {n}=true := by decide +kernel\n\n'
  bindings.append({'case':i,'module':f'P196.W20ScalarT240.SavedPathLiftGroup{g:02d}','definition':n,'kernel_theorem':n+'_checked','preimage':row['preimage'],'future':row['future'],'parameter':row['parameter'],'incoming_context':row['incoming_context'],'incoming_context_index':row['incoming_context_index'],'ports':row['ports'],'initial_domain':row['frontiers'][0],'first_empty_phase':row['first_empty_phase'],'frame_count':cut+1,'old_path_prefix_and_bits':row['old_path'][:cut+1],'domains':row['frontiers'][:cut+1]})
 text+='def entries : List (List Frame) := ['+','.join(names)+']\n\n'
 text+='theorem all_checked : entries.all checkB=true := by\n  simp only [entries,List.all_cons,List.all_nil,'+','.join(n+'_checked' for n in names)+',Bool.true_and]\n\n'
 text+='theorem cases_excluded (frames : List Frame) (hm : frames∈entries)\n    (x : Nat) (hx : x∈initialDomain frames) : ¬Realizes frames x := by\n  exact check_excludes frames (List.all_eq_true.mp all_checked frames hm) x hx\n\n'
 text+='\n'.join('#print axioms '+n+'_checked' for n in names)+'\n#print axioms all_checked\n#print axioms cases_excluded\nend W20ScalarT240.SavedPathLiftGroup'+f'{g:02d}'+'\n'
 name=f'source/P196/W20ScalarT240/SavedPathLiftGroup{g:02d}.lean.txt';q=OUT/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(text);groups.append(g);files.append({'path':name,**pin(q.read_bytes())})
text=''.join(f'import P196.W20ScalarT240.SavedPathLiftGroup{g:02d}\n' for g in groups)+'\nnamespace W20ScalarT240.SavedPathLiftAll189\nopen SavedPathLiftCertificate\nset_option autoImplicit false\nset_option Elab.async false\n\n'
terms=[f'SavedPathLiftGroup{g:02d}.entries' for g in groups];expr=terms[-1]
for term in reversed(terms[:-1]):expr=term+' ++ ('+expr+')'
text+='def entries : List (List Frame) := '+expr+'\n\n'
text+='theorem cases_count : entries.length=189 := by rfl\n\n'
text+='theorem all_checked : entries.all checkB=true := by\n  simp only [entries,List.all_append,'+','.join(f'SavedPathLiftGroup{g:02d}.all_checked' for g in groups)+',Bool.true_and]\n\n'
text+='theorem all_selected_trajectories_excluded (frames : List Frame)\n    (hm : frames∈entries) (x : Nat) (hx : x∈initialDomain frames) :\n    ¬Realizes frames x := by\n  exact check_excludes frames (List.all_eq_true.mp all_checked frames hm) x hx\n\n#print axioms cases_count\n#print axioms all_checked\n#print axioms all_selected_trajectories_excluded\nend W20ScalarT240.SavedPathLiftAll189\n'
name='source/P196/W20ScalarT240/SavedPathLiftAll189.lean.txt';q=OUT/name;q.write_text(text);files.append({'path':name,**pin(q.read_bytes())})
kernel=(P/'SavedPathLiftCertificate.lean.txt').read_bytes();name='source/P196/W20ScalarT240/SavedPathLiftCertificate.lean.txt';(OUT/name).write_bytes(kernel);files.insert(0,{'path':name,**pin(kernel)})
(OUT/'CASE_BINDINGS.json').write_text(json.dumps({'input':pin(raw),'cases':bindings,'transitions_reevaluated':0,'old_queries_replayed':0},indent=2)+'\n')
for f in files:
 s=(OUT/f['path']).read_text();assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
 for m in re.finditer(r'(?m)^(private )?(def|theorem|structure) ([A-Za-z0-9_]+)',s):
  nxt=re.search(r'(?m)^(private )?(def|theorem|structure) |^#print axioms |^end ',s[m.end():]);end=m.end()+nxt.start() if nxt else len(s)
  decls.append({'path':f['path'],'name':m.group(3),'kind':m.group(2),'full':s[m.start():end]})
(OUT/'COMPLETE_DECLARATIONS.json').write_text(json.dumps({'declarations':decls},indent=2)+'\n')
manifest={'schema':'p196-saved189-lift-finite-source-manifest-v1','status':'SOURCE_ONLY_NOT_INVOKED','result':pin(raw),'subjects':23,'finite_groups':21,'cases':189,'axiom_commands':sum((OUT/f['path']).read_text().count('#print axioms ') for f in files),'sources':files,'meaning':'Every listed fixed prefix/bit path has no physical one-coefficient lift from its own listed initial domain. Alternative original trajectories and root/cap exclusions are not claimed.','query_replays':0,'finite_predicate_evaluations_in_serializer':0}
(OUT/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'sources':len(files),'declarations':len(decls),'prints':manifest['axiom_commands'],'total_source_bytes':sum(f['bytes'] for f in files)}))
