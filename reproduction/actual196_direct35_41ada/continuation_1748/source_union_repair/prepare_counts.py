from pathlib import Path
import ast,hashlib,json,re
root=Path('/workspace/scratch/41adaf5a294f/factoring_local'); out=root/'source_union_repair'
orig=(root/'source_history/SourceUnionFactorTable.initial.lean.snapshot').read_text()
table=(root/'lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeClosureFactorTable.lean').read_text()
rows=ast.literal_eval(table.split('private def edgeRowsCached : List ((Nat × Nat) × (Nat × Nat)) :=\n',1)[1].split('\n\nprivate theorem edgeRows_eq_cached',1)[0]);assert len(rows)==872
helper=(root/'table_repair/batch_generic_helpers.lean.txt').read_text()
memhelper=table[table.index('private theorem eraseDups_loop_mem_iff'):table.index('theorem sourcePairs_mem_iff')]
def unique(xs):
 r=[]
 for x in xs:
  if x not in r:r.append(x)
 return r
def pair(x):return f'({x[0]}, {x[1]})'
def triple(x):return f'({pair(x[0])}, {x[1]})'
def ns(x):return '['+', '.join(map(str,x))+']'
def application(x):return f'({ns(x[0])}, {x[1]})'
def route(x):return f'({pair(x[0])}, {application(x[1])})'
def ls(xs,fmt):return '['+', '.join(map(fmt,xs))+']'
def app(names):
 v='[]'
 for n in reversed(names):v=f'({n} ++ {v})'
 return v

def dedup(tag,typ,values,fmt,input_expr,result_name,public_expr,rewrites=''):
 lines=[f'private def {tag}Acc000 : List {typ} := []\n'];acc=[];chunks=[];proofs=[]
 for k,start in enumerate(range(0,len(values),32)):
  part=values[start:start+32];name=f'{tag}Input{k:03}';chunks.append(name)
  lines.append(f'private def {name} : List {typ} := {ls(part,fmt)}\n')
  for x in part:
   if x not in acc:acc.insert(0,x)
  lines.append(f'private def {tag}Acc{k+1:03} : List {typ} := {ls(acc,fmt)}\n')
  pr=f'{tag}Step{k:03}';proofs.append(pr)
  lines.append(f'private theorem {pr} : List.eraseDups.loop {name} {tag}Acc{k:03} = {tag}Acc{k+1:03}.reverse := by rfl\n')
 result=list(reversed(acc));joined=app(chunks)
 lines.append(f'private def {result_name} : List {typ} := {ls(result,fmt)}\n')
 lines.append(f'private theorem {tag}Input_eq : {input_expr} = {joined} := by rfl\n')
 p='(by rfl)'
 for k in reversed(range(len(chunks))):p=f'(eraseDups_join {chunks[k]} {app(chunks[k+1:])} {tag}Acc{k:03} {tag}Acc{k+1:03} {result_name} {proofs[k]} {p})'
 lines.append(f'private theorem {tag}Loop_checked : List.eraseDups.loop {joined} [] = {result_name} := by\n  exact {p}\n')
 lines.append(f'private theorem {tag}_eq_cached : {public_expr} = {result_name} := by\n{rewrites}  rw [{tag}Input_eq]\n  exact {tag}Loop_checked\n')
 return '\n'.join(lines),result

def map_combine(ch,ou,pr,f,lo,hi):
 if hi-lo==1:return ch[lo],ou[lo],pr[lo]
 mid=(lo+hi)//2;a,b,h=map_combine(ch,ou,pr,f,lo,mid);c,d,j=map_combine(ch,ou,pr,f,mid,hi)
 return f'({a} ++ {c})',f'({b} ++ {d})',f'(map_join {f} {a} {c} {b} {d} {h} {j})'

triples=unique([((j,a),b) for (i,a),(j,b) in rows]);assert len(triples)==512
trcode,_=dedup('triples','((Nat × Nat) × Nat)',[((j,a),b) for (i,a),(j,b) in rows],triple,'(Factored.Table.edgeRows.map fun row => ((row.2.1, row.1.2), row.2.2))','triplesCached','triples','  unfold triples\n')
def sources(t):
 (j,a),b=t
 return [i for i in range(45) if ((i,a),(j,b)) in rows]
route_rows=[(t[0],(sources(t),t[1])) for t in triples]
mapfun='(fun row : (Nat × Nat) × Nat => (row.1, (sourceSet row.1.1 row.1.2 row.2, row.2)))'
lines=[f'private def routeRowsCached : List ((Nat × Nat) × (List Nat × Nat)) := {ls(route_rows,route)}\n']
chunks=[];outs=[];ps=[]
for k,start in enumerate(range(0,512,8)):
 a=f'routeRowsInput{k:03}';b=f'routeRowsOutput{k:03}';p=f'routeRowsChecked{k:03}'
 chunks.append(a);outs.append(b);ps.append(p)
 lines += [f'private def {a} : List ((Nat × Nat) × Nat) := {ls(triples[start:start+8],triple)}\n',f'private def {b} : List ((Nat × Nat) × (List Nat × Nat)) := {ls(route_rows[start:start+8],route)}\n',f'private theorem {p} : {a}.map {mapfun} = {b} := by rfl\n']
a,b,p=map_combine(chunks,outs,ps,mapfun,0,len(chunks))
lines.append(f'private theorem routeRows_eq_cached : triples.map {mapfun} = routeRowsCached := by\n  rw [triples_eq_cached]\n  exact {p}\n')
lines.append('private theorem application_map_eq_cached :\n    (triples.map fun row => (sourceSet row.1.1 row.1.2 row.2, row.2)) = routeRowsCached.map Prod.snd := by\n  have h := congrArg (List.map Prod.snd) routeRows_eq_cached\n  simpa only [List.map_map] using h\n')
appcode,apps=dedup('applications','(List Nat × Nat)',[x[1] for x in route_rows],application,'routeRowsCached.map Prod.snd','applicationsCached','applications','  unfold applications\n  rw [application_map_eq_cached]\n');assert len(apps)==312
groupcode,groups=dedup('sourceGroups','(List Nat)',[x[0] for x in apps],ns,'applicationsCached.map Prod.fst','sourceGroupsCached','sourceGroups','  unfold sourceGroups\n  rw [applications_eq_cached]\n');assert len(groups)==63
keycode,keys=dedup('inputKeys','(Nat × Nat)',[(j,a) for (i,a),(j,b) in rows],pair,'(Factored.Table.edgeRows.map fun row => (row.2.1, row.1.2))','inputKeysCached','Factored.Table.targetInputPairs','  unfold Factored.Table.targetInputPairs\n');assert len(keys)==80
pairlemma='''private theorem filter_map_via_pairs {α β γ : Type} [BEq β]
    (xs : List α) (key : α → β) (f : α → γ) (target : β) :
    ((xs.filter fun x => key x == target).map f) =
      (((xs.map fun x => (key x, f x)).filter fun y => y.1 == target).map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : key x == target <;> simp [h, ih]

private theorem targetApplications_eq_cached (target : Nat × Nat) :
    targetApplications target =
      (((routeRowsCached.filter fun row => row.1 == target).map Prod.snd).eraseDups) := by
  unfold targetApplications
  rw [filter_map_via_pairs]
  rw [routeRows_eq_cached]
'''
lens=[len(unique([r[1] for r in route_rows if r[0]==k])) for k in keys];assert lens.count(1)==4 and sum(n for n in lens if n!=1)==508
profile=[];ch=[];ou=[];pr=[]
f='(fun target : Nat × Nat => (targetApplications target).length)'
for k,start in enumerate(range(0,80,4)):
 a=f'routeLengthsInput{k:03}';b=f'routeLengthsOutput{k:03}';p=f'routeLengthsChecked{k:03}';ch.append(a);ou.append(b);pr.append(p)
 profile += [f'private def {a} : List (Nat × Nat) := {ls(keys[start:start+4],pair)}\n',f'private def {b} : List Nat := {ns(lens[start:start+4])}\n',f'private theorem {p} : {a}.map {f} = {b} := by\n  simp only [targetApplications_eq_cached]\n  rfl\n']
a,b,p=map_combine(ch,ou,pr,f,0,len(ch))
profile.append(f'private def routeLengthsValues : List Nat := {ns(lens)}\nprivate theorem routeLengths_profile :\n    Factored.Table.targetInputPairs.map {f} = routeLengthsValues := by\n  rw [inputKeys_eq_cached]\n  exact {p}\n')
countproof='''private theorem triples_count : triples.length = 512 := by rw [triples_eq_cached]; rfl
private theorem applications_count : applications.length = 312 := by rw [applications_eq_cached]; rfl
private theorem sourceGroups_count : sourceGroups.length = 63 := by rw [sourceGroups_eq_cached]; rfl
private theorem singletonGroups_count : singletonGroups.length = 43 := by unfold singletonGroups; rw [sourceGroups_eq_cached]; rfl
private theorem multipleGroups_count : multipleGroups.length = 20 := by unfold multipleGroups; rw [sourceGroups_eq_cached]; rfl
private theorem groupLinks_count : groupLinks = 41 := by unfold groupLinks; rw [sourceGroups_eq_cached]; rfl
private theorem singletonRoutes_count : singletonRoutes.length = 4 := by
  unfold singletonRoutes
  rw [filter_length_map Factored.Table.targetInputPairs
    (fun target => (targetApplications target).length) (fun n => n == 1), routeLengths_profile]
  rfl
private theorem routeLinks_count : routeLinks = 508 := by
  unfold routeLinks
  rw [profile_map Factored.Table.targetInputPairs (fun target => (targetApplications target).length)
    (fun n => if n == 1 then 0 else n) routeLengthsValues routeLengths_profile]
  rfl
'''
proofs=helper+'\n'+trcode+'\n'+'\n'.join(lines)+'\n'+appcode+'\n'+groupcode+'\n'+keycode+'\n'+pairlemma+'\n'+'\n'.join(profile)+'\n'+countproof
(out/'private_counts.lean.txt').write_text(proofs)
(out/'private_membership_helpers.lean.txt').write_text(memhelper)
(out/'generation.json').write_text(json.dumps({'status':'GENERATED_PRIVATE_PROOFS_UNCOMPILED','rows':len(rows),'triples':len(triples),'applications':len(apps),'groups':len(groups),'targets':len(keys),'source_bytes':len(proofs.encode()),'source_sha256':hashlib.sha256(proofs.encode()).hexdigest(),'solver_calls':0,'trajectory_probes':0,'original_definitions_unchanged':True},indent=2)+'\n')
print((out/'generation.json').read_text())
