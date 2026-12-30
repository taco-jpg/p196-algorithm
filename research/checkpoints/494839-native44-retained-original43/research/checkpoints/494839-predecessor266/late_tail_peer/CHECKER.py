from pathlib import Path
import copy,json,re,shutil,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/root_cp265_late_tail_peer';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
M='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n');return pin(p.read_bytes())
def retain(n,t):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t);return pin(t)
prior=json.loads((R/'semantic_pending/phase17_six_zero_future/coalesced/packet/COMPLETE_API.json').read_text())
cache={s['module'].split('.')[-1]:s for s in prior['whole_sources']}
own_names=['Terminal9FourTenLateTailAlgebra','Terminal9FourTenLateTailActual']
pins={'Terminal9FourTenLateTailAlgebra':'3d9c139ad7b5df4162a372d56e955dfca391c72b','Terminal9FourTenLateTailActual':'11adf0e53e289e60845acf34518fae397138c1a1','Terminal9FourTenProfileDefinitions':'f742e843eb46941b1f25b4b8239a446798263bfc','Terminal9FourTenProfileActual':'c6a5b5a9dffe03e00e43e415730767254ed64cf4','Terminal5ThirteenNineCarryActual':'ff9f5cfb62dbb7b0eceb77c872e3204c59b00c64','Terminal17ThreeFutureActual':'fe12d68fcf22442b0f2ab67a2b58607b9737a791'}
paths={n:R/'root_pending/checkpoint265/source/P196/W20ScalarT240'/(n+'.lean') for n in own_names}
paths.update({n:R/'root_pending/checkpoint263/source/P196/W20ScalarT240'/(n+'.lean') for n in ['Terminal9FourTenProfileDefinitions','Terminal9FourTenProfileActual','Terminal5ThirteenNineCarryActual']})
paths['Terminal17ThreeFutureActual']=R/'semantic_pending/phase17_three_future/decidable_repair/packet/source/P196/W20ScalarT240/Terminal17ThreeFutureActual.lean.txt'
sources=[]
for n in list(paths)+['Spec','OuterHead','ActualPrefixForward','ColumnNormalization','Terminal76BoundaryAlgebra','MovingColumnDualTrap','Terminal17ThreeFutureAlgebra']:
 t=paths[n].read_text() if n in paths else cache[n]['source_text'];pi=pin(t)
 ck(n+' frozen identity',pi['git_blob']==pins.get(n,cache.get(n,{}).get('pin',{}).get('git_blob')))
 role='primary' if n in own_names else 'reference';sp=role+'/P196/W20ScalarT240/'+n+'.lean.txt';retain(sp,t)
 sources.append({'module':M+n,'namespace':re.search(r'^namespace (\S+)',t,re.M).group(1),'role':role,'path':sp,'pin':pi,'source_text':t,'imports':re.findall(r'^import (\S+)$',t,re.M)})
sm={s['module']:s for s in sources};own=[];called=[];prints=[]
for n in own_names:
 s=sm[M+n];own+=parse(s['source_text'],s['module'],s['path'])[1]
 prints += [{'module':s['module'],'command':m.group(),'qualified_name':s['namespace']+'.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',s['source_text'],re.M)]
 ck(n+' no holes or evaluator',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s|^#(?:eval|reduce)',s['source_text'],re.M))
 ck(n+' direct imports retained',all(x in sm for x in s['imports']))
want={'Spec':['capsB','edgeB','clock','advance','leftLow','cut','scalarCarry'],'OuterHead':['headDigit','HeadData','caps_head_data'],'ActualPrefixForward':['forwardPrefix','caps_forward_prefix'],'ColumnNormalization':['lowCarryAt','highCarryAt','highDigitAt','highDigitAt_eq'],'Terminal76BoundaryAlgebra':['step'],'MovingColumnDualTrap':['moving_no_dual_trap'],'Terminal17ThreeFutureAlgebra':['SevenProfile'],'Terminal17ThreeFutureActual':['caps_phase17_seven_third_profile'],'Terminal9FourTenProfileDefinitions':['TenResult','row10','row11','row12','row13','row14','row15','row16','row17'],'Terminal9FourTenProfileActual':['caps_phase9_5121410_fifth_profile'],'Terminal5ThirteenNineCarryActual':['caps_phase5_71039139_actual_profile']}
for n,names in want.items():
 s=sm[M+n];called+=parse(s['source_text'],s['module'],s['path'],names)[1]
norm=copy.deepcopy(next(x for x in prior['called_declarations'] if x['module']==M+'Spec' and x['name']=='norm'));norm['source_file']=sm[M+'Spec']['path'];called.append(norm)
for row in own+called:
 s=sm[row['module']]['source_text'];sp=row['span']
 ck(row['source_scoped_id']+' chars',s[sp['char_start']:sp['char_end']]==row['full'])
 ck(row['source_scoped_id']+' bytes',s.encode()[sp['byte_start']:sp['byte_end']].decode()==row['full'])
 ck(row['source_scoped_id']+' complete split',row['type']+row['separator']+row['body']==row['full'])
 for k in ['type','body','full']:ck(row['source_scoped_id']+' '+k+' identity',pin(row[k])==row[k+'_pin'])
alg=sm[M+own_names[0]]['source_text'];act=sm[M+own_names[1]]['source_text'];od={x['name']:x for x in own}
main=od['caps_phase9_5121410_eleven_fifteen_late_rows'];wrapper=od['caps_phase5_71039139_late_rows']
ck('same caps three bases width5 and p11/15',all(x in main['type'] for x in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 5≤width)','(hp : p=11 ∨ p=15)']))
ck('no caller selection or extra cuts',not any(x in main['type'] for x in ['Selection','TenResult','SevenProfile','noNine','Fin 2']))
ck('three exact retained alternatives',all(x in od['TailRows']['full'] for x in ['B=[17,11,14,10] ∧ C=[10,7,6]','B=[17,11,14,12] ∧ C=[10,7,8] ∧ i=1','B=[17,11,14,13] ∧ C=[10,7,9] ∧ i=0']))
ck('third6 alternative has no extra inlet',od['TailRows']['full'].split('∨')[0].strip().endswith('C=[10,7,6])'))
ck('exact tail formula','(v+1)%10+(14+(v+h)/10)%10' in od['tailThird']['body'])
ck('nine true suffix witnesses',act.count('caps_forward_prefix width rows hc base hb')==9)
for phase,depth,target,bit in [(9,5,5,'a'),(10,5,5,'b'),(11,5,5,'c'),(12,5,4,'d'),(13,4,4,'e'),(14,4,4,'f'),(15,4,4,'g'),(16,4,3,'h'),(17,3,3,'i')]:
 ck('phase'+str(phase)+' actual suffix','obtain ⟨'+bit+','+bit+'a,' in act)
 ck('phase'+str(phase)+' crop depth',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(depth)+r' \(by decide\) \w+ '+str(target)+r' \(by decide\)',act) is not None)
ck('selection from accepted same caps','caps_phase9_5121410_fifth_profile width rows hc base hb hw p hentry' in act and 'rw [acut] at prior' in act)
ck('future from same actual Q17','width rows hc base hb hw3 (tailThird v h.val) actual17' in act and 'rw [icut] at profile' in act)
ck('moving trap identical rows15/16/17','(rows.getD (base+15) []) (rows.getD (base+16) []) (rows.getD (base+17) [])' in act)
ck('moving index4 positive and bounded',"edgeA edgeB' clockA advanceA clockB advanceB 4 (by decide) (by omega)" in act)
ck('moving C index is4-1','(scalarCarry ((base+16+1)%240)) (4-1)=0' in act)
ck('B/C high cuts are actual suffixes','ha.symm.trans hh' in act and 'ia.symm.trans hi' in act)
ck('B low cut from same prefix','rw [actual16,hv]' in act)
ck('previous digit from actual reverse normalization','rw [highDigitAt_eq _ _ 3 (by rw [len16]; omega),value,highB,hv]' in act)
ck('no other-base word identification',not any(x in act for x in ['base+80','base + 80','rows =']))
ck('phase5 exact width6 input',all(x in wrapper['type'] for x in ['(hw : 6≤width)','take 6=[7,10,3,9,13,9]']))
ck('phase5 derives exact p11','width rows hc base hb (by omega) 11 (Or.inl rfl) q9' in wrapper['body'])
native=R/'root_pending/checkpoint265/native';evidence={};versions=[]
for key,folder in [('algebra','fourth10_late_algebra_first'),('failed_actual','fourth10_late_actual_first'),('failed_cut_repair','fourth10_late_actual_cut_repair'),('accepted_actual','fourth10_late_actual_redundant_rfl_repair')]:
 q=native/folder;rec=json.loads((q/'RECEIPT.json').read_text());evidence[key]={}
 for name in ['SOURCE.lean.txt','STDOUT.txt','STDERR.txt','RECEIPT.json']:
  evidence[key][name]=retain('native/'+key+'/'+name,(q/name).read_text())
 ck(key+' source pin',pin((q/'SOURCE.lean.txt').read_bytes())['git_blob']==rec['source_git_blob'])
 ck(key+' stdout hash',pin((q/'STDOUT.txt').read_bytes())['sha256']==rec['stdout_sha256'])
 ck(key+' stderr hash',pin((q/'STDERR.txt').read_bytes())['sha256']==rec['stderr_sha256'])
 if key in ['algebra','accepted_actual']:
  ck(key+' original PASS',rec['status']=='PASS' and rec['exit_code']==0)
  raw=pin(Path(rec['object']).read_bytes());ck(key+' exact original raw',raw['bytes']==rec['object_bytes'] and raw['sha256']==rec['object_sha256'])
  ck(key+' clean audits','sorryAx' not in (q/'STDOUT.txt').read_text())
 else:ck(key+' original rejected',rec['exit_code']==1 and rec['object_bytes'] is None)
 if key!='algebra':versions.append((q/'SOURCE.lean.txt').read_text())
v0,v1,v2=versions
aliases='''  have acut : highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 5=a.val :=
    aa.symm
  have icut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=i.val :=
    ia.symm
'''
expected=v0.replace('\n\n  have prior :=','\n'+aliases+'\n  have prior :=').replace('rw [←aa] at prior','rw [acut] at prior').replace('rw [←ia] at profile','rw [icut] at profile').replace('rw [actual16,actual17,←ia]','rw [actual16,actual17,icut]')
ck('first inverse aliases and three rewrites only',expected==v1)
line='      rw [highDigitAt_eq _ _ 3 (by rw [len16]; omega),value,highB,hv]\n      rfl'
ck('second inverse one redundant rfl only',v1.replace(line,line.rsplit('\n',1)[0])==v2==act)
current_types={x['name']:x['type'] for x in parse(v2,M+own_names[1],'x')[1]}
for j,t in enumerate([v0,v1]):
 for r in parse(t,M+own_names[1],'x')[1]:ck('history'+str(j)+' '+r['name']+' type exact',current_types[r['name']]==r['type'])
 for token in ['import ','set_option ','#print axioms ']:ck('history'+str(j)+' '+token+' unchanged',[x for x in t.splitlines() if x.startswith(token)]==[x for x in v2.splitlines() if x.startswith(token)])
inverse=save('ACTUAL_WHOLE_REPAIR_INVERSES.json',{'versions':[{'pin':pin(t),'source_text':t} for t in versions],'first_change':'Add two typed folded carry equalities and replace three rewrites only.','second_change':'Remove one redundant rfl after rewrite already closes the goal.','all_existing_types_exact':True})
api=save('COMPLETE_API.json',{'schema':'P196_ROOT_LATE_TAIL_PEER_API_V1','own':own,'called':called,'whole_sources':sources,'prints':prints,'counts':{'own':len(own),'called':len(called),'whole_sources':len(sources),'prints':len(prints)},'scope':'Complete two reviewed sources and complete direct project-call contracts; no new transitive native cone claimed.'})
review=save('REVIEW.json',{'status':'CLOSED_NO_MATHEMATICAL_OR_SPECIFICATION_DEFECT','subjects':[sm[M+n]['pin'] for n in own_names],'findings':['The p11/p15 first-inlet selection is discharged by accepted actual TenResult; no Selection or extra carry premise is added.','Nine actual suffixes use identical rows/caps/base. Moving phases12 and16 reduce depth exactly.','The exact formula v=9+4*c+2*e+g preserves all actual ports. Corrected SevenProfile leaves v10,12,13 plus v9,h0,i0.','The v9 candidate has actual row16 prefix[17,11,14,9], low cut4=1, high cut4=0 and previous reverse digit9. Row17 high cut3=0 is moving C index4-1. The moving-dual theorem uses the same row16 scalar exit.','The row16=10 / row17 third6 alternative keeps both inlets; third8 fixes inlet1 and third9 fixes inlet0.','The phase5 wrapper derives actual phase9 p11 from its accepted SAME-row supplier and requires width6.','Both failed Actual originals are retained. Repairs change no declaration type, predicate, import, option or audit.'],'native_qualification':'Root originals3d9c and11ad PASS with3+2 clean audits. This peer performed no compilation, finite-predicate evaluation or query.','evidence':evidence,'api':api,'repair_inverse':inverse})
comparison=save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks,'native_calls':0,'query_calls':0})
shutil.copyfile(__file__,P/'CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_ROOT_LATE_TAIL_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_ROOT_LATE_TAIL_PEER_HANDOFF_V1','status':'CLOSED','review':review,'api':api,'comparison':comparison,'inverse':inverse,'index':index,'counts':{'checks':len(checks),'own':len(own),'called':len(called),'whole_sources':len(sources),'prints':len(prints)},'native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'api':api,'checks':len(checks),'files':len(files)+2},indent=2))
