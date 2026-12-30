from pathlib import Path
import json,re,shutil,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/frontier_phase11_six_four_peer';I=D/'inputs';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
M='P196.W20ScalarT240.';checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n');return pin(p.read_bytes())
def retain(n,t):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t);return pin(t)
api=json.loads((I/'CURRENT_API.json').read_text());oldapi=json.loads((I/'PREDECESSOR_API.json').read_text());inverse=json.loads((I/'AUTHOR_INVERSE.json').read_text())
ck('exact current API',pin((I/'CURRENT_API.json').read_bytes())['git_blob']=='7ea18065a6709e14b7ffe882dd44ad1d2b1de3bd')
sm={s['module']:s for s in api['whole_sources']};mods=[M+'Terminal11SixFourCarryAlgebra',M+'Terminal11SixFourCarryActual']
alg=sm[mods[0]]['source_text'];act=sm[mods[1]]['source_text'];old=(I/'Terminal11SixFourCarryActual_baseline.lean.txt').read_text()
ck('exact Algebra',pin(alg)['git_blob']=='732f10e3d87784b379b31ff2643b9fa78558467f')
ck('exact Actual',pin(act)['git_blob']=='7f7e20b5e4eec11271f81231ebe805abc154b2df')
ck('exact uninvoked predecessor',pin(old)['git_blob']=='9c19a2a7526ffcb331548ace9abe79fe270b57fa')
for s in api['whole_sources']:
 ck(s['module']+' whole identity',pin(s['source_text'])==s['pin']);retain(s['path'],s['source_text'])
for r in api['own']+api['called']:
 t=sm[r['module']]['source_text'];sp=r['span'];label=r['module']+':'+r['name']
 ck(label+' character span',t[sp['char_start']:sp['char_end']]==r['full'])
 ck(label+' byte span',t.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full'])
 ck(label+' full split',r['type']+r['separator']+r['body']==r['full'])
 ck(label+' source pin',r['source']==pin(t))
 for key in ['type','body','full']:ck(label+' '+key+' pin',pin(r[key])==r[key+'_pin'])
for mod in mods:
 s=sm[mod];t=s['source_text'];rows=parse(t,mod,s['path'])[1]
 ck(mod+' all declarations',{x['name'] for x in rows}=={x['name'] for x in api['own'] if x['module']==mod})
 ck(mod+' imports present',all(x in sm for x in re.findall(r'^import (\S+)$',t,re.M)))
 ck(mod+' no holes or evaluator',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s|^#(?:eval|reduce)',t,re.M))
 ck(mod+' audits represented',len(re.findall(r'^#print axioms (\S+)$',t,re.M))==len([x for x in api['prints'] if x['module']==mod]))
oldrows={x['name']:x for x in parse(old,mods[1],'history')[1]};newrows={x['name']:x for x in parse(act,mods[1],'current')[1]}
for n,r in oldrows.items():
 ck(n+' unchanged type',r['type']==newrows[n]['type'])
 if n!='caps_phase11_1764_profile':ck(n+' unchanged full proof',r['full']==newrows[n]['full'])
before='  rw [value13,← ca] at rec13'
after='''  have ccut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=c.val :=
    ca.symm
  rw [value13,ccut] at rec13'''
ck('one-region repair',old.replace(before,after)==act);ck('inverse restore',act.replace(after,before)==old)
for token in ['import ','set_option ','#print axioms ']:ck(token+' unchanged',[x for x in old.splitlines() if x.startswith(token)]==[x for x in act.splitlines() if x.startswith(token)])
ck('unchanged complete Algebra',alg==(I/'Terminal11SixFourCarryAlgebra_baseline.lean.txt').read_text())
ck('called contracts unchanged',api['called']==oldapi['called'])
ck('13 audit selectors unchanged',api['prints']==oldapi['prints'] and len(api['prints'])==13)
ck('complete norm equation type',next(x for x in api['called'] if x['name']=='norm')['type']=='def norm : List Nat → Nat → List Nat × Nat')
main=newrows['caps_phase11_1764_profile'];dead=newrows['twelve_no_high']
ck('same caps width4 entry',all(t in main['type'] for t in ['(hc : capsB width rows=true)','(hb : base=0 ∨ base=80 ∨ base=160)','(hw : 4≤width)','take 4=[1,7,6,4]']))
ck('no extra caller gate',not any(t in main['type'] for t in ['Selection','FutureProfile','Fin 2','PairProfile']))
ck('exact output',all(t in main['type'] for t in ['(scalarCarry (base+11)) 4=1','(scalarCarry (base+12)) 4=0','take 4=[3,14,12,9]','take 3=[8,8,2]']))
ck('future on identical take3','width rows hc base hb hw3 6 (by decide) entry3' in act)
ck('future actual cut13 index2','_n6,_cut11,cut13,_cut15' in act)
ck('normalized actual cut3','rw [value13,ccut] at rec13' in act and 'rec13.symm.trans cut13' in act)
ck('first port distinct inlets','first_port a.val b.val c.val ab bb cb low' in act)
for phase,depth,target,bit in [(11,4,4,'a'),(12,4,3,'b'),(13,3,3,'c'),(14,3,3,'d'),(15,3,3,'e'),(16,3,2,'f')]:
 ck('phase'+str(phase)+' actual suffix','obtain ⟨'+bit+',' in act)
 ck('phase'+str(phase)+' crop',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(depth)+r' \(by decide\) \w+ '+str(target)+r' \(by decide\)',act) is not None)
ck('moving same A11 B12 C13','(rows.getD (base+11) []) (rows.getD (base+12) []) (rows.getD (base+13) [])' in dead['body'])
ck('moving positive index4 width4','e11 e12 clock11 advance11 clock12 advance12 4 (by decide) hw' in dead['body'])
ck('moving actual C cut3','(ca.symm.trans c1)' in act)
ck('lowA0 lowB1 from actual prefixes',all(t in dead['body'] for t in ['exact low11_four _ (leftLow_le_one _ _)','exact low12_nine _ (leftLow_le_one _ _)']))
ck('previous B digit zero','rw [value12,hb12] at h' in dead['body'])
ck('shared A scalar endpoint supplier','endA.trans exitA.symm' in sm[M+'MovingColumnDeadEnds']['source_text'])
ck('moving target index i-1','(i-1)=1' in next(x for x in api['called'] if x['name']=='moving_no_high_dead_end')['type'])
ck('lowC branch exact late chain',all(t in act for t in ['take 3=[8,8,3]','take 3=[17,16,6]','take 3=[8,15,13]','take 3=[17,11,7+e.val]','take 2=[10,9+e.val]']))
ck('phase17 same caps and bound','width rows hc base hb hw2 (9+e.val) (by omega) q17' in act)
ck('phase17 accepted four values',all(t in next(x for x in api['called'] if x['name']=='caps_phase17_pair_second_cover')['type'] for t in ['k=0','k=2','k=5','k=7']))
ck('no different-base row identity',not any(t in act for t in ['base+80','base + 80','rows =']))
ck('original was uninvoked',inverse['native_invocations']==0)
ap=retain('API.json',(I/'CURRENT_API.json').read_text());iv=retain('AUTHOR_INVERSE.json',(I/'AUTHOR_INVERSE.json').read_text());retain('history/UNINVOKED_9c19.lean.txt',old)
si=save('SOURCE_INDEX.json',{'subjects':[{'module':m,'pin':sm[m]['pin'],'path':sm[m]['path'],'status':'NOT_INVOKED_AT_PEER'} for m in mods],'api':ap,'inverse':iv})
review=save('REVIEW.json',{'status':'CLOSED_WITH_EXACT_PRE_NATIVE_PROOF_REPAIR','subjects':[sm[m]['pin'] for m in mods],'mathematical_findings':['The SAME phase11 take3 prefix invokes the accepted future theorem with its literal lower-six premise. Actual H13cut2=0 forces H11cut4=1.','If H12cut4=1 and H13cut3=1, moving12 has A11 cuts4 low0/high1, B12 cuts4 low1/high1, C13 cut3 high1 and previous B digit(9+1)%10=0. The accepted high-dead-end theorem uses shared A11 scalar exit at the terminal cut.','If H12cut4=1 and H13cut3=0, the exact SAME-row chain reaches Q17.take2=[10,9+e], with actual binary e. The accepted pair cover0/2/5/7 excludes it.','No independent suffix choice, caller Selection, periodic row identity or strengthened width premise is introduced.','The exact public conclusion is H11cut4=1,H12cut4=0,Q12.take4=[3,14,12,9],Q13.take3=[8,8,2] at width>=4.'],'source_finding':{'predecessor':'9c19a2a7526ffcb331548ace9abe79fe270b57fa','diagnosis':'Reverse ca rewriting compared unfolded norm/drop with folded highCarryAt, matching the previously observed Lean4.19 failure pattern. This predecessor had never been invoked.','successor':'7f7e20b5e4eec11271f81231ebe805abc154b2df','repair':'One typed ccut alias and its rewrite only; all existing types and other full proofs are exact.'},'qualification':'Source/math/API review only. No native, finite-predicate or query evaluation. Runtime owns first native.','api':ap,'inverse':iv})
comparison=save('COMPARISON.json',{'passed':len(checks),'failed':0,'checks':checks,'native_calls':0,'query_calls':0})
shutil.copyfile(__file__,P/'CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_PHASE11_SIX_FOUR_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'status':'CLOSED_SOURCE_MATH_API_NATIVE_PENDING','subjects':[sm[m]['pin'] for m in mods],'review':review,'source_index':si,'api':ap,'inverse':iv,'comparison':comparison,'index':index,'checks':{'passed':len(checks),'failed':0},'counts':api['counts'],'native_calls':0,'query_calls':0})
print(json.dumps({'handoff':handoff,'index':index,'review':review,'checks':len(checks),'files':len(files)+2},indent=2))
