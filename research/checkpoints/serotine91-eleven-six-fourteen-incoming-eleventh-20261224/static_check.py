from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
PARENT = BASE.parent / 'incoming_tenth'
module = 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh'
text = (BASE/'ElevenSixFourteenIncomingEleventh.lean.txt').read_text()
parent = (PARENT/'ElevenSixFourteenIncomingTenth.lean.txt').read_text()
meta = json.loads((BASE/'ENDPOINTS.json').read_text())
audit = (BASE/'ImportedAudit.lean.txt').read_text()
checks = []

def check(label, condition, detail=None):
    checks.append({'check':label,'pass':bool(condition),'detail':detail})
    assert condition, label

def pin(s):
    if isinstance(s,str): s=s.encode()
    return {'bytes':len(s),'sha256':hashlib.sha256(s).hexdigest()}

def signature(s,n):
    start=s.index('theorem '+n)+len('theorem '+n)
    h=s[start:s.index(' := by',start)]
    depth,groups,opening=0,[],None
    for i,c in enumerate(h):
        if c=='(':
            if depth==0: opening=i
            depth+=1
        elif c==')':
            depth-=1
            if depth==0: groups.append(h[opening+1:i])
        elif c==':' and depth==0:
            args=[]
            for g in groups: args.extend(g.split(':',1)[0].strip().split())
            return h,h[:i].rstrip(),h[i+1:].strip(),args
    raise AssertionError(n)

def decl(s,n):
    return re.search(r'(?:private )?theorem '+re.escape(n)+r'\b[\s\S]*?(?=\n\n(?:private theorem|theorem|#print))',s).group(0)

def pair(s):
    assert s.startswith('(')
    depth=0
    for i,c in enumerate(s):
        if c=='(': depth+=1
        elif c==')':
            depth-=1
            if depth==0:
                r=s[i+1:].lstrip();assert r.startswith('∧')
                return s[1:i],r[1:].strip()
    raise AssertionError('outer pair')

def top_conjuncts(s):
    depth=0; count=1
    for c in s:
        if c=='(': depth+=1
        elif c==')': depth-=1
        elif c=='∧' and depth==0: count+=1
    return count

names=['physical_three_growths_eleventh','actual196_same_predecessors_eleventh','actual196_eleventh_restriction']
old=['physical_three_growths_tenth','actual196_same_predecessors_tenth','actual196_tenth_restriction']
check('sole direct import',re.findall(r'^import (.+)$',text,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth'])
check('exact public endpoints',re.findall(r'^theorem (\w+)',text,re.M)==names)
check('metadata module and ordered endpoints',meta['module']==module and meta['endpoints']==[module+'.'+n for n in names])
check('audit layout batched',meta['audit_layout']=='batched')
check('namespace exact','namespace '+module+'\n' in text and text.endswith('end '+module+'\n'))
check('elaboration options retained',all(x in text for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']))
check('no placeholder unsafe axiom or unavailable tactic',not re.search(r'\b(sorry|admit|native_decide|unsafe|by_contra)\b|^axiom\s',text,re.M))
check('no new public age future or palindrome binder',not any(re.search(r'\b(hpal|hfuture|hclock|hage|ht[0-9]+)\s*:',signature(text,n)[1]) for n in names))
examples=[]
for i,(n,pn) in enumerate(zip(names,old)):
    h,b,result,args=signature(text,n)
    _,pb,pr,pargs=signature(parent,pn)
    extra='\n    (hu9 : '+('u 9' if i==0 else 'columnSum d L 9')+' = 9)'
    check(n+': entire parent binders plus only SAME U9 equality',b==pb+extra)
    check(n+': exact argument order',args==pargs+['hu9'])
    if i<2:
        retained,new=pair(result)
        check(n+': complete parent conclusion text-identical',retained==pr,pin(retained))
        check(n+': nine new top-level conjuncts including complete branch object',top_conjuncts(new)==9)
    else:
        check('current-only conclusion exact',result=='14 ≤ L ∧ (columnSum d L 10 ≤ 5 ∨ columnSum d L 10 = 9)')
    example='example'+h+' :=\n  '+module+'.'+n+' '+' '.join(args)+'\n'
    examples.append(example)
    check(n+': metadata full type regenerated',example==meta['type_examples'][i])
regenerated=meta['audit_header']+'\n'.join(examples)+'\n'+'\n'.join('#print axioms '+module+'.'+n for n in names)+'\n'
check('complete full3 audit regenerates byte-exact',regenerated==audit,pin(audit))
check('source public axiom prints',re.findall(r'^#print axioms (.+)$',text,re.M)==names)
check('audit public axiom prints',re.findall(r'^#print axioms (.+)$',audit,re.M)==[module+'.'+n for n in names])
for n in ['next_agrees','back_equation','growth_identity']:
    check('helper exact parent copy: '+n,decl(text,n)==decl(parent,n),pin(decl(text,n)))
pd=decl(parent,old[1]);cd=decl(text,names[1])
pt=pd[pd.index('  have hcurrent5 :='):pd.index('  have hphysical :=')]
ct=cd[cd.index('  have hcurrent5 :='):cd.index('  have hphysical :=')]
check('canonical transport exact parent copy',pt==ct,pin(ct))
check('qualified width API derives time internally','DecimalWidthGrowth.numeric196_width_bounds t' in cd and 'have ht3 : 3 ≤ t := by omega' in cd)
check('actual preserves supplied four rows','canonical_exists' not in cd and 't f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8' in cd)
check('actual uses correct parent tail','hf0 hu9 hprevious.2' in cd)
check('wrapper constructs only three actual predecessors',decl(text,names[2]).count('canonical_exists')==3)
check('wrapper uses correct nested parent width','have hLF : L = F+3 := hprevious.1.1.1.1' in decl(text,names[2]))
pr=decl(text,'eleventh_from_tenth')
check('e9 exact nine from SAME current equality','have e9Nine : e 9 = 9 := by omega' in pr)
check('a9 retains fourteen and five split','have a9Cases : a 9 = 14 ∨ a 9 = 5' in pr)
check('A actual f9 balance and cases',all(s in pr for s in ['f 9 + carry f (F-9) = 8 + 10 * carry f 10','have f9Cases : f 9 = 8 ∨ f 9 = 17']))
check('B full coefficient and reflected-cut facts explicit',all(s in pr for s in ['have f8Fifteen : f 8 = 15','have f9Nine : f 9 = 9','have fBack9Zero : carry f (F-9) = 0','have fBack10Zero : carry f (F-10) = 0']))
check('room derives by SAME f9 reflection','have hFexact : F = 10' in pr and 'change f 9 = f 0 at hs' in pr)
check('room stops at F>=11','have hF11 : 10 < F' in pr and '11 < F' not in pr and '12 ≤ F' not in pr)
check('index10 formulas follow room proof',pr.index('have hF11')<pr.index('have fToA10'))
check('next e interval and U remainder explicit',all(s in pr for s in ['have e10Lower : 9 ≤ e 10','have e10Upper : e 10 ≤ 15','have u10Remainder : u 10 = e 10 % 10']))
check('upper proof preserves A and B separately','rcases hbranches with hA | hB' in pr and 'have a10Lower : 7 ≤ a 10' in pr and 'have a10Lower : 9 ≤ a 10' in pr)
newtail=pair(signature(text,names[0])[2])[1]
check('public B has a9=5,f8=15,f9=9','a 9 = 5 ∧ f 8 = 15 ∧ f 9 = 9' in newtail)
check('public actual correlated f cuts retained',all(s in newtail for s in ['f 9 = 8 ∧ carry f 10 = 0 ∧ carry f (F-9) = 0','f 9 = 17 ∧ carry f 10 = 1 ∧ carry f (F-9) = 1','carry f (F-9) = 0 ∧ carry f (F-10) = 0']))
check('U10=5 not excluded by final current bound','u 10 ≤ 5 ∨ u 10 = 9' in newtail and 'u 10 ≤ 4' not in newtail)
check('no unexpanded source placeholders','@@' not in text)

report={'schema':'p196-r91-incoming-eleventh-author-static-checks-v1','status':'PASS_AUTHOR_STATIC_SOURCE_TYPE_PRESERVATION_NO_NATIVE','independent_review':False,'parent_owner':'LOCAL_INCOMING_TENTH_PENDING_REVIEW_AND_IMMUTABLE_ARCHIVE','source':pin(text),'audit':pin(audit),'metadata':pin((BASE/'ENDPOINTS.json').read_bytes()),'checks':checks,'check_count':len(checks),'limitations':['No Lean compilation, replay, type-audit execution or resource measurement.','Parent source is independently reviewed but still awaits original native acceptance.','Author static checks are not independent review or native theorem acceptance.'],'native_executions':0,'inverse_queries':0,'orbit_evaluations':0,'remote_calls':0,'ref_mutations':0}
(BASE/'STATIC_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'source':report['source'],'audit':report['audit'],'report':pin((BASE/'STATIC_CHECKS.json').read_bytes())},indent=2))
