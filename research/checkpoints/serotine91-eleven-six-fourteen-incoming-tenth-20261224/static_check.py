from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
PARENT = BASE.parent / 'incoming_ninth'
module = 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth'
text = (BASE/'ElevenSixFourteenIncomingTenth.lean.txt').read_text()
parent = (PARENT/'ElevenSixFourteenIncomingNinth.lean.txt').read_text()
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

names=['physical_three_growths_tenth','actual196_same_predecessors_tenth','actual196_tenth_restriction']
old=['physical_three_growths_ninth','actual196_same_predecessors_ninth','actual196_ninth_restriction']
check('sole direct import',re.findall(r'^import (.+)$',text,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth'])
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
    extra='\n    (hu8 : '+('u 8' if i==0 else 'columnSum d L 8')+' = 9)'
    check(n+': entire parent binders plus only SAME U8 equality',b==pb+extra)
    check(n+': exact argument order',args==pargs+['hu8'])
    if i<2:
        retained,new=pair(result)
        check(n+': complete parent conclusion text-identical',retained==pr,pin(retained))
        check(n+': fourteen new conjuncts',new.count('∧')+1==14)
    else:
        check('current-only conclusion exact',result=='13 ≤ L ∧ (columnSum d L 9 ≤ 2 ∨ columnSum d L 9 = 9)')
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
check('actual preserves supplied four rows','canonical_exists' not in cd and 't f a e d F A E L hf ha he hd hL hcurrent hu6 hu7' in cd)
check('actual uses correct parent tail','hf0 hu8 hprevious.2' in cd)
check('wrapper constructs only three actual predecessors',decl(text,names[2]).count('canonical_exists')==3)
check('wrapper uses correct nested parent width','have hLF : L = F+3 := hprevious.1.1.1' in decl(text,names[2]))
pr=decl(text,'tenth_from_ninth')
check('e8 exact nine from SAME current equality','have e8Nine : e 8 = 9 := by omega' in pr)
check('a8 thirteen uses explicit threshold cases',all(s in pr for s in ['have a8Thirteen : a 8 = 13','by_cases hsmall : a 8 ≤ 8','by_cases hnine : a 8 = 9']))
check('f8 exact carry balance and split','f 8 + carry f (F-8) = 6 + 10 * carry f 9' in pr and 'have f8Cases : f 8 = 6 ∨ f 8 = 15' in pr)
check('room derives by SAME reflection','have hFexact : F = 9' in pr and 'change f 8 = f 0 at hs' in pr)
check('fixed reflected indices explicitly exposed',all(s in pr for s in ['change carry f (F-8)','change carry a (A-8)','change carry a (A-9)','change carry e (E-9)']))
check('index9 formulas follow room proof',pr.index('have hF10')<pr.index('have fToA9'))
check('e9 interval and U9 remainder explicit',all(s in pr for s in ['have e9Lower : 9 ≤ e 9','have e9Upper : e 9 ≤ 12','have u9Remainder : u 9 = e 9 % 10']))
check('correct lower bound five retained','have a9Lower : 5 ≤ a 9' in pr and 'have a9Upper : a 9 ≤ 16' in pr)
check('new physical tail does not discard a9=5', '5 ≤ a 9 ∧ a 9 ≤ 16' in pair(signature(text,names[0])[2])[1] and '6 ≤ a 9' not in pair(signature(text,names[0])[2])[1])

report={'schema':'p196-r91-incoming-tenth-author-static-checks-v1','status':'PASS_AUTHOR_STATIC_SOURCE_TYPE_PRESERVATION_NO_NATIVE','independent_review':False,'parent_owner':'LOCAL_REVIEWED_INCOMING_NINTH_PENDING_IMMUTABLE_ARCHIVE','source':pin(text),'audit':pin(audit),'metadata':pin((BASE/'ENDPOINTS.json').read_bytes()),'checks':checks,'check_count':len(checks),'limitations':['No Lean compilation, replay, type-audit execution or resource measurement.','Parent source is independently reviewed but still awaits original native acceptance.','Author static checks are not independent review or native theorem acceptance.'],'native_executions':0,'inverse_queries':0,'orbit_evaluations':0,'remote_calls':0,'ref_mutations':0}
(BASE/'STATIC_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'source':report['source'],'audit':report['audit'],'report':pin((BASE/'STATIC_CHECKS.json').read_bytes())},indent=2))
