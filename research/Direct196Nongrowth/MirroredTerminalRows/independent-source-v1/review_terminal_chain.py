#!/usr/bin/env python3
"""Independent source/API review of three frozen terminal modules.

This program reads text and JSON only. It never imports a source-packet
program, Lean module, compiler, native engine, workflow, or runtime.
"""
import argparse
import hashlib
import importlib.util
import json
import pathlib
import re

PINS = {
 'BRIDGE_PACKET.json': (107883,'8f5abfc8854b0d124bdad167778c62eed9ea8400bf5aef3b5acebeb1e00e7203','20ebc2d40e5c54fc077eb9b5b6ea21c5aee2c98e'),
 'GENERIC_PACKET.json': (179648,'446488a36537d8a619c3fdf3cd15ddda6f9dd7e549320d29b656ad57d982aa37','86cc9fc01e350b9145ed6ec674da7c1463c844aa'),
 'ACTUAL_PACKET.json': (1724895,'ee517928a8707f70061e74073cd1679728eab96fec79495fe30ace71555327a5','406893e1bf8781adfd08a9e3e13d851580b4771c'),
 'ACCEPTED_E17_SOURCE.lean.txt': (16201,'67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc','1759466e0858008f23e6d2e4315880c19ca0e60d'),
 'ACCEPTED_E17_APPROVAL.json': (22424,'545d511aea054e346a11088753e003307985add6db05f95cb21114388e9aa861','f93b69f1ed46931473590e7d7ee4aa929a54ff2d'),
 'PRIOR_GENERIC_REVIEW.json': (44080,'96b46d005a828ec0c13a11a70c4f0554722c2422437e884132ab2d234b38f85b','b14423bf8640f1cdb340a8721f2eb190334818c9'),
 'PRIOR_ACTUAL_REVIEW.json': (370376,'6a002885241a0fb0a84ae1a636e5e4cb3926df10e6e900ed0a52f74eef514e01','a7c14cbb549cd46f0c26e21b04966f7a4ef867e9'),
 'type_parser.py': (32915,'027a0199801b6b21a95d585c1853270a0cc938631dd71950fbd7dd265b36f5a3','0947f67593574c1b60596e0ade2a2e56e8268e3b'),
 'Foundation.lean.txt': (218799,'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57','8a865176625283648a8a20dd2411ed77670eb0a2'),
 'REVIEWER_HISTORY.json': (194748,'bc00fc320336074d9593ee7285e414a696e01589fae171379c9c9b0d5848af70','dd36cf19baa6854e909d0edb858c79f44c12550b'),
}
ROOT_NS='P196.Direct196Nongrowth.'
MODS={
 'BRIDGE': ROOT_NS+'ElevenFiveFourMirroredTerminalRows',
 'GENERIC': ROOT_NS+'ElevenFiveFourMirroredPairedTerminal',
 'ACTUAL': ROOT_NS+'ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedTerminal',
}
NAMES={
 'BRIDGE':'actual_reflected_mirrored_terminal_rows',
 'GENERIC':'paired_first_non_nine_terminal_profiles',
 'ACTUAL':'actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_paired_terminal',
}
COUNTS={'BRIDGE':14,'GENERIC':12,'ACTUAL':13}
SOURCE_PINS={
 'BRIDGE':(11041,'fd94263b0bcfccff25c63926463b3f669978979b6b1fe4aaebf05ecf4db6a925','84388b232f1738e73ea93c7c0a79e4ca0f402905'),
 'GENERIC':(6115,'8ec86ea85033b495a3ce847b7966b05cab267377f083a18a00d3825666909d2e','f432cb46eed8e5dff4bf1ede35763e75be386806'),
 'ACTUAL':(64514,'a3654c3a1db8ab406ae37c333715fd5a231a59c810abaf8bf7065ab2c4b44868','996f4523bf60f39ea3eb2e36be2f74c57d5b3d27'),
}
AUDIT_PINS={
 'BRIDGE':(2568,'c200db0fce40fe8e5f138480a30de610554e115011dccc550cb09ba158153402','774df045ad533eb389778d9e5e66ec855ee050bd'),
 'GENERIC':(15372,'f5a4b2cf6e98eacbc5491a3e119905e12680edc7dce4c43b8b8fe81d05ef9a2e','6b7e6a562ab489b0908b4cd3d5e8d0b0344ea3cc'),
 'ACTUAL':(364091,'014c8f122cffdbbe5f21c697ec567519876abda263a5d8ba66bac98aa0b1520d','74fd330e3b394a1f993592da3eb69ee67c43e88e'),
}
ROWS=[
 (9,9,9,9,1,0,1,0,1,0),
 (12,4,9,9,0,0,1,1,0,0),
 (13,6,14,9,0,1,1,1,0,1),
 (13,7,15,10,1,0,0,1,0,1),
 (13,7,15,11,1,0,1,1,0,1),
 (14,8,17,14,0,0,0,1,0,1),
 (14,9,9,9,1,0,1,1,1,0),
]
VARS='x t r q eta theta phi ul tl rl'.split()

def pin(value):
 raw=value.encode('utf-8') if isinstance(value,str) else value
 return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())

def descriptor(t):
 return dict(zip(('bytes','sha256','git_blob'),t))

def dump(value):
 return json.dumps(value,ensure_ascii=False,indent=2)+'\n'

def public_parts(source):
 matches=list(re.finditer(r'(?m)^theorem ([A-Za-z_][A-Za-z_0-9]*)\n',source))
 if len(matches)!=1: raise ValueError('Expected one public theorem')
 m=matches[0];start=m.end();stop=source.index(' := by\n',start)
 header=source[start:stop];depth=0;split=None
 for i,ch in enumerate(header):
  depth+=(ch=='(')-(ch==')')
  if ch==':' and depth==0: split=i;break
 if split is None or header[split:split+2]!=':\n': raise ValueError('Missing type separator')
 ps=stop+len(' := by\n');pe=source.index('\n#print axioms ',ps)
 return dict(name=m.group(1),arguments=header[:split].rstrip(),goal=header[split+2:],proof=source[ps:pe],header=header)

def audit_parts(audit):
 start=audit.index('example\n')+len('example\n');stop=audit.index(' := by\n',start)
 header=audit[start:stop];depth=0;split=None
 for i,ch in enumerate(header):
  depth+=(ch=='(')-(ch==')')
  if ch==':' and depth==0: split=i;break
 if split is None or header[split:split+2]!=':\n':raise ValueError('Missing audit type separator')
 return dict(arguments=header[:split].rstrip(),goal=header[split+2:],header=audit[:start-len('example\n')])

def wrapped_conjunction(goal):
 s=goal.strip();depth=0;end=None
 if not s.startswith('('):raise ValueError('Expected wrapped conjunction')
 for i,ch in enumerate(s):
  depth+=(ch=='(')-(ch==')')
  if depth==0:end=i;break
 tail=s[end+1:].strip()
 if not tail.startswith('∧ (') or not tail.endswith(')'):raise ValueError('Expected two conjuncts')
 return s[1:end].strip(),tail[len('∧ ('):-1].strip()

def raw_declaration(source,name):
 matches=list(re.finditer(r'(?m)^(?:private\s+)?(?:def|theorem)\s+([A-Za-z_][A-Za-z_0-9]*)\b',source))
 m=next(m for m in matches if m.group(1)==name);idx=matches.index(m)
 end=matches[idx+1].start() if idx+1<len(matches) else len(source)
 out=source[m.start():end]
 endmarker=re.search(r'(?m)^#print axioms |^end ',out)
 return out[:endmarker.start()].rstrip() if endmarker else out.rstrip()

def render(label,c):
 if label=='BRIDGE':
  d=c['public'];source=c['header']+'\n\n'.join(x.rstrip() for x in c['copied'].values())+'\n\n'+c['private_upper']+'\ntheorem '+d['name']+'\n'+d['arguments']+' :\n'+d['goal']+' := by\n'+d['proof']+'\n#print axioms '+d['name']+'\n\nend '+c['module']+'\n';example=c['type_example']
 elif label=='GENERIC':
  source=c['header']+'\n\n'.join(x.rstrip() for x in c['definitions'].values())+'\n\n'+c['private_helpers']+'\ntheorem '+c['name']+'\n'+c['arguments']+' :\n'+c['goal']+' := by\n'+c['proof']+'\n#print axioms '+c['name']+'\n\nend '+c['module']+'\n';example=c['type_example']
 else:
  added=c['current_added_conclusion'].replace(c['previous_consequence'],'('+c['previous_consequence']+') ∧\n            ('+c['new_consequence']+')')
  expanded=c['current_expanded_added_conclusion'].replace(c['previous_expanded_consequence'],'('+c['previous_expanded_consequence']+') ∧\n            ('+c['expanded_new_consequence']+')')
  goal='    (\n'+c['retained_parent_goal']+'\n    ) ∧ (\n'+added+'\n    )'
  expandedgoal='    (\n'+c['retained_expanded_parent_goal']+'\n    ) ∧ (\n'+expanded+'\n    )'
  example='example\n'+c['original_public_arguments']+' :\n'+expandedgoal+' := by\n  exact '+c['endpoint']+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
  source=c['header']+'theorem '+c['theorem']+'\n'+c['original_public_arguments']+' :\n'+goal+' := by\n'+c['proof']+'\n#print axioms '+c['theorem']+'\n\nend '+c['module']+'\n'
 return dict(source=source,audit=c['audit_header']+example+'\n#print axioms '+c['endpoint']+'\n',example=example)

class Review:
 def __init__(self,label):self.label=label;self.results=[];self.findings=[]
 def check(self,name,condition,details=None):
  item={'name':name,'passed':bool(condition)}
  if details is not None:item['details']=details
  self.results.append(item)
  if not condition:raise AssertionError(dump({'scope':self.label,**item}))
 def finding(self,title,evidence):self.findings.append({'title':title,'evidence':evidence})

def definition_map(g,*sources):
 out={}
 for source in sources:
  ns=re.search(r'(?m)^namespace (\S+)',source)
  for n,d in g.declarations(source).items():
   if d['kind']!='def':continue
   args,_=g.split_header(d['header']);value=([x for x,_ in args],g.parse_expr(d['body']));out[n]=value
   if ns:
    out[ns.group(1)+'.'+n]=value
    out[ns.group(1).split('.')[-1]+'.'+n]=value
 return out

def normal(g,text,defs=None):return g.alpha(g.normalize(g.parse_expr(text),defs or {}))

def split_op(expr,op):
 return [expr[1]]+split_op(expr[2],op) if expr[0]==op else [expr]

def common(r,label,raw,authorities,g):
 p=json.loads(raw);files={n:d['content']for n,d in p['files'].items()};source=files[MODS[label].split('.')[-1]+'.lean.txt'];audit=files['ImportedAudit.lean.txt']
 for k,v in descriptor(PINS[label+'_PACKET.json']).items():r.check('frozen packet '+k,pin(raw)[k]==v)
 r.check('current module identity',p['module']==MODS[label])
 r.check('source-only status',p['status']=='SOURCE_ONLY_UNCOMPILED')
 r.check('one complete endpoint and exact explicit-argument count',p['full_endpoints']==1 and p['arguments']==COUNTS[label])
 r.check('bounded complete file inventory',len(files)=={'BRIDGE':17,'GENERIC':19,'ACTUAL':20}[label])
 r.check('safe unique relative text paths',all(not n.startswith('/')and'..'not in pathlib.PurePosixPath(n).parts for n in files))
 for n,d in p['files'].items():
  for k,v in pin(d['content']).items():r.check('file '+k+': '+n,d[k]==v)
 r.check('independently pinned source',pin(source)==descriptor(SOURCE_PINS[label]))
 r.check('independently pinned complete audit',pin(audit)==descriptor(AUDIT_PINS[label]))
 c,m,prov=[json.loads(files[n])for n in ['CONSTRUCTION.json','ENDPOINTS.json','PROVENANCE.json']]
 built=render(label,c)
 r.check('complete source independently rendered',built['source']==source)
 r.check('complete audit independently rendered',built['audit']==audit)
 for meta,tag in [(c,'construction'),(m,'endpoints')]:
  r.check(tag+' source pin',meta['source']==pin(source));r.check(tag+' audit pin',meta['audit']==pin(audit))
 r.check('exact qualified public endpoint',c['endpoint']==MODS[label]+'.'+NAMES[label] and m['endpoints']==[c['endpoint']])
 r.check('metadata complete one-endpoint scope',m['full_endpoints']==1 and m['argument_counts']==[COUNTS[label]] and m['audit_layout']=='batched')
 imports=re.findall(r'(?m)^import (\S+)$',source)
 r.check('literal source imports equal metadata',imports==m['imports'])
 r.check('exact full example metadata',m['type_examples']==[built['example']])
 r.check('exact audit environment metadata',m['audit_header']==c['audit_header'])
 r.check('original native full-audit renderer',m['audit_header']+'\n'.join(m['type_examples'])+'\n'+'\n'.join('#print axioms '+n for n in m['endpoints'])+'\n'==audit)
 r.check('trimmed full-audit renderer',m['audit_header']+'\n\n'.join(x.rstrip()for x in m['type_examples'])+'\n\n'+'\n'.join('#print axioms '+n for n in m['endpoints'])+'\n'==audit)
 current=public_parts(source);ap=audit_parts(audit);decs=g.declarations(source)
 r.check('single public theorem exact name',current['name']==NAMES[label]and[n for n,d in decs.items()if d['kind']=='theorem'and not d['private']]==[NAMES[label]])
 r.check('explicit binders count from actual source',len(g.split_header(current['header'])[0])==COUNTS[label])
 for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:
  r.check('unchanged source and audit option '+option,source.count(option)==1 and audit.count(option)==1)
 clean=g.without_comments(source)
 for token in [r'\bsorry\b',r'\badmit\b',r'(?m)^axiom\b',r'\bunsafe\b',r'\bimplemented_by\b',r'#eval',r'#reduce',r'\bby_contra\b']:
  r.check('no unsupported proof escape '+token,re.search(token,clean)is None)
 r.check('one local axiom request in source',re.findall(r'(?m)^#print axioms (\S+)$',source)==[NAMES[label]])
 r.check('one full qualified axiom request in audit',re.findall(r'(?m)^#print axioms (\S+)$',audit)==[c['endpoint']])
 r.check('audit has exactly one full example',len(re.findall(r'(?m)^example$',audit))==1)
 r.check('no authored native/ref actions',prov['execution']==dict(native=0,provider_original=0,ref=0,main=0))
 author=json.loads(files['AUTHOR_CHECKS.json'])
 r.check('author static report remains distinct and internally consistent',author['native_executions']==0 and author['checks']==p['author_static_checks']==len(author['results']) and all(x['pass']is True for x in author['results']))
 r.check('author source/audit identifiers exact',author['source']==pin(source)and author['audit']==pin(audit))
 r.finding('Scope and execution','One complete endpoint is reviewed as source/API text only. No Lean elaboration, compiler, replay, native audit, provider original, ref or main action is performed.')
 r.finding('Exact packet and API','Every frozen text member, the complete source, the complete audit, metadata and both full-audit rendering conventions are bound to exact byte/SHA/Git identities.')
 r.finding('Proof and runtime qualifications','No sorry, added axiom, unsafe replacement or unsupported by_contra is present. Existing source-local autoImplicit/async/heartbeat/depth options are preserved; no new native outcome is claimed.')
 return dict(packet=p,files=files,source=source,audit=audit,c=c,m=m,prov=prov,built=built,public=current,auditparts=ap,decs=decs)

def bridge_review(r,b,authorities,g):
 f,s,c,m,p=b['files'],b['source'],b['c'],b['m'],b['prov'];accepted=authorities['ACCEPTED_E17_SOURCE.lean.txt'].decode();approval=json.loads(authorities['ACCEPTED_E17_APPROVAL.json']);foundation=authorities['Foundation.lean.txt'].decode()
 r.check('accepted E17 source actual immutable read',f['context/AcceptedE17R3.lean.txt']==accepted)
 r.check('accepted E17 approval actual immutable read',f['context/AcceptedE17R3.ROOT_ACCEPTANCE.json'].encode()==authorities['ACCEPTED_E17_APPROVAL.json'])
 r.check('accepted source matches original approval',approval['source']==pin(accepted))
 r.check('accepted full audit matches original approval',approval['audit']==pin(f['context/AcceptedE17R3.ImportedAudit.lean.txt']))
 r.check('genuine accepted E17 module and source status',approval['module']==ROOT_NS+'ElevenFiveFourMirroredSeventeenNineIncoming'and approval['status']=='PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AXIOMS'and approval['all_checks_pass']is True)
 r.check('accepted original run identity',approval['run']==51951524217 and approval['job']==160624276555 and approval['attempt']==1)
 r.check('accepted provenance owner exact',p['accepted_owner']['blob']==pin(accepted)['git_blob']and p['accepted_owner']['acceptance_blob']==pin(authorities['ACCEPTED_E17_APPROVAL.json'])['git_blob'])
 r.check('sole import is accepted E17 module',m['imports']==[approval['module']])
 copied=['back_equation','mirrored_upper_sixteen_values','scalar_mirrored_seven_rows','actual_mirrored_bounded']
 r.check('exact four copied private declarations',list(c['copied'])==copied and list(p['exact_private_copies'])==copied)
 for n in copied:
  body=f['copied/'+n+'.lean.txt']
  r.check('literal accepted helper '+n,raw_declaration(accepted,n)==body.rstrip())
  r.check('literal current helper '+n,raw_declaration(s,n)==body.rstrip())
  r.check('construction copy exact '+n,c['copied'][n]==body)
  r.check('helper pin exact '+n,pin(body)==p['exact_private_copies'][n])
  r.check('copied helper remains private '+n,b['decs'][n]['private'])
 pred=f['context/AcceptedMirroredSeventeenRows.lean.txt']
 r.check('accepted public row predicate exact',raw_declaration(accepted,'MirroredSeventeenRows')==pred.rstrip())
 expected_decls=copied+['column_upper_fourteen','actual_mirrored_input_upper',NAMES['BRIDGE']]
 r.check('only two new private helpers and one new public theorem',list(b['decs'])==expected_decls)
 args,goal=g.split_header(b['decs'][NAMES['BRIDGE']]['header'])
 types={
  'u':'Nat → Nat','L':'Nat','k':'Nat','hu':'Admissible L u','hk':'k<L','hU0':'carry u L=0',
  'hT0':'carry (nextColumns u L) L=0','hR0':'carry (nextColumns (nextColumns u L) L) L=0',
  'hUL':'carry u k=0','hUB':'carry u (L-k)=1','hTL':'carry (nextColumns u L) k=1','hTB':'carry (nextColumns u L) (L-k)=0',
  'hRL':'carry (nextColumns (nextColumns u L) L) k=0','hRB':'carry (nextColumns (nextColumns u L) L) (L-k)=1',
 }
 r.check('exact14 argument order',list(types)==[n for n,_ in args])
 for n,ty in args:r.check('exact actual-carry premise '+n,normal(g,ty)==normal(g,types[n]))
 r.check('source/audit binders byte-identical',b['public']['arguments']==b['auditparts']['arguments']==c['public']['arguments'])
 defs=definition_map(g,accepted)
 r.check('full literal audit equals definition-expanded public goal',normal(g,goal,defs)==normal(g,b['auditparts']['goal']))
 expected='''let T := nextColumns u L
let R := nextColumns T L
let Q := nextColumns R L
u k≤14 ∧ (u k=9 ∨ u k=12 ∨ u k=13 ∨ u k=14) ∧
((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →
MirroredSeventeenRows (u k) (T k) (R k) (Q k)
(carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))
(carry u (k+1)) (carry T (k+1)) (carry R (k+1)))'''
 r.check('exact intended conditional full-seven-row result',normal(g,goal,defs)==normal(g,expected,defs))
 r.check('full audit removes named row shorthand','MirroredSeventeenRows'not in b['auditparts']['goal'])
 upper=b['decs']['column_upper_fourteen'];a,ug=g.split_header(upper['header'])
 r.check('small scalar upper lemma has only numeric premises',[n for n,_ in a]=='x y next inner hy hNext hColumn'.split()and normal(g,ug)==normal(g,'x≤14'))
 r.check('numeric upper identity exact',normal(g,dict(a)['hColumn'])==normal(g,'y+10*(next+1)=2*x+inner'))
 r.check('numeric upper limits and proof exact',normal(g,dict(a)['hy'])==normal(g,'y≤9')and normal(g,dict(a)['hNext'])==normal(g,'next≤1')and upper['body']=='by\n  omega')
 r.check('linear upper certificate excludes x15 without scalar census',2*15>9+10*(1+1)and (9+10*(1+1))//2==14)
 actual=b['decs']['actual_mirrored_input_upper']['body']
 snippets={
 'same T width from actual U nongrowth':'simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu',
 'actual T backward quotient':'back_equation T L k hTAdm hk',
 'T-back zero substitution':'rw [hTBack] at hBack',
 'T upper derived from actual quotient':'have hTUpper : T k≤9 := by omega',
 'next carry bound uses actual k+1≤L':'carry_bounded u L hu.2.2.1 (k+1) (Nat.succ_le_of_lt hk)',
 'actual symmetric nongrowth column':'next_column_no_overflow u L k hk hu.2.2.2.1 hU0',
 'same inner index normalized':'have hIndex : L-1-k=L-(k+1) := by omega',
 'actual low and back substituted':'rw [hUL,hUB,Nat.add_zero] at hColumn',
 'upper uses actual inner carry':'exact column_upper_fourteen (u k) (T k) (carry u (k+1))\n    (carry u (L-(k+1))) hTUpper hNextBound hColumn',
 }
 for title,snippet in snippets.items():r.check(title,snippet in actual)
 r.check('exact actual column equation retained','change T k+10*(carry u (k+1)+carry u (L-k))=\n    2*u k+carry u k+carry u (L-(k+1)) at hColumn'in actual)
 foundation_snippets={
  'carry bound supplier':'theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1',
  'nongrowth column supplier':'nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)',
  'actual admissibility symmetry':'(∀ i, i < L → q i = q (L - 1 - i))',
  'admissibility next supplier':'theorem admissible_next (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :\n    Admissible (nextWidth q L) (nextColumns q L)',
 }
 for title,snippet in foundation_snippets.items():r.check(title,snippet in foundation)
 proof=b['public']['proof']
 r.check('actual upper invokes only current actual premises','actual_mirrored_input_upper u L k hu hk hU0 hUL hUB hTB'in proof)
 r.check('derived upper weakened only to accepted private upper16','Nat.le_trans hUpper (by decide : (14 : Nat)≤16)'in proof)
 r.check('accepted private application exact15 arguments','actual_mirrored_bounded u L k hu hk\n    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpperSixteen'in proof)
 r.check('entire accepted conditional result retained','exact ⟨hUpper,hExisting⟩'in proof)
 r.check('no new scalar census or free public bits',p['new_scalar_enumeration']is False and p['public_free_bit_inputs']is False and p['new_E17_A9_premises']is False and not set(types)&{'eta','theta','phi','hUpper','hE','hA'})
 r.finding('Accepted authority','The exact accepted E17 R3 source and Root original approval were independently read as immutable Git objects. Its source/audit/run identities match the embedded provenance; no original provider evidence was reacquired.')
 r.finding('Literal accepted helpers','All four private declarations, headers and proof bodies are literal accepted copies. Only declaration-separator trailing line feeds are normalized; no accepted scalar argument is rederived or changed.')
 r.finding('Actual T upper','The actual T backward carry is zero, so the exact backward quotient equation gives T(k)+innerT<10 and therefore T(k)≤9. T admissibility at width L follows from actual U nongrowth.')
 r.finding('Actual U upper','The nongrowth column identity becomes T(k)+10*(U-next+1)=2*U(k)+U-inner. The actual next carry is ≤1, so 2*U(k)≤29 and U(k)≤14. No bound on an invented free bit is assumed.')
 r.finding('Interior indices','The public hk:k<L supplies k+1≤L for the actual carry bound. Both L-1-k and L-(k+1) refer to the same inner carry. No positive-k or additional center-room premise is introduced.')
 r.finding('Width preservation','All U/T/R rows and all six public low/back cuts remain at the same width L. The existing three nongrowth hypotheses are retained.')
 r.finding('Public premise scope','The public endpoint has exactly14 arguments. It assumes actual rows and carries, not E17/A9 producer history, an initial U9, an explicit U upper bound, or freely selected carry bits.')
 r.finding('Conditional table scope','The result retains the four possible U values and the complete seven-row table under the unchanged Q∈{9,10,11,14} condition. The table is not asserted without that condition.')
 r.finding('Whole accepted result retained','The derived bound discharges only the accepted private ≤16 premise. The entire prior conditional result is returned as hExisting without altering its six actual carry outputs.')
 r.finding('Full audit equivalence','The complete literal audit and public goal normalize to the same expression after independently expanding the exact accepted row predicate, including all seven rows and all ten tuple fields.')
 r.finding('No native inference','This new14-argument endpoint remains uncompiled. Accepted E17 provenance does not constitute native acceptance of this bridge.')
 return defs

def generic_review(r,b,bridge,authorities,g):
 f,s,c,p=b['files'],b['source'],b['c'],b['prov'];accepted=authorities['ACCEPTED_E17_SOURCE.lean.txt'].decode();prior=json.loads(authorities['PRIOR_GENERIC_REVIEW.json'])
 prior_source=f['context/PairedFirstExit.lean.txt'];prior_defs=json.loads(f['context/PairedFirstExit.definitions.json'])
 r.check('exact prior225 source authority',pin(prior_source)==prior['source']and prior['packet']['git_blob']=='eca72f176ffb3403ccc0304a75ca315cc77fd342')
 r.check('prior225+22 completed source-only review',prior['checks']==225 and prior['findings_count']==22 and all(x['passed']for x in prior['results']))
 r.check('recorded paired review locator exact',json.loads(f['context/PairedFirstExit.REVIEW_LOCATOR.json'])==p['paired_parent']['independent_review']and p['paired_parent']['independent_review']['report']==pin(authorities['PRIOR_GENERIC_REVIEW.json'])['git_blob'])
 r.check('paired prior remains source-reviewed uncompiled',p['paired_parent']['status']=='SOURCE_REVIEWED_UNCOMPILED')
 for name,text in prior_defs.items():r.check('entire prior definition exact '+name,raw_declaration(prior_source,name)==text.rstrip())
 r.check('complete seven prior predicates retained',list(prior_defs)==['MirroredThirdRow','MirroredNinePoint','MirroredPairFrame','MirroredPairProfile','MirroredSelectedExit','MirroredPairRecord','MirroredPairedStop'])
 r.check('current bridge source exact',f['context/TerminalRows.lean.txt']==bridge['source'])
 r.check('current bridge full endpoint metadata exact',f['context/TerminalRows.ENDPOINTS.json']==bridge['files']['ENDPOINTS.json'])
 r.check('accepted seven-row source exact',f['context/AcceptedE17R3.lean.txt']==accepted)
 r.check('accepted original approval exact',f['context/AcceptedE17R3.ROOT_ACCEPTANCE.json'].encode()==authorities['ACCEPTED_E17_APPROVAL.json'])
 r.check('exact two source imports',b['m']['imports']==[ROOT_NS+'ElevenFiveFourMirroredPairedFirstExit',MODS['BRIDGE']])
 definitions=definition_map(g,accepted,prior_source,s)
 accepted_pred=g.declarations(accepted)['MirroredSeventeenRows']
 seven=split_op(g.parse_expr(accepted_pred['body']),'∨')
 r.check('accepted predicate contains exactly seven literal rows',len(seven)==7)
 for i,(row,values)in enumerate(zip(seven,ROWS)):
  atoms=g.conjunctions(row)
  r.check('accepted row '+str(i)+' ten fields',len(atoms)==10)
  r.check('accepted row '+str(i)+' all exact numeric fields',atoms==[('=',('id',name),('id',str(value)))for name,value in zip(VARS,values)])
 recorded=json.loads(f['TERMINAL_ROWS.json'])
 r.check('recorded all7 equals actual accepted predicate',[g.parse_expr(x)for x in recorded['all']]==seven)
 strictidx=[1,2,6];equalidx=[3,4,5]
 for key,indices,defname in [('strict',strictidx,'MirroredStrictTerminalRows'),('selected',equalidx,'MirroredSelectedTerminalRows')]:
  rows=split_op(g.parse_expr(b['decs'][defname]['body']),'∨')
  r.check(key+' exactly three complete accepted rows',rows==[seven[i]for i in indices])
  r.check(key+' row metadata exactly same',rows==[g.parse_expr(x)for x in recorded[key]])
  args,ty=g.split_header(b['decs'][defname]['header'])
  r.check(key+' exact ten-field order',[n for n,_ in args]==VARS and all(t=='Nat'for _,t in args)and ty=='Prop')
 r.check('strict rows are exact non9/Q9 subset',[i for i,v in enumerate(ROWS)if v[0]!=9 and v[3]==9]==strictidx)
 r.check('selected rows are exact Q10/11/14 subset',[i for i,v in enumerate(ROWS)if v[3]in(10,11,14)]==equalidx)
 r.check('only excluded row is initial U9 row',set(range(7))-set(strictidx)-set(equalidx)=={0})
 for key,indices in [('strict_indices_zero_based',strictidx),('equality_indices_zero_based',equalidx)]:r.check('provenance '+key,p[key]==indices)
 r.check('provenance only initial9 excluded',p['excluded_index_zero_based']==0)
 args,goal=g.split_header(b['decs'][NAMES['GENERIC']]['header'])
 expected_names='e u E L start k selected hu hU0 hT0 hR0 hOriginal'.split()
 r.check('exact12 argument names/order',[n for n,_ in args]==expected_names)
 expected_types={n:'Nat'for n in ['E','L','start','k','selected']}
 expected_types.update(e='Nat → Nat',u='Nat → Nat',hu='Admissible L u',hU0='carry u L=0',hT0='carry (nextColumns u L) L=0',hR0='carry (nextColumns (nextColumns u L) L) L=0',hOriginal='MirroredSelectedExit u L start selected ∧ ∃ n, MirroredPairedStop e u E L k selected n')
 audit_args,_=g.split_header(b['auditparts']['arguments']+' :\n'+b['auditparts']['goal'])
 r.check('expanded audit has same12 argument names/order',[n for n,_ in audit_args]==expected_names)
 for n,ty in args:
  r.check('exact generic premise '+n,normal(g,ty,definitions)==normal(g,expected_types[n],definitions))
  r.check('expanded audit premise '+n,normal(g,ty,definitions)==normal(g,dict(audit_args)[n]))
 r.check('full audit result definition-equivalent',normal(g,goal,definitions)==normal(g,b['auditparts']['goal']))
 expectedgoal='''(MirroredSelectedExit u L start selected ∧ ∃ n, MirroredPairedStop e u E L k selected n) ∧
∀ n, MirroredPairedStop e u E L k selected n → PairedTerminalProfile u L (k+2*n+1) selected'''
 r.check('complete parent and universal SAME-n strengthening',normal(g,goal,definitions)==normal(g,expectedgoal,definitions))
 r.check('parent premise returned byte-identical as first result',g.parse_expr(goal)[1]==g.parse_expr(dict(args)['hOriginal']))
 selected=g.conjunctions(g.normalize(g.parse_expr('MirroredSelectedExit u L start selected'),definitions))
 r.check('selected-inside projection exact',selected[1]==g.parse_expr('selected<L'))
 stop=g.conjunctions(g.normalize(g.parse_expr('MirroredPairedStop e u E L k selected n'),definitions))
 r.check('original stop has exactly seven outer fields',len(stop)==7)
 r.check('original stop SAME-p before selected',stop[1]==g.parse_expr('k+2*n+1≤selected'))
 r.check('original stop SAME-p non9',stop[3]==g.parse_expr('u (k+2*n+1)≠9'))
 frame=g.conjunctions(stop[0]);r.check('complete stop frame has eight fields',len(frame)==8)
 expected_cuts=['carry u (k+2*n+1)=0','carry u (L-(k+2*n+1))=1','carry (nextColumns u L) (k+2*n+1)=1','carry (nextColumns u L) (L-(k+2*n+1))=0','carry (nextColumns (nextColumns u L) L) (k+2*n+1)=0','carry (nextColumns (nextColumns u L) L) (L-(k+2*n+1))=1']
 for i,text in enumerate(expected_cuts):r.check('SAME-p actual frame cut '+str(i),frame[i+2]==g.parse_expr(text))
 proof=b['public']['proof']
 required={
  'whole original retained':'refine ⟨hOriginal,?_⟩',
  'universal witness supplied by caller':'intro n hStop',
  'SAME stop definition':'let p := k+2*n+1',
  'selected inside original certificate':'have hInside : selected<L := hOriginal.1.2.1',
  'entire stop destructured once':'obtain ⟨hFrame,hBefore,_hRoom,hNotNine,_hPairs,_hEarlier,hPosition⟩ := hStop',
  'room derived only from original selected':'have hp : p<L := Nat.lt_of_le_of_lt hBeforeAt hInside',
  'all6 frame cuts used':'obtain ⟨_hEValue,_hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hFrame',
  'exact14 bridge call':'u L p hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB',
  'non9 lower derived':'terminal_values_lower (u p) hPhysical.2.1 hNotNineAt',
  'whole accepted table retained':'have hAll := hPhysical.2.2 hCover',
  'same profile requested':'change PairedTerminalProfile u L p selected',
  'actual lower upper and table returned':'refine ⟨hLower,hPhysical.1,hAll,?_⟩',
  'strict inequality retained':'refine Or.inl ⟨hStrict.1,?_⟩',
  'equality index retained':'refine Or.inr ⟨hEqual.1,?_⟩',
 }
 for title,snippet in required.items():r.check(title,snippet in proof)
 r.check('no replacement witness or scalar search',all(x not in proof for x in ['Classical.choose','Nat.find',' by_cases ','interval_cases','fin_cases','omega','decide']))
 r.check('strict cover preserves Q9 and equality cover preserves10/11/14','· exact Or.inl hStrict.2'in proof and'· exact Or.inr hEqual.2'in proof)
 r.check('both classifiers use every actual inner/next carry',proof.count('(carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))')==2 and proof.count('(carry u (p+1)) (carry T (p+1)) (carry R (p+1))')==2)
 strict=b['decs']['strict_terminal_rows']['body'];eq=b['decs']['selected_terminal_rows']['body']
 for i in range(7):
  if i==0:snippet='exact False.elim (hNotNine h0.1)'
  elif i in strictidx:snippet={1:'exact Or.inl h1',2:'exact Or.inr (Or.inl h2)',6:'exact Or.inr (Or.inr h6)'}[i]
  else:snippet='have hBad : q='+str(ROWS[i][3])+' := h'+str(i)+'.2.2.2.1'
  r.check('strict branch '+str(i)+' exact projection/constructor',snippet in strict)
  if i in equalidx:snippet={3:'exact Or.inl h3',4:'exact Or.inr (Or.inl h4)',5:'exact Or.inr (Or.inr h5)'}[i]
  else:snippet='exact False.elim (hQNotNine h'+str(i)+'.2.2.2.1)'
  r.check('selected branch '+str(i)+' exact projection/constructor',snippet in eq)
 for value in [10,11,14]:r.check('strict numerical impossibility '+str(value),'((by decide : (9 : Nat)≠'+str(value)+') (hQ.symm.trans hBad))'in strict and 9!=value)
 r.check('Q projection is fourth conjunct in every exact accepted row',all(g.conjunctions(row)[3][1]==('id','q')for row in seven))
 r.check('actual terminal lower from exact four values','(hValues : x=9 ∨ x=12 ∨ x=13 ∨ x=14) (hNotNine : x≠9)'in b['decs']['terminal_values_lower']['header']and b['decs']['terminal_values_lower']['body']=='by\n  omega')
 r.check('selected Q not9 from exact exit cover','(h : q=10 ∨ q=11 ∨ q=14) : q≠9'in b['decs']['selected_exit_not_nine']['header']and b['decs']['selected_exit_not_nine']['body']=='by\n  omega')
 for name in ['MirroredSeventeenRows','MirroredStrictTerminalRows','MirroredSelectedTerminalRows','PairedTerminalProfile','MirroredPairedStop','MirroredPairFrame','MirroredPairRecord','MirroredPairProfile','MirroredSelectedExit','MirroredThirdRow','MirroredNinePoint']:
  r.check('full audit expands '+name,re.search(r'\b'+name+r'\b',b['auditparts']['arguments']+'\n'+b['auditparts']['goal'])is None)
 r.finding('Prior reviewed parent reused','The exact prior225+22 source and all seven paired definitions are reused. Their existing proof and selected-certificate derivation are not claimed as a fresh review or native acceptance.')
 r.finding('Complete parent returned','The original selected-exit certificate and original existence of a paired stop are returned verbatim as hOriginal, including all prior pair profiles, earlier nine points, room and exit fields.')
 r.finding('Universal SAME witness','The new result quantifies over every supplied n satisfying the original stop. It does not choose a different n, replace selected, or alter the stop k+2*n+1.')
 r.finding('Actual room derived','p≤selected and selected<L are projected from the unchanged stop and selected certificate. These give p<L internally; no additional room or center assumption is imposed.')
 r.finding('Actual six cuts','All six low/back U/T/R cuts at the same p are projected from its original frame and passed in order to the14-argument bridge. No carry bit is independently chosen.')
 r.finding('Full ten-field rows','Every row retains U,T,R,Q, three actual reflected inner carries and three actual next low carries. The width remains L throughout.')
 r.finding('Strict cases complete','The strict branch keeps exactly accepted rows1,2,6: U/T/R/Q=(12,4,9,9),(13,6,14,9),(14,9,9,9), with all six row-specific carries.')
 r.finding('Equality cases complete','The selected-equality branch keeps exactly rows3,4,5: (13,7,15,10),(13,7,15,11),(14,8,17,14), with all six row-specific carries.')
 r.finding('Excluded initial row','The only initial U9 row is removed using the original first-U-non9 witness. No stronger initial or later non9 assumption is added.')
 r.finding('Projection and constructors','Each of the seven branches in both small classifiers was checked against the actual conjunction order. Q is the fourth field; accepted rows are returned by the corresponding Or constructors.')
 r.finding('Lower and upper bounds','The original U≠9 and accepted four-value cover derive U≥12; the bridge derives U≤14. These bounds are results, not added inputs.')
 r.finding('No producer-history premise','The12-argument API needs the original paired certificate, admissible U and three nongrowth clocks. It introduces no extra E-growth, A-base, first-U9 or free-bit premise.')
 r.finding('Full premise audit','Every public binder, including the entire original selected/paired premise, has an independent definition-expanded match to the literal audit.')
 r.finding('Full result audit','The full generic conclusion, all prior pair witnesses and the seven-row/three-row profiles independently normalize to the complete15372-byte audit. No new named profile shorthand remains.')
 r.finding('Source-only dependency status','The bridge and prior paired theorem remain separate uncompiled sources. Reusing accepted E17 helpers does not promote this consumer or its supplier chain to native acceptance.')
 return definitions

def actual_review(r,b,generic,authorities,g,definitions):
 f,c,p,s=b['files'],b['c'],b['prov'],b['source'];prior=json.loads(authorities['PRIOR_ACTUAL_REVIEW.json']);parent=f['context/CurrentActualParent.lean.txt'];parentaudit=f['context/CurrentActualParent.ImportedAudit.lean.txt']
 r.check('exact reviewed current160817 source',pin(parent)==prior['source']and p['parent']['source']==prior['source'])
 r.check('exact corrected full parent audit',pin(parentaudit)==prior['audit']and p['parent']['audit']==prior['audit'])
 r.check('prior367+22 completed authority',prior['checks']==367 and prior['findings_count']==22 and all(x['passed']for x in prior['results']))
 r.check('current parent packet and report exact',prior['packet']==p['parent']['pin']and prior['packet']['git_blob']==p['parent']['packet']and p['parent']['review']['report']==pin(authorities['PRIOR_ACTUAL_REVIEW.json'])['git_blob'])
 r.check('recorded parent review locator exact',json.loads(f['context/CurrentActualParent.REVIEW_LOCATOR.json'])==p['parent']['review'])
 for name,current in [('context/PairedTerminal.lean.txt',generic['source']),('context/PairedTerminal.ImportedAudit.lean.txt',generic['audit']),('context/PairedTerminal.ENDPOINTS.json',generic['files']['ENDPOINTS.json']),('context/PairedFirstExit.definitions.json',generic['files']['context/PairedFirstExit.definitions.json']),('TERMINAL_ROWS.json',generic['files']['TERMINAL_ROWS.json']),('expand_paired.mjs',generic['files']['expand_paired.mjs']),('expand_terminal.mjs',generic['files']['expand_terminal.mjs'])]:r.check('current generic context exact '+name,f[name]==current)
 pp=public_parts(parent);pa=audit_parts(parentaudit);pub=b['public'];ap=b['auditparts']
 r.check('original13 arguments exact entire source bytes',pub['arguments']==pp['arguments']==c['original_public_arguments'])
 r.check('original13 arguments exact entire audit bytes',ap['arguments']==pa['arguments']==pub['arguments'])
 r.check('public argument context is exact modulo outer LF',f['context/CurrentActualParent.PUBLIC_ARGUMENTS.txt'].strip()==pub['arguments'].strip())
 args,_=g.split_header(pub['header']);parentargs,_=g.split_header(pp['header'])
 r.check('same actual13 parameter names/order',[n for n,_ in args]=='t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal'.split())
 for (n,ty),(pn,pt)in zip(args,parentargs):r.check('unchanged actual parameter '+n,n==pn and ty==pt)
 whole,added=wrapped_conjunction(pub['goal']);wholeaudit,addedaudit=wrapped_conjunction(ap['goal'])
 r.check('whole compact parent literal first conjunct',whole==pp['goal'].strip())
 r.check('whole expanded parent literal first audit conjunct',wholeaudit==pa['goal'].strip())
 r.check('recorded whole source parent exact',c['retained_parent_goal']==pp['goal'])
 r.check('recorded whole expanded audit parent exact',c['retained_expanded_parent_goal']==pa['goal'])
 r.check('current source addition equals original parent second conjunct',c['current_added_conclusion'].strip()==wrapped_conjunction(pp['goal'])[1])
 r.check('current audit addition equals original parent second conjunct',c['current_expanded_added_conclusion'].strip()==wrapped_conjunction(pa['goal'])[1])
 for tag,old,new,base,actual in [
  ('source',c['previous_consequence'],c['new_consequence'],c['current_added_conclusion'],added),
  ('audit',c['previous_expanded_consequence'],c['expanded_new_consequence'],c['current_expanded_added_conclusion'],addedaudit)]:
  replacement='('+old+') ∧\n            ('+new+')'
  r.check(tag+' prior consequent occurs exactly once',base.count(old)==1)
  r.check(tag+' exactly one retained-old/new conjunction insertion',base.replace(old,replacement).strip()==actual)
  r.check(tag+' exact inverse recovers complete parent addition',actual.replace(replacement,old)==base.strip())
  r.check(tag+' newly added consequence occurs exactly once',actual.count(new)==1)
 r.check('old source consequence exact full expansion',normal(g,c['previous_consequence'],definitions)==normal(g,c['previous_expanded_consequence']))
 r.check('new source consequence exact full expansion',normal(g,c['new_consequence'],definitions)==normal(g,c['expanded_new_consequence']))
 oldexpr=g.parse_expr(c['previous_consequence']);newexpr=g.parse_expr(c['new_consequence'])
 r.check('same original U5 guard',oldexpr[0]==newexpr[0]=='→'and oldexpr[1]==newexpr[1])
 old_prefix=c['previous_consequence'].split('              ElevenFiveFourMirroredPairedFirstExit.MirroredSelectedExit')[0]
 new_prefix=c['new_consequence'].split('              ∀ pairs,')[0]
 r.check('entire selected precondition and local index definitions retained',old_prefix==new_prefix)
 tail='''∀ pairs, ElevenFiveFourMirroredPairedFirstExit.MirroredPairedStop
  (columnSum e E) u E L k selected pairs →
  ElevenFiveFourMirroredPairedTerminal.PairedTerminalProfile u L (k+2*pairs+1) selected'''
 r.check('actual universal strengthening exact SAME pairs/rows',g.parse_expr(c['new_consequence'][c['new_consequence'].index('∀ pairs,'):].rstrip()[:-2])==g.parse_expr(tail))
 r.check('exact original actual and generic source imports',b['m']['imports']==[prior['module'],MODS['GENERIC']])
 expectedopens=re.findall(r'(?m)^open (.+)$',parentaudit)
 r.check('all inherited audit open scopes retained in order',re.findall(r'(?m)^open (.+)$',b['audit'])==expectedopens)
 r.check('all inherited source open scopes retained in order',re.findall(r'(?m)^open (.+)$',s)==re.findall(r'(?m)^open (.+)$',parent))
 r.check('UniformNineRun inherited audit scope explicitly retained','open '+ROOT_NS+'ElevenSixFourteenUniformNineRun\n'in b['audit'])
 r.check('no new private helper or public predicate authoring',list(b['decs'])==[NAMES['ACTUAL']])
 proof=pub['proof'];canonical=authorities['Foundation.lean.txt'].decode()
 r.check('actual canonical admissibility exact supplier','theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)'in canonical)
 required={
  'same original13 parent call':'t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal',
  'actual U fixed to original columns':'let u := columnSum d L',
  'canonical actual U admissibility':'NormalizationBridge.canonical_admissible (orbit 196 t) d L hd',
  'whole parent preserved as proof term':'refine ⟨hparent,?_⟩',
  'same original public condition application':'hparent.2 h16 hU10 hQ11 f a e F A E hf ha he',
  'same run conditions':'hRun hQNextNine hThirteen',
  'same selected original certificate':'have hOriginal := hPaired hFive hQFour hQNine selected hSelectedExit',
  'same row and witness generic12 call':'(columnSum e E) u E L k k selected huAdm hcU hcT hcR hOriginal).2',
  'same k index chain':'let i := ((x+2)+n)\n  let j := (i+1)+1\n  let m := j+1\n  let k := m+1',
  'same Q/S/Z width chain':'let S := nextColumns Q L\n  let Z := nextColumns S (L+1)',
 }
 for title,snippet in required.items():r.check(title,snippet in proof)
 for clock,row in [('hcU','u'),('hcT','T'),('hcR','R')]:r.check('definitional unchanged clock '+clock,'change carry '+row+' L=0 at '+clock in proof)
 outer='hL30 x r hxr hx13 hcenter hr hState hFour hBefore hProfiles hEA hLE hroomA hroomE hroomL hQPorts hQProfile hAfter hNo hNext hSecondGap hNoSecond hRun'.split()
 inner='hEightSeed hPhaseFour hFA hfg hag heg hfa hae heu hFrame n hn hFrameN hExit hEarlier hPoints hTerminal hFiveFollowing hReturned hReturnedWidth hFourFollowing hMirrored hInlet hPaired'.split()
 obtained=[re.split(r'\s*,\s*',x.strip())for x in re.findall(r'obtain ⟨([^⟩]+)⟩\s*:=',proof)]
 constructed=[re.split(r'\s*,\s*',x.strip())for x in re.findall(r'refine ⟨([^⟩]+)⟩',proof)]
 r.check('exact original outer witness destructuring',obtained[0]==outer)
 r.check('exact original inner witness destructuring',obtained[1]==inner)
 r.check('complete outer tuple retained SAME x/r',constructed[1]==outer[:-1]+['?_'])
 r.check('complete inner tuple retained SAME n/hInlet/hPaired',constructed[2]==inner+['?_'])
 r.check('only two existing tuples opened',len(obtained)==2)
 r.check('only parent and two identical witness tuples constructed',len(constructed)==3 and constructed[0]==['hparent','?_'])
 r.check('generic application occurs exactly once',proof.count('ElevenFiveFourMirroredPairedTerminal.paired_first_non_nine_terminal_profiles')==1)
 r.check('selected certificate introduced once without replacement','intro hQFour hQNine selected hSelectedExit'in proof and proof.count('intro hQFour hQNine selected hSelectedExit')==1)
 r.check('no new scalar proof/search/witness selection',all(re.search(r'\b'+x+r'\b',proof)is None for x in ['omega','decide','choose','rcases','by_cases','interval_cases','fin_cases','sorry','admit']))
 for predicate in ['MirroredSeventeenRows','MirroredStrictTerminalRows','MirroredSelectedTerminalRows','PairedTerminalProfile','MirroredPairedStop','MirroredPairFrame','MirroredPairRecord','MirroredPairProfile','MirroredSelectedExit','MirroredThirdRow','MirroredNinePoint']:
  r.check('full actual audit expands new predicate '+predicate,re.search(r'\b'+predicate+r'\b',ap['goal'])is None)
 r.check('literal example applies original13 args',b['built']['example'].endswith(' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'))
 r.check('source-only qualification preserved',p['parent']['status']=='SOURCE_REVIEWED_UNCOMPILED'and'No transitive import is promoted to accepted'in p['dependency_qualification'])
 r.finding('Prior367+22 authority reused','The exact corrected160817 source and314482-byte full audit are pinned to the completed independent367+22 review. The earlier audit-scope correction is retained; no old source is reviewed again as new work.')
 r.finding('Original13 actual arguments','Every original argument and type is byte-identical in the source and audit, including the actual196 orbit, initial six columns, all six clocks and palindrome premise.')
 r.finding('Whole actual parent retained','The complete current parent proposition is the first source conjunct; its complete expanded proposition is the first audit conjunct. Both match the prior source/audit literally.')
 r.finding('Narrow append-only strengthening','The second parent conclusion changes at one exact occurrence by adjoining a new consequence to the complete old one. Removing that one addition reproduces both the original compact and expanded conclusions.')
 r.finding('Same outer witnesses','The complete outer tuple is reconstructed with the same x and r, original center and room fields, Q ports, profiles, no-return fields and run witness. No field is dropped or replaced.')
 r.finding('Same inner witnesses','The inner tuple retains the same n, all earlier run witnesses, return/following fields, hMirrored, hInlet and hPaired. The new result is appended after hPaired.')
 r.finding('Same selected certificate','The original U5/Q4/Q9 conditions and complete selected certificate are passed to hPaired unchanged. The new consequence universally strengthens the same supplied pairs and selected index.')
 r.finding('Exact generic application','One12-argument generic call uses (columnSum e E), the original u, E/L, start=k, k and the same selected, plus actual admissibility and the unchanged U/T/R nongrowth clocks.')
 r.finding('Actual admissibility','Admissibility is derived from the original canonical representation using the exact Foundation supplier. No row replacement or new admissibility assumption is added.')
 r.finding('Clock aliasing only','The three changes to hcU/hcT/hcR merely expose the same local let-defined rows. S and Z retain the actual L and L+1 widths in the unchanged selected certificate.')
 r.finding('No added history or room','The public assumptions and the complete precondition before the new universal result are unchanged. There is no new U9, Q9, A-base, E-history or room hypothesis.')
 r.finding('Every strict/equality arm retained','The exact generic terminal profile is attached to each original stop, so both three-row strict and three-row selected-equality alternatives are retained with all actual carries.')
 r.finding('Inherited audit scopes','All inherited parent open lines, including UniformNineRun and the four other scope lines, occur in the full audit in the same order. The prior scope failure is not reintroduced.')
 r.finding('Complete expanded audit','The unchanged parent audit is retained literally, while both old and new tail consequences independently normalize to their literal expansions. All new profile and paired-stop shorthand is absent from the364091-byte audit.')
 r.finding('No new scalar proof','The actual proof consists of original-parent reuse, exact witness reconstruction, canonical admissibility and one generic call. It introduces no arithmetic enumeration or new scalar classifier.')
 r.finding('Source-only closure','This actual attachment and the new generic/bridge remain uncompiled. Earlier accepted native suppliers are reused only as provenance; no transitive source is promoted to accepted.')

def main():
 ap=argparse.ArgumentParser();ap.add_argument('input_dir');ap.add_argument('output_dir');args=ap.parse_args()
 root=pathlib.Path(args.input_dir);out=pathlib.Path(args.output_dir);out.mkdir(parents=True,exist_ok=True)
 authorities={};inputpins={}
 for name,expected in PINS.items():
  raw=(root/name).read_bytes();actual=pin(raw)
  if actual!=descriptor(expected):raise AssertionError(dump({'input':name,'expected':descriptor(expected),'actual':actual}))
  authorities[name]=raw;inputpins[name]=actual
 spec=importlib.util.spec_from_file_location('previously_reviewed_type_parser',root/'type_parser.py');g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
 reviews={name:Review(name)for name in ['BRIDGE','GENERIC','ACTUAL']};data={}
 try:
  for label,r in reviews.items():
   r.check('all immutable reviewer inputs exact',all(pin(authorities[n])==descriptor(PINS[n])for n in PINS))
   r.check('only separately reviewed pure type parser imported',inputpins['type_parser.py']==descriptor(PINS['type_parser.py']))
   history=json.loads(authorities['REVIEWER_HISTORY.json'])
   r.check('reviewer-only harness corrections preserved',history['source_corrections']==0 and history['native_executions']==0 and len(history['summary'])==3 and all(all(d[k]==v for k,v in pin(d['content']).items())for d in history['files'].values()))
   data[label]=common(r,label,authorities[label+'_PACKET.json'],authorities,g)
  bridge_review(reviews['BRIDGE'],data['BRIDGE'],authorities,g)
  defs=generic_review(reviews['GENERIC'],data['GENERIC'],data['BRIDGE'],authorities,g)
  actual_review(reviews['ACTUAL'],data['ACTUAL'],data['GENERIC'],authorities,g,defs)
 except Exception as e:
  failure={'schema':'p196-terminal-chain-reviewer-failure-v1','error':repr(e),'program':pin(pathlib.Path(__file__).read_bytes()),'results':{k:v.results for k,v in reviews.items()}}
  (out/'REVIEWER_FAILURE.json').write_text(dump(failure));raise
 summaries={}
 for label,r in reviews.items():
  b=data[label]
  report={
   'schema':'p196-independent-terminal-chain-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY_NO_CORRECTION',
   'reviewer':'verification_route','source_author':'direct196_frontier','delegation':'Root assigned independent review of this new terminal chain; previous225+22 and367+22 source authorities are reused without a new native or repeated-parent proof claim.',
   'scope':label,'packet':pin(authorities[label+'_PACKET.json']),'module':MODS[label],
   'source':pin(b['source']),'audit':pin(b['audit']),'full_endpoints':1,'endpoints':b['m']['endpoints'],'argument_counts':[COUNTS[label]],
   'checks':len(r.results),'all_checks_pass':all(x['passed']for x in r.results),'results':r.results,
   'findings_count':len(r.findings),'findings':r.findings,
   'complete_public_arguments':b['public']['arguments'],'complete_compact_public_goal':b['public']['goal'],
   'complete_literal_audit_example':b['built']['example'],'public_proof':b['public']['proof'],
   'inputs':inputpins,'executed_program':pin(pathlib.Path(__file__).read_bytes()),
   'reviewer_history':{'packet':inputpins['REVIEWER_HISTORY.json'],'scope':'Three disclosed reviewer data-shape/report-schema/inventory corrections; all failed reviewer programs and records are retained. No source or audit correction.'},
   'file_inventory':{n:pin(d['content'])for n,d in b['packet']['files'].items()},
   'exact_row_table':ROWS,'strict_row_indices':[1,2,6],'selected_row_indices':[3,4,5],
   'execution':{'python_data_only':True,'author_programs_executed':False,'lean':0,'native':0,'provider_original':0,'ref':0,'main':0,'accepted_dependency_rebuilds':0,'source_edits':0},
   'limits':'This is an independent source/API/mathematical review and exact literal-audit comparison, not Lean elaboration or a native acceptance. All three current modules remain uncompiled until separately verified.',
  }
  raw=dump(report);name=label+'_INDEPENDENT_REVIEW.json';(out/name).write_text(raw);summaries[label]={'checks':report['checks'],'findings':report['findings_count'],'report':pin(raw),'file':name}
 (out/'SUMMARY.json').write_text(dump(summaries));print(dump(summaries))

if __name__=='__main__':main()
