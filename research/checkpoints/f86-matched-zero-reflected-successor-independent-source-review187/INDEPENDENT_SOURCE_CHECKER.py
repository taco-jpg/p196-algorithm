#!/usr/bin/env python3
"""Saved-source interface and provenance checks; no Lean or author checker execution."""
from pathlib import Path
import hashlib
import json
import re
import sys

root=Path(sys.argv[1]); output=Path(sys.argv[2]); checks=[]
def check(name, value): checks.append({'name':name,'pass':bool(value)})
def pin(body):
    return {'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest(),'mode':'100644'}
def norm(text): return re.sub(r'\s+','',text)
def get(name): return (root/'candidate'/name).read_text()
expected=json.loads((root/'EXPECTED_FILES.json').read_text())
ev=json.loads((root/'ACTUAL_GIT_EVIDENCE.json').read_text())
scope=json.loads(get('SOURCE_SCOPE.json'))
side=json.loads((root/'author_readback/SOURCE_READBACK.json').read_text())
for name,binding in expected.items(): check('Whole current body '+name,pin((root/'candidate'/name).read_bytes())==binding)
check('Exactly five candidate bodies',len(expected)==5 and side['files']==expected)
check('Whole author readback',pin((root/'author_readback/SOURCE_READBACK.json').read_bytes())==ev['author_readback_binding'])
check('Author readback candidate matches current source',side['candidate']==ev['candidate'])
for name,binding in ev['external'].items(): check('Whole inherited closure reference '+name,pin((root/name).read_bytes())==binding)
source=get('source/MatchedZeroReflectedSuccessor.lean')
audit=get('source/MatchedZeroReflectedSuccessorAudit.lean')
phase=get('reference/ActualAncestorPhaseClosure.lean')
ports=get('reference/NineMatchedAncestorPorts.lean')
check('Scope binds exact source and audit',scope['source']==expected['source/MatchedZeroReflectedSuccessor.lean'] and scope['audit']==expected['source/MatchedZeroReflectedSuccessorAudit.lean'])
check('Source-only status and zero execution',scope['status']=='SOURCE_ONLY_UNCOMPILED' and scope['native_runs']==scope['accepted_parent_stage_repeats']==0 and scope['full_u1_exit_attachment']=='PENDING')
check('Only accepted direct parent imported',re.findall(r'^import\s+(\S+)\s*$',source,re.M)==scope['imports']==['ActualAncestorPhaseClosure'])
check('Audit imports only target source module',re.findall(r'^import\s+(\S+)\s*$',audit,re.M)==['MatchedZeroReflectedSuccessor'])
check('No pending corridor or new declaration axiom',not re.search(r'(?m)^\s*(?:axiom|opaque|unsafe)\b',source) and not re.search(r'\b(?:sorry|admit|by_contra|native_decide)\b',source) and 'Corridor' not in source)
check('Explicit arguments and synchronous elaboration', 'set_option autoImplicit false' in source and 'set_option Elab.async false' in source and 'set_option autoImplicit false' in audit and 'set_option Elab.async false' in audit)

def declaration(text,name):
    start=text.index('theorem '+name+'\n')+len('theorem '+name)
    end=text.index(' := by',start)
    header=text[start:end]
    i=0; binders=[]
    while True:
        while i<len(header) and header[i].isspace(): i+=1
        if header[i]==':':
            result=header[i+1:].strip(); break
        assert header[i]=='(', (name,i,header[i:i+40])
        depth=0; begin=i
        while i<len(header):
            if header[i]=='(': depth+=1
            elif header[i]==')':
                depth-=1
                if depth==0: break
            i+=1
        content=header[begin+1:i]
        names,type_=content.split(':',1)
        binders.append({'names':names.split(),'type':type_.strip()})
        i+=1
    following=re.search(r'(?m)^(?:theorem |#print |end )',text[end+6:])
    body_end=end+6+following.start() if following else len(text)
    return {'name':name,'header':header,'binders':binders,'arity':sum(len(b['names']) for b in binders),'result':result,'proof':text[end+6:body_end].strip()}

names=['same_matched_zero_reflected_zero_successor','same_matched_zero_low00_high100_upper_successor']
src=[declaration(source,n) for n in names]
lit=[declaration(audit,'literal_'+n) for n in names]
check('Exactly two public source and two audit declarations',re.findall(r'(?m)^theorem (\w+)',source)==names and re.findall(r'(?m)^theorem (\w+)',audit)==['literal_'+n for n in names])
check('Exact thirteen and twenty-one arguments', [x['arity'] for x in src]==[13,21]==scope['public_arities']==[x['arity'] for x in lit])
matched0='P i=0+9*carry P (W-i) ∧ carry P (i+1)=carry P (W-i)'
matched_next='(P (i+1)=base+9*carry P (W-(i+1)) ∧ carry P ((i+1)+1)=carry P (W-(i+1)))'
upper_next='(P (i+1)=9 ∧ carry P ((i+1)+1)=0 ∧ carry P (W-(i+1))=1)'
interfaces=[]
for index,(a,b) in enumerate(zip(src,lit)):
    check('Same ordered binder names '+a['name'],[x['names'] for x in a['binders']]==[x['names'] for x in b['binders']])
    for x,y in zip(a['binders'],b['binders']):
        expanded=matched0 if x['type']=='Matched P W i 0' else x['type']
        check('Complete literal binder '+a['name']+'/'+','.join(x['names']),norm(expanded)==norm(y['type']))
    expanded_result=a['result'].replace('Matched P W (i+1) base',matched_next).replace('UpperMismatch P W (i+1)',upper_next)
    check('Entire expanded result '+a['name'],norm(expanded_result)==norm(b['result']))
    args=[name for group in a['binders'] for name in group['names']]
    check('Literal application keeps every argument '+a['name'],norm(b['proof'])==norm('exact '+a['name']+' '+' '.join(args)))
    interfaces.append({'source_name':a['name'],'literal_name':b['name'],'arity':a['arity'],'ordered_arguments':args,'complete_source_header':a['header'],'complete_literal_header':b['header'],'complete_source_result':a['result'],'complete_literal_result':b['result']})

matched_definition=ports.split('def Matched ',1)[1].split('\ndef CarryTransfer ',1)[0]
upper_definition=phase.split('def UpperMismatch ',1)[1].split('\ndef AncestorPhase ',1)[0]
check('Exact imported Matched definition',norm(matched_definition)==norm('(A : Nat → Nat) (V i base : Nat) : Prop := A i = base + 9 * carry A (V - i) ∧ carry A (i + 1) = carry A (V - i)'))
check('Exact imported UpperMismatch definition',norm(upper_definition)==norm('(A : Nat → Nat) (V i : Nat) : Prop := A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1'))
supplier=declaration(phase,'same_matched_ancestor_phase_step')
check('Imported ancestor transfer has exact eleven arguments',supplier['arity']==11 and [n for x in supplier['binders'] for n in x['names']]==['A','P','V','i','base','hA','hi','hGrowA','hAP','hBase','hMatch'])
check('Both transfer applications preserve same P U W i and base0',norm(source).count(norm('same_matched_ancestor_phase_step P U W i 0 hP hRoom hGrowP hPU (by decide) hMatch'))==2)
check('Supplier exposes all three alternatives without extra premise',all(norm(x) in norm(supplier['result']) for x in ['nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧ P (i + 1) = base + nextBase','LowerMismatch A V (i + 1) ∧ P (i + 1) + 1 = base','UpperMismatch A V (i + 1) ∧ P (i + 1) = base + 10']))
check('Both proofs derive U-width room internally',source.count('have inside : i+1<L := by omega')==2 and source.count('have index : L-1-(i+1)=L-((i+1)+1) := by omega')==2)
check('First proof preserves matched output base and zero-base emission', '∃ base, base≤9 ∧ Matched P W (i+1) base ∧ U (i+1)=base' in src[0]['result'] and 'by simpa only [Nat.zero_add] using emission' in src[0]['proof'])
check('First proof uses reflected carry zero to bound output by9','have back : 0=(U (i+1)+carry U (L-((i+1)+1)))/10' in src[0]['proof'] and 'have bound : U (i+1)≤9 := by omega' in src[0]['proof'])
check('Second proof derives nine-or-ten before exclusion','have bound : U (i+1)≤10 := by' in src[1]['proof'] and 'have options : U (i+1)=9 ∨ U (i+1)=10 := by omega' in src[1]['proof'])
check('Second proof derives outgoing U and T bits','have uNextBack : carry U (L-((i+1)+1))=1 := by omega' in src[1]['proof'] and 'have tNextBack : carry (nextColumns U L) (L-((i+1)+1))=0 := by omega' in src[1]['proof'])
check('Second proof transports exact T9 and R18 into the carry equations','have tNine : nextColumns U L (i+1)=9 := by' in src[1]['proof'] and 'have rEighteen : nextColumns (nextColumns U L) L (i+1)=18 := by' in src[1]['proof'] and 'simpa only [index,hRh,rEighteen]' in src[1]['proof'])
check('Closed arithmetic used in the nine branch', (9+1)//10==1 and (9+0)//10==0 and (9+0)%10+(9+1)%10==9 and (9+0)%10+(9+0)%10==18 and 18//10==1)
check('Second proof returns the supplier upper alternative with ten','exact ⟨upper,ten⟩' in src[1]['proof'] and norm(src[1]['result'])==norm('UpperMismatch P W (i+1) ∧ U (i+1)=10'))
check('Both complete axiom queries retained',re.findall(r'(?m)^#print axioms (\w+)',source)==names and re.findall(r'(?m)^#print axioms (\w+)',audit)==['literal_'+n for n in names])

for module,file in [('ActualAncestorPhaseClosure','reference/ActualAncestorPhaseClosure.lean'),('NineMatchedAncestorPorts','reference/NineMatchedAncestorPorts.lean')]:
    check('Exact accepted supplier source '+module,scope['parents'][module]['source']==expected[file])
    check('Declared accepted object has complete identity '+module,set(scope['parents'][module]['accepted_object'])=={'bytes','sha256','git_blob_sha1','mode'} and len(scope['parents'][module]['accepted_object']['sha256'])==64)
check('ActualAncestor object is the retained checked supplier',scope['parents']['ActualAncestorPhaseClosure']['accepted_object']['sha256']=='0f9768b818b845a6063d7da652feb4aecce591cb62765e25ce22e9b404335b6b' and scope['parents']['ActualAncestorPhaseClosure']['accepted_object']['bytes']==928512)
check('NineMatched object is the retained checked supplier',scope['parents']['NineMatchedAncestorPorts']['accepted_object']['sha256']=='52be3fdb9444012b1af381f6567bf4f1b57f4c1cac788cf40bcbb21afa9adf28' and scope['parents']['NineMatchedAncestorPorts']['accepted_object']['bytes']==1617584)
closure=json.loads((root/'external/ROOT_PARENT_CLOSURE_REVIEW.json').read_text())
closure_side=json.loads((root/'external/PARENT_CLOSURE_READBACK.json').read_text())
check('Inherited exact source-closure review/readback authority',scope['reused_parent_source_closure']=={'commit':'754c703b33f634f14540da9fc00eb5d3ebff35fa','readback':'906d9c487303df61d194db75daecdf74d78bc4bb'} and closure_side['candidate']['commit']==scope['reused_parent_source_closure']['commit'] and closure_side['files']['ROOT_CLOSURE_REVIEW.json']==pin((root/'external/ROOT_PARENT_CLOSURE_REVIEW.json').read_bytes()))
check('Both supplier imports occur in saved accepted closure',closure['status']=='PASS_CURRENT_GENERIC41_SOURCE_IMPORT_CLOSURE' and all(any(x['name']=='Closed project import '+m and x['pass'] for x in closure['checks']) for m in scope['parents']))
check('Historical resource qualification remains explicit',all('no separate measured resource file' in x['historical_resource_qualification'] for x in scope['parents']['ActualAncestorPhaseClosure']['origins'][0]['evidence_row']['stages']))

raw=ev['raw']; prefix=ev['candidate']['root']+'/'
check('Raw candidate identity and sole checkpoint parent',raw['commit']['sha']==ev['candidate']['commit'] and raw['commit']['tree']['sha']==ev['candidate']['tree'] and [x['sha'] for x in raw['commit']['parents']]==['83e7331771258e41cb94de4d09730eb24ec76359'])
rows=[x for x in raw['packet_tree']['tree'] if x['type']=='blob']
check('All five actual raw Git identities',raw['packet_tree']['sha']==ev['candidate']['packet_tree'] and raw['packet_tree']['truncated'] is False and len(rows)==5 and all(any(x['path']==n and x['sha']==b['git_blob_sha1'] and x['size']==b['bytes'] and x['mode']==b['mode'] for x in rows) for n,b in expected.items()))
check('Only five exact source additions',len(raw['delta'])==5 and all(x['status']=='added' and x['filename'].startswith(prefix) and x['sha']==expected[x['filename'][len(prefix):]]['git_blob_sha1'] for x in raw['delta']))
check('Author sidecar exact sole parent',raw['side_commit']['sha']==ev['author_readback']['commit'] and [x['sha'] for x in raw['side_commit']['parents']]==[ev['candidate']['commit']])
check('Author sidecar exact sole addition',len(raw['side_delta'])==1 and raw['side_delta'][0]['status']=='added' and raw['side_delta'][0]['sha']==ev['author_readback_binding']['git_blob_sha1'] and raw['side_delta'][0]['filename']==ev['author_readback']['root']+'/SOURCE_READBACK.json')

report={'schema':187,'status':'PASS_INDEPENDENT_SOURCE_ONLY_UNCOMPILED' if all(x['pass'] for x in checks) else 'FAILED_CURRENT_SOURCE_REVIEW','candidate':ev['candidate'],'checks':checks,'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'interfaces':interfaces,'execution':{'native':0,'source_edits':0,'author_suite_rerun':0,'accepted_parent_suite_or_native_rerun':0},'qualification':'Source/type/provenance review only; no target compile, kernel replay or actual axiom output was produced. Parent object identities and historical source closure are inherited.'}
output.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],'failures':[x['name'] for x in checks if not x['pass']]}))
sys.exit(0 if report['failed']==0 else 1)
