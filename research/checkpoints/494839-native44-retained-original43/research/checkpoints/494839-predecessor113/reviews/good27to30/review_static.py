from pathlib import Path
import re, json, hashlib

ROOT = Path('/workspace/scratch/494839441414')
PACKET = ROOT / 'frontier_good_n12_phase27_30/packet'
DEST = ROOT / 'semantic_recovery/good27to30_review'
checks = []

def pin(raw):
    if isinstance(raw, str): raw = raw.encode()
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(), 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def check(name, condition, detail=None):
    checks.append({'name': name, 'pass': bool(condition), 'detail': detail})
    if not condition: raise AssertionError(name)

def declarations(source):
    starts = list(re.finditer(r'(?m)^(private )?(def|theorem) (\w+)', source))
    result = []
    for i, match in enumerate(starts):
        block = source[match.start():starts[i+1].start() if i+1<len(starts) else len(source)]
        block = re.split(r'\n#print|\nend ', block)[0].rstrip()+'\n'
        mark = block.index(':=')
        signature = block[:mark].rstrip()+'\n'
        result.append({'name': match[3], 'kind': match[2], 'private': bool(match[1]), 'complete': block, 'complete_type': signature, 'body': block[mark:], 'declaration': pin(block), 'type': pin(signature)})
    return result

def tree_members(expression):
    tokens = re.findall(r'\.node|\.empty|\(|\)|\[[0-9, ]*\]', expression)
    check('tree expression uses literal constructors only', re.sub(r'\.node|\.empty|\(|\)|\[[0-9, ]*\]|\s+', '', expression)=='')
    cursor = 0
    def parse():
        nonlocal cursor
        token = tokens[cursor]; cursor += 1
        if token == '(':
            value = parse()
            assert tokens[cursor] == ')'; cursor += 1
            return value
        if token == '.empty': return []
        assert token == '.node'
        left = parse()
        value = json.loads(tokens[cursor]); cursor += 1
        right = parse()
        return left+[value]+right
    result = parse()
    check('tree parser consumes whole literal', cursor==len(tokens))
    return result

manifest = json.loads((PACKET/'MANIFEST.json').read_text())
index = json.loads((PACKET/'PACKAGE_INDEX.json').read_text())
handoff = json.loads((PACKET/'HANDOFF.json').read_text())
identity = json.loads((PACKET/'HELPER_IDENTITY.json').read_text())
delta = json.loads((PACKET/'NAMESPACE_CORRECTION.json').read_text())
tree_path = ROOT/'cp99_root/src/P196/W20ScalarT240/Terminal22N12GoodElevenTrees.lean'
tree_text = tree_path.read_text()
check('tree source exact', pin(tree_text)==handoff['tree_source'])
check('dependency module exact', tree_text.startswith('import P196.W20ScalarT240.PrefixTreeMembership\n'))
check('target guard exact', 'def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  if s=27 then decide (q.getD 6 0≠10) else true\n' in tree_text)
member_lists = {}
for phase in range(27,32):
    expression = re.search(r'def tree'+str(phase)+r' : PrefixTree := (.*?)\ndef at'+str(phase)+r' : List \(List Nat\) := members tree'+str(phase)+r'\n', tree_text, re.S)[1]
    member_lists[phase] = tree_members(expression)

file_pins = {}
for name, expected in manifest['files'].items():
    actual = pin((PACKET/name).read_bytes()); file_pins[name] = actual
    check('manifest '+name, actual==expected)
check('index manifest', index['manifest']==pin((PACKET/'MANIFEST.json').read_bytes()))
for name, expected in index['files'].items():
    check('index '+name, pin((PACKET/name).read_bytes())==expected)

records = []
for phase in range(27,31):
    module = 'Terminal22N12GoodElevenStep'+str(phase)
    source = (PACKET/(module+'.lean.txt')).read_text()
    original = (PACKET/'history/generated'/(module+'.lean.txt')).read_text()
    declared = next(x for x in identity['source_records'] if x['phase']==phase)
    report = next(x for x in handoff['modules'] if x['phase']==phase)
    correction = next(x for x in delta['changes'] if x['module']==module)
    check(module+' source', pin(source)==report['source']==declared['source']==correction['current'])
    check(module+' old source', pin(original)==report['original_generated_source']==correction['old'])
    check(module+' whole inverse', source.count(correction['new_line'])==1 and source.replace(correction['new_line'],correction['old_line'])==original)
    check(module+' import', re.findall(r'^import .*$',source,re.M)==['import P196.W20ScalarT240.Terminal22N12GoodElevenTrees'])
    current = declarations(source); previous = declarations(original)
    check(module+' declaration count', len(current)==2*report['piece_count']+1==len(previous)==len(declared['declarations']))
    parts=[]; pieces=[]
    for new, old, recorded in zip(current, previous, declared['declarations']):
        label = module+'.'+new['name']
        check(label+' exact complete generated block', new['complete']==old['complete'])
        for field in ['name','kind','private','complete_type','declaration','type']:
            check(label+' recorded '+field, new[field]==recorded[field])
        if new['kind']=='def':
            check(label+' part name', new['name']=='part'+str(len(parts)))
            data=json.loads(new['body'][2:].strip());parts.append(data)
            check(label+' partition size', 1<=len(data)<=8)
        elif new['name'].startswith('piece'):
            number=len(pieces);pieces.append(new)
            expected=('theorem piece'+str(number)+' : ∀ c : Fin 2, part'+str(number)+'.all (fun q => decide (\n'
                +'    partialEdgeB '+str(phase)+' q ((partialRaw '+str(phase)+' q c.val).drop (advance '+str(phase)+')) c.val=true →\n'
                +'    targetGuard '+str(phase+1)+' ((partialRaw '+str(phase)+' q c.val).drop (advance '+str(phase)+'))=true →\n'
                +'    contains ((partialRaw '+str(phase)+' q c.val).drop (advance '+str(phase)+')) tree'+str(phase+1)+'=true))=true := by\n  decide +kernel\n')
            check(label+' full finite theorem template', new['complete']==expected)
    flat=[row for part in parts for row in part]
    check(module+' complete source partition', flat==member_lists[phase])
    check(module+' disjoint source lists',len({tuple(q) for q in flat})==len(flat))
    check(module+' source state count',len(flat)==report['source_state_count'])
    check(module+' target state count',len(member_lists[phase+1])==report['target_state_count'])
    check(module+' width alignment', {len(q) for q in flat}=={10 if phase<=28 else 9} and {len(q) for q in member_lists[phase+1]}=={10 if phase+1<=28 else 9})
    endpoint=current[-1];total=len(parts)
    concat='part'+str(total-1)
    for i in range(total-2,-1,-1):concat='part'+str(i)+' ++ ('+concat+')'
    expected=('theorem phase'+str(phase)+' : treeStepClaim '+str(phase)+' at'+str(phase)+' tree'+str(phase+1)+' (targetGuard '+str(phase+1)+') := by\n'
        +'  unfold treeStepClaim\n  intro c\n  have partition : at'+str(phase)+'='+concat+' := by rfl\n'
        +'  rw [partition]\n  repeat rw [List.all_append]\n  rw ['+', '.join('piece'+str(i)+' c' for i in range(total))+'] <;> rfl\n')
    check(module+' full aggregate proof template',endpoint['complete']==expected)
    logname='executions/'+module+'.attempt01.log';log=(PACKET/logname).read_text()
    runname='executions/'+module+'.attempt01.run.json';run=json.loads((PACKET/runname).read_text())
    check(module+' successful original exit',run['exit_code']==0 and run['source_unchanged_during_run'] is True)
    check(module+' run source',run['actual_source_sha256']==run['source_sha256_before']==report['source']['sha256'] and run['source'].endswith('/'+module+'.lean'))
    check(module+' raw log pin',pin(log)==report['log'])
    check(module+' no error diagnostic',not re.search(r'\berror:|\bsorryAx\b',log))
    axiom_text=log
    log_extraction=None
    if phase==30:
        old_text="piece33' does not .olean serialization took 641ms\ndepend on any axioms"
        new_text="piece33' does not depend on any axioms"
        check(module+' exact profiler interleave',log.count(old_text)==1)
        axiom_text=log.replace(old_text,new_text)
        log_extraction={'raw_fragment':old_text,'extracted_fragment':new_text,'occurrences':1,'original_log_unchanged':True}
        check(module+' profiler extraction inverse',axiom_text.replace(new_text,old_text)==log)
    axioms={}
    for match in re.finditer(r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])",axiom_text):
        axioms[match[1]]= [] if match[2].startswith('does') else [x.strip() for x in match[3].split(',')]
    check(module+' complete axiom output',len(axioms)==total+1)
    for name, value in axioms.items():
        check(name+' exact axioms',value==(['propext'] if name.endswith('.phase'+str(phase)) else []))
    check(module+' original object output path',run['output']==report['original_object_local_path'])
    check(module+' exact bounds and qualification',run['bounds']=={'seconds':1200,'address_space_bytes':6442450944} and run['canonical_acceptance'] is False and run['accepted_foundation_compiles']==run['accepted_foundation_replays']==0)
    check(module+' original elapsed time',run['elapsed_seconds']==report['elapsed_seconds'])
    check(module+' retained first invocation',report['first_invocation'] is True and correction['previous_invocations']==0)
    records.append({'phase':phase,'source':report['source'],'declarations':current,'source_states':flat,'target_literal_identity':pin(json.dumps(member_lists[phase+1],separators=(',',':'))+'\n'),'piece_count':total,'complete_type':endpoint['complete_type'],'execution':run,'axioms':axioms,'log_extraction':log_extraction})

check('204 total complete declarations',sum(len(x['declarations']) for x in records)==204==identity['total_declarations'])
check('100 finite pieces',sum(x['piece_count'] for x in records)==100)
result={'schema':'p196-independent-good27-30-static-comparison-v1','status':'PASS','reviewer':'semantic_review','manifest':pin((PACKET/'MANIFEST.json').read_bytes()),'index':pin((PACKET/'PACKAGE_INDEX.json').read_bytes()),'tree_source':handoff['tree_source'],'membership_source':{'git_blob':'2f83223eb780074ee8cacee6047fb16f8db62dd2','bytes':3018,'sha256':'af5e27cabcff278c3630f12b656b60f00c7777c8270466438ad2f7d6f6669dc3'},'records':records,'files':file_pins,'checks':checks,'checks_total':len(checks),'checks_passed':sum(x['pass'] for x in checks),'transition_evaluations':0,'compiler_invocations':0,'object_replays':0,'saved_data_scope':'Exact literal partition-to-current-tree comparison. Root/frontier separate provenance review owns saved JSON union origin across all fourteen stages.','raw_object_custody_scope':'Only original receipt/object identities checked; root owns raw object publication.'}
DEST.mkdir(parents=True,exist_ok=True)
text=json.dumps(result,ensure_ascii=False,indent=2)+'\n'
(DEST/'INDEPENDENT_COMPARISON.json').write_text(text)
print(json.dumps({'comparison':pin(text),'checks':len(checks),'declarations':204,'finite_pieces':100,'aggregate_endpoints':4}))
