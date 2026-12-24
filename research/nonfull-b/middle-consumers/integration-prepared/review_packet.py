"""Review only original byte bindings and the inactive integration specification.

No Lean compiler, kernel checker, subprocess, network or Git-ref operation occurs.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tarfile
import zipfile

ap = argparse.ArgumentParser()
ap.add_argument('--packet', type=Path, default=Path(__file__).resolve().parent)
ap.add_argument('--clock-zip', type=Path, required=True)
ap.add_argument('--padded-zip', type=Path, required=True)
ap.add_argument('--frontier-zip', type=Path, required=True)
ap.add_argument('--r13-packet', type=Path, required=True)
ap.add_argument('--output', type=Path, required=True)
a = ap.parse_args()
root = a.packet
checks = []
def check(condition, name, **details):
    checks.append({'check': name, 'passed': bool(condition), **details})
    if not condition: raise AssertionError(name)
def sha(data): return hashlib.sha256(data).hexdigest()
def gitsha(data): return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def getjson(path): return json.loads((root/path).read_text())
def filecheck(row):
    b=(root/row['path']).read_bytes()
    check(len(b)==row['bytes'] and sha(b)==row['sha256'] and gitsha(b)==row['git_blob_sha'], 'exact packet binding: '+row['path'])
    return b
def scan_imports(source):
    # Strip nested block comments and line comments before recognizing commands.
    text=source.decode(); out=[]; i=0; depth=0
    while i<len(text):
        if text.startswith('/-',i):depth+=1;i+=2;continue
        if depth and text.startswith('-/',i):depth-=1;i+=2;continue
        if not depth and text.startswith('--',i):
            end=text.find('\n',i);i=len(text) if end<0 else end;continue
        if not depth:out.append(text[i])
        elif text[i]=='\n':out.append('\n')
        i+=1
    check(depth==0,'balanced source comments')
    return [m for line in ''.join(out).splitlines() if re.match(r'^\s*import\s',line) for m in line.split()[1:]]

ANCHORS = {
 'P196Research70.BDeltaOneClockResidue':('f6a68fb67ea8d487ec4e8062df9b20a859440780b0f53ff71439b1503cd19bdf','723d154477246b5f25daf4ab5764d501830d2ebe8480fa8dfb94114191f23c7e'),
 'P196Research70.BMiddlePaddedValue':('7aff81f7c92148b22a8b2dcfa69959b216821aeafdd8cafd45e74ccb7af74fd0','2320239de62650759d225ec81fa111647a4460b0d9e9a9a1a29d46fad4ddf43b'),
 'P196Research70.BFrontierMiddleAdapter':('7799dec37b5dc69b36d694118f78132fd717b57ecbc8aebb4cc31bbf811eba5e','375825c99cb98a919fde64eacad198f46f8276f4c65c9e92831ab28126705372'),
 'P196Research13.BDeltaOneFullWord':('6aa16a73b695d6394442a949e44eb288c19d4a9a097590c18cb58e6dd1541263','274d5e8c36920f51f99f5f259db842e4af85bd881cf1e3b475734b9f7f91ea4b'),
 'P196Research13.BDeltaOneExactValue':('595e95484dc75a82c03041d4ddd1bc776e76c261a14b945092c56fd299d54e14','6d75a6f3e530b812a4f575b39c90c2d93352dc4b7d859a641fc4efb6a3249dcd'),
 'P196Research13.BMiddleProjection':('64a709919157bd1eb19cbff6040b5d1daa5a37662ac8c4d0df7d2871974ac893','9a1d84cc92588a7a4218f506d5a184f858eadec9170225e6bee605a1166ffc13'),
 'P196Research13.BMiddleActual':('318b662ffacd6ec80e5620960a2da22448ea38775a2bd18fa662d382369308fe','fadb78b5d7093bf513e6acaaa80757cd1ccc74ffccc9ab63eea6b1387179a2d6'),
}
EXPECTED_ENDPOINTS={
 'P196Research70.BDeltaOneClockResidue.actual196_delta_one_clock_mod_six',
 'P196Research70.BMiddlePaddedValue.padded_digit_join',
 'P196Research70.BMiddlePaddedValue.padded_value_join',
 'P196Research70.BMiddlePaddedValue.actual_B_padded_middle_contract',
 'P196Research70.BFrontierMiddleAdapter.actual_B_frontier_middle_contract',
}
EXPECTED_RECEIPTS={
 'clock':'ef267b5acca03d1997c262990f36c0e0a7a71fa6233ec9117859d4e28603b689',
 'padded':'fa1f922023ba362dc5e2b160cc9f744a7507711afec31f2bcb15005378b3d770',
 'frontier':'cef48004fbcbb3e9c011cc85eb6ebb8aef41e685261c07124c56632444b4fae5',
}
try:
    packet=getjson('INTEGRATION_PACKET.json')
    check(packet['canonical_destination']=='UNASSIGNED' and packet['canonical_native_verification']=='NOT_PERFORMED','canonical placement and acceptance remain unassigned')
    check(packet['new_lean_or_checker_processes_started']==0 and packet['active_source_edits']==0,'no active-source or new proof verification claim')
    carriers=getjson('evidence/original-carriers.json')
    paths={'clock':a.clock_zip,'padded':a.padded_zip,'frontier':a.frontier_zip,'r13_packet647':a.r13_packet}
    for name,p in paths.items():
        b=p.read_bytes(); row=carriers[name]
        check((len(b),sha(b),gitsha(b))==(row['bytes'],row['sha256'],row['git_blob_sha']),'original carrier identity: '+name)
    check(carriers['clock']['evidence_commit']=='aa587f479eaa37896560f3961f302d8ce3a889aa','clock permanent publication')
    check(carriers['padded']['evidence_commit']=='9a1dad88a6c64c8726410782f555ccf747344f23','padded permanent publication')
    check(carriers['frontier']['evidence_publication_commit']=='8030861a1e215ce00c2266acb5d7add1d789b180','frontier permanent publication')
    check(carriers['frontier']['git_blob_sha']=='39961460193aad15ff7bc2b59a6de58f2dece9eb','frontier exact published ZIP blob')
    origins=getjson('evidence/original-member-bindings.json')['members']
    check(len(origins)==54,'selected original-member count')
    check(len({x['packet_path'] for x in origins})==54,'selected original-member destinations unique')
    for row in origins:
        path=root/row['packet_path']; original_path=paths[row['carrier']]
        if row['carrier']=='r13_packet647':
            with tarfile.open(original_path) as t:b=t.extractfile(row['member']).read()
        else:
            with zipfile.ZipFile(original_path) as z:b=z.read(row['member'])
        check(path.read_bytes()==b,'byte-identical original member: '+row['packet_path'])
        check((len(b),sha(b),gitsha(b))==(row['bytes'],row['sha256'],row['git_blob_sha']),'original member three-way identity: '+row['packet_path'])
    targets=getjson('targets.json')['modules']
    components=getjson('dependencies/researcher13.json')['records']
    check(len(targets)==3 and len(components)==4,'three target modules and four original dependencies')
    check({x['module'] for x in targets+components}==set(ANCHORS),'exact seven original module identities')
    check(len(list((root/'sources').rglob('*.lean.txt')))==7,'exact seven inactive original sources')
    for row in targets+components:
        mod=row['module']; source=filecheck(row['source']); obj=filecheck(row['object']); audit=filecheck(row['original_audit'])
        check((sha(source),sha(obj))==ANCHORS[mod],'independently pinned source/object anchors: '+mod)
        check(scan_imports(source)==row['original_imports'],'original import commands: '+mod)
        check(re.findall(rb'^namespace ([^\s]+)$',source,re.M)==[mod.encode()],'unchanged namespace: '+mod)
        check(row['canonical_module']=='UNASSIGNED' and not row['canonical_acceptance'],'inactive canonical status: '+mod)
        printed=re.findall(rb'^#print axioms (\S+)',audit,re.M)
        check([x.decode() for x in printed]==row['audited_endpoints'],'original imported axiom coverage: '+mod)
        examples=len(re.findall(rb'^example\b',audit,re.M)); expected=1 if mod.endswith('BFrontierMiddleAdapter') else 0
        check(examples==expected==row['original_audit_coverage']['explicit_complete_type_example_count'],'exact original type-example coverage: '+mod)
        check(row['original_audit_coverage']['explicit_complete_type_examples_claimed']==bool(expected),'no print-only audit upgraded: '+mod)
        evidence=row['original_module_acceptance']
        check(evidence['source_sha256']==sha(source) and evidence['object_sha256_before_replay']==sha(obj)==evidence['object_sha256_after_replay']==evidence['object_sha256_after_audit'],'original receipt source/object binding: '+mod)
        check(all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in evidence['axioms'].values()),'original recorded axiom limits: '+mod)
        for log in row['original_logs'].values():filecheck(log)
    for tag,h in EXPECTED_RECEIPTS.items():check(sha((root/f'evidence/{tag}/receipt.json').read_bytes())==h,'pinned original target receipt: '+tag)
    for row in components:
        acc=row['original_acceptance']; raw=getjson(acc['original_receipt_path'])
        check(raw['status']==acc['original_run_status'],'original aggregate status retained: '+row['module'])
        expected_failed=not row['module'].endswith('BMiddleActual')
        check((raw['status']=='FAILED')==expected_failed,'failed containing run not upgraded: '+row['module'])
        check(not row['aggregate_failed_run_upgraded'],'explicit aggregate boundary: '+row['module'])
        rpin=getjson(acc['original_pins_path']); pin=next(x for x in rpin['modules'] if x['module']==row['module'])
        check(rpin['prepared_files'][pin['audit_file']]==row['original_audit']['sha256'],'researcher13 original harness pin: '+row['module'])
    declared=getjson('declarations.json')['declarations']
    check({x['fully_qualified_name'] for x in declared}==EXPECTED_ENDPOINTS and len(declared)==5,'exact five declaration names')
    for row in declared:
        data=(root/row['source']['path']).read_bytes(); statement=row['original_statement_exact'].encode(); start=row['source_start_byte']; end=row['source_end_byte_exclusive']
        check(data[start:end]==statement and data[end:end+5]==b':= by','exact full header byte slice: '+row['fully_qualified_name'])
        short=row['fully_qualified_name'].split('.')[-1]
        match=re.search(rb'^theorem '+short.encode()+rb'\b',data,re.M)
        check(match is not None and match.start()==start and data.index(b':= by',start)==end,'independent declaration boundary: '+row['fully_qualified_name'])
        check(sha(statement)==row['original_statement_utf8_sha256'],'declaration header digest: '+row['fully_qualified_name'])
        check(data.startswith(row['context_prefix_exact'].encode()),'original declaration context: '+row['fully_qualified_name'])
    front=next(x for x in declared if x['fully_qualified_name'].endswith('actual_B_frontier_middle_contract'))
    audit=(root/'audits/original/P196Research70_BFrontierMiddleAdapter.lean.txt').read_text()
    # The inner let binds c using :=; stop at the final example proof assignment.
    ah=audit[audit.index('example')+len('example'):audit.rindex(':=')]
    sh=front['original_statement_exact'].split('actual_B_frontier_middle_contract',1)[1]
    params=[];cursor=0
    while True:
        while cursor<len(sh) and sh[cursor].isspace():cursor+=1
        if sh[cursor]!='(':break
        start=cursor;level=0
        while cursor<len(sh):
            if sh[cursor]=='(':level+=1
            if sh[cursor]==')':level-=1
            cursor+=1
            if level==0:break
        params.append(sh[start:cursor])
    check(sh[cursor]==':' and len(params)==7,'frontier original binder inventory')
    check([p[1:].split(':',1)[0].strip() for p in params]==['t L m','d e','ht','hwidth','hcan','hp','he'],'frontier original data and hypothesis binder order')
    result=sh[cursor+1:].replace('MiddleHistory','P196Research13.BMiddleActual.MiddleHistory')
    expected=': ∀ '+params[0]+' '+params[1]+', '+' → '.join(p[1:-1].split(':',1)[1] for p in params[2:])+' → '+result
    norm=lambda s:re.sub(r'[\s;]+','',s)
    check(norm(ah)==norm(expected),'frontier complete type matches after explicit binder, qualification and let-separator normalization')
    dag=getjson('dependencies/original-import-dag.json'); nodes={x['module']:x for x in dag['nodes']}
    check(len(nodes)==len(dag['nodes'])==90 and len(dag['edges'])==154,'complete original union inventory counts')
    for row in targets+components:check(nodes[row['module']]['imports']==row['original_imports'],'research import DAG edge identity: '+row['module'])
    for tag in EXPECTED_RECEIPTS:
        pins=getjson(f'evidence/{tag}/pins.json')
        for dep in pins['dependencies']:
            check(nodes[dep['module']]['original_pinned_record']==dep,'retained original dependency pin: '+tag+'/'+dep['module'])
    for dep in getjson('evidence/clock/pins.json')['legacy_modules']:
        check(nodes[dep['module']]['original_clock_pin_record']==dep,'original established clock dependency: '+dep['module'])
    colors={}
    def dfs(m):
        check(colors.get(m)!=1,'acyclic import traversal: '+m)
        if colors.get(m)==2:return
        colors[m]=1
        for d in nodes[m]['imports']:
            check(d in nodes or not d.startswith('P196'),'no unmapped original project import: '+m+' -> '+d)
            if d in nodes:dfs(d)
        colors[m]=2
    for m in nodes:dfs(m)
    for m,count in [('P196Research70.BDeltaOneClockResidue',85),('P196Research70.BMiddlePaddedValue',83),('P196Research70.BFrontierMiddleAdapter',84)]:
        seen=set(); todo=[m]
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n);todo.extend(d for d in nodes[n]['imports'] if d in nodes)
        check(sorted(seen)==dag['target_reachable_modules'][m] and len(seen)==count,'exact original reachable target closure: '+m)
    mapping=getjson('mapping-obligations.json')
    check(mapping['all_project_import_edges']==dag['edges'],'complete mapping obligation edge inventory')
    check(all(x['canonical_module']=='UNASSIGNED' for x in nodes.values()),'all current canonical destinations unassigned')
    check(all(x['mapped_import']=='UNASSIGNED' for x in dag['edges'] if x['owner_mapping_required']),'no invented project import destination')
    check(not list(root.rglob('*.lean')) and not list(root.rglob('*.olean')),'all Lean source/object payloads remain inactive extensions')
    check(not (root/'lean').exists() and not (root/'.github').exists(),'no active source tree or workflow payload')
    generic=getjson('dependencies/generic2-existing-packet.json')
    check(generic['existing_packet_reused_by_reference'] and not generic['packet_modified'] and not generic['existing_candidate_canonical_acceptance'],'generic2 packet reused without duplicate acceptance')
    result={'schema':'p196-middle-consumer-preparation-review-v1','status':'PASS_STATIC_ORIGINAL_IDENTITY_PREPARATION','checks_passed':len(checks),'checks':checks,'original_member_copies':54,'target_modules':3,'target_declarations':5,'researcher13_dependency_modules':4,'module_inventory':90,'import_edges':154,'canonical_destinations':'UNASSIGNED','canonical_acceptance':False,'new_native_processes':0,'new_proof_credit':False,'scope':'Byte identities, exact declaration statements, original coverage and integration interfaces only. Original proof stages were not repeated.'}
except Exception as exc:
    result={'status':'FAILED_STATIC_PACKET_REVIEW','error':str(exc),'checks':checks,'new_native_processes':0,'canonical_acceptance':False}
    a.output.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
    raise
a.output.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2))
