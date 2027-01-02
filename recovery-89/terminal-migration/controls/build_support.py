#!/usr/bin/env python3
"""Finite source/version navigation support; no original research execution."""
from pathlib import Path
import base64
import collections
import hashlib
import json
import posixpath
import re
from build_routes import P, W, U, encode, pin, typed, compose_current

A = 'docs/audit/subject-preservation/original-c561-4ef1c00a/terminal-carry-native171-176'
GUIDE = U + '/source-packets-c561-4ef1c00a.md'
OUT = P/'support'
checks = 0


def need(ok,label):
    global checks
    checks += 1
    if not ok:raise ValueError(label)


def put(path,obj,raw=False):
    body=obj if raw else encode(obj)
    if isinstance(body,str):body=body.encode()
    f=OUT/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(body)
    return {'path':path,'tuple':{'mode':'100644','type':'blob','git_blob':pin(body)['git_blob'],'bytes':len(body)},'identity':pin(body)}


def link(source,target,label):
    return '['+label.replace('[','(').replace(']',')')+']('+posixpath.relpath(target,posixpath.dirname(source))+')'


def original_commits(routes,interval):
    all_records=json.loads((W/'tail624-review/semantic/COMMITS.json').read_bytes())
    need(all_records['interval']['base']==interval['left'] and all_records['interval']['target']==interval['right'],'Frozen original interval')
    selected={o['commit'] for r in routes for v in r['original_versions'] for o in v['occurrences']}
    records=[]
    for r in all_records['records']:
        if r['sha'] not in selected:continue
        raw=base64.b64decode(r['raw_base64'],validate=True)
        need(hashlib.sha1(b'commit '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==r['sha'] and len(raw)==r['native_bytes'],'Complete original native commit identity')
        headers=raw.split(b'\n\n',1)[0].splitlines()
        need(headers[0]==b'tree '+r['tree'].encode(),'Original tree')
        need([x[7:].decode() for x in headers if x.startswith(b'parent ')]==r['parents'],'Original ordered parents')
        records.append(r)
    need({r['sha'] for r in records}==selected,'Every occurrence has a complete original commit')
    return {'schema':'p196.tail624.terminal-original-commits.v1','interval':all_records['interval'],'records':records,'qualification':'Original complete raw author/committer headers and messages; no inferred attribution or reordered parent edges.'}


def contexts(routes):
    rows=[]
    for r in routes:
        if not r['original_filename_program_candidates'] and r['kind'] not in ('INACTIVE_ORIGINAL_LEAN','INACTIVE_IMPORTED_TYPE_AUDIT'):continue
        versions=[]
        for v in r['original_versions']:
            if not v['path'].lower().endswith(('.lean','.lean.txt','.js','.mjs','.cjs','.py','.sh')):continue
            snapshots=[{**o,'read_original_argv':['git','show',o['commit']+':'+v['path']],'repository':'taco-jpg/p196-algorithm','original_source_directory':posixpath.dirname(v['path']),'execution_cwd':None,'execution_argv':None} for o in v['occurrences']]
            versions.append({'version':v['version'],'original_path':v['path'],'tuple':v['tuple'],'snapshots':snapshots})
        q=r['source_qualification'];cap=r['cap_source_qualification']
        rows.append({'content_id':r['content_id'],'tuple':r['tuple'],'destination':r['destination'],'kind':r['kind'],'original_versions':versions,'imports':q['imports'] if q else cap['imports'] if cap else None,'private_name_bindings':q['private_name_bindings'] if q else None,'private_binding_scope':'EXPLICIT_INTAKE_LEXICAL_MAP' if q else 'ORIGINAL_BYTES_PRESERVED_NO_EXTRACTED_PRIVATE_NAME_MAP','execution_state':'NOT_EXECUTED_BY_THIS_PLACEMENT','current_executable_entrypoint':False,'boundary':'Only exact read-only original retrieval is specified. A source directory is not asserted as execution cwd. The historical controller/helper/accepted-object environment and original private module names must be supplied by a separately authorized exact replay; no arguments, native grant or network authority is invented.'})
    return {'schema':'p196.tail624.terminal-original-program-contexts.v1','rows':rows,'established_convention':'docs/reproduction/ARCHIVED_RESEARCH.md','original_programs_executed':0,'active_lean_modules_added':0}


def references(routes,current):
    blobs=collections.defaultdict(list);paths=collections.defaultdict(list);modules=collections.defaultdict(list)
    for path,t in current.items():blobs[t['git_blob']].append(path)
    for r in routes:
        blobs[r['tuple']['git_blob']].append(r['destination'])
        item={k:r[k] for k in ('content_id','tuple','destination')}
        item['original_version_ids']=[v['version'] for v in r['original_versions']]
        for path in r['original_path_spellings']:paths[path].append(item)
        q=r['source_qualification']
        if q and q['role']=='WRITTEN_SOURCE':
            name=q['name'].removesuffix('.lean')
            if name not in ('Proof','Audit','FullAppliedAudit'):modules['P196.'+name].append(item)
        cap=r['cap_source_qualification']
        if cap:modules['P196.'+cap['name'].removesuffix('.lean')].append(item)
    out=[]
    for r in routes:
        f=P/'bodies'/(r['tuple']['git_blob']+'.txt')
        if not f.exists():continue
        raw=f.read_bytes();need(pin(raw)['git_blob']==r['tuple']['git_blob'] and len(raw)==r['tuple']['bytes'],'Whole lexical-reference body')
        text=raw.decode();refs=[]
        for m in re.finditer(r'(?<![0-9a-f])[0-9a-f]{40}(?![0-9a-f])',text):
            choices=sorted(set(blobs.get(m.group(),[])))
            refs.append({'kind':'literal_git_identity','literal':m.group(),'byte_offset':len(text[:m.start()].encode()),'current_exact_blob_locations':choices,'resolution':'EXACT_BLOB_LOCATIONS' if choices else 'ORIGINAL_REFERENCE_NOT_LOCALLY_JOINED'})
        for m in re.finditer(r'(?<![\w/])(?:research|lean|docs|reproduction)/[A-Za-z0-9_./-]+',text):
            literal=m.group().rstrip('.');choices=paths.get(literal,[])
            refs.append({'kind':'literal_original_path','literal':literal,'byte_offset':len(text[:m.start()].encode()),'versioned_destination_candidates':choices,'resolution':'EXACT_PATH_VERSION_CANDIDATES' if choices else 'ORIGINAL_REFERENCE_NOT_LOCALLY_JOINED'})
        for m in re.finditer(r'^import\s+([^\r\n]+)',text,re.M):
            for module in m.group(1).split('--',1)[0].split():
                refs.append({'kind':'literal_import','literal':module,'byte_offset':len(text[:m.start()].encode()),'versioned_destination_candidates':modules.get(module,[]),'resolution':'CANDIDATES_ONLY_NOT_AN_EXECUTABLE_IMPORT_BINDING'})
        out.append({'content_id':r['content_id'],'source':pin(raw),'destination':r['destination'],'references':refs})
    # A repeated original citation keeps all occurrences, but its exact candidate
    # set is represented once. Expansion is checked against the complete earlier
    # representation before it is released.
    dictionary={};normalized=[]
    for row in out:
        refs=[]
        for original in row['references']:
            fields={k:original[k] for k in ('current_exact_blob_locations','versioned_destination_candidates') if k in original}
            identity=pin(encode(fields));key=identity['git_blob']
            if key in dictionary:need(dictionary[key]['fields']==fields,'Exact repeated candidate set')
            else:dictionary[key]={'identity':identity,'fields':fields}
            ref={k:v for k,v in original.items() if k not in fields}
            ref['candidate_set']=key
            expanded={k:v for k,v in ref.items() if k!='candidate_set'}
            expanded.update(dictionary[key]['fields'])
            need(expanded==original,'Lossless complete reference candidate expansion')
            refs.append(ref)
        normalized.append({**row,'references':refs})
    return {'schema':'p196.tail624.terminal-reference-correspondence.v2','rows':normalized,'candidate_sets':dictionary,'candidate_set_fields':'For every reference, replace candidate_set by every field of candidate_sets[key].fields. Each complete set is independently content-pinned. Every occurrence and its original byte offset remains explicit.','scope':'Exact lexical occurrences in retained complete bodies, not a fresh proof or whole-corpus reference audit. A name with several original versions retains all candidates; current import closure is not inferred.'}


def control_candidates(routes):
    rows=[]
    for r in routes:
        roles=[v for v in r['original_versions'] if re.search('manifest|selection',posixpath.basename(v['path']),re.I)]
        if roles:rows.append({'content_id':r['content_id'],'tuple':r['tuple'],'destination':r['destination'],'original_path_version_roles':roles,'admission_selected':False,'owner_cap_selected':False})
    return {'schema':'p196.tail624.terminal-control-role-candidates.v1','rows':rows,'scope':'Literal original-basename discovery only. Exact original owner/input/schema applicability and a separately selected current-origin domain remain required; no old75 or Exact200 expansion.'}


def original_status_join(routes,current):
    path=P/'ROOT_NATIVE171_176_REVIEW.json'
    if not path.exists():return None
    raw=path.read_bytes();need(pin(raw)=={'bytes':326659,'git_blob':'384c98e257b47e82f907260e93718dbc00b893cf','sha256':'362930315ebe824022171582314a1e39231ff0bf13b3f252e64e97e8c22279ab'},'Whole exact Root historical disposition reading')
    root=json.loads(raw)
    need(root['historical_totals']=={'accepted':35,'blocked':31,'exports':51,'strict_failed':11} and len(root['records'])==77,'Exact historical disposition partition')
    need(root['current_native_acceptance'] is False and root['native_execution']==0 and root['original_endpoint_requests']==0,'Qualified reused source reading')
    by_sha=collections.defaultdict(list)
    for name,t in current.items():by_sha[t['git_blob']].append({'path':name,'tuple':t,'kind':'EXACT_CURRENT_TYPED_LOCATION'})
    for r in routes:
        if r['placement']=='NEW_LITERAL_ORIGINAL':by_sha[r['tuple']['git_blob']].append({'path':r['destination'],'tuple':r['tuple'],'kind':'PROPOSED_LITERAL_ORIGINAL','content_id':r['content_id']})
    def join(original):
        if original is None:return None
        need(set(original)=={'blob','bytes','sha256'},'Exact original source pin shape')
        locations=[r for r in by_sha.get(original['blob'],[]) if r['tuple']['bytes']==original['bytes']]
        held=P/'bodies'/(original['blob']+'.txt')
        if held.exists():need(pin(held.read_bytes())=={'git_blob':original['blob'],'bytes':original['bytes'],'sha256':original['sha256']},'Whole retained source or audit correspondence')
        return {'original_identity':original,'exact_typed_locations':locations,'whole_body_retained_in_this_reading':held.exists(),'resolution':'EXACT_TYPED_LOCATION' if locations else 'ORIGINAL_PIN_RETAINED_NO_CURRENT_LOCATION_ASSERTED'}
    records=[]
    for number,r in enumerate(root['records']):
        need(r['attempt'] in range(171,177) and r['current_canonical_module_or_replay_credit'] is False,'Separate historical attempt scope')
        common={'attempt','classification','current_canonical_module_or_replay_credit','evidence','key','module','original_result','original_stage_receipts','source'}
        if r['classification']=='HISTORICAL_EXACT_SOURCE_THREE_STAGE_PASS_CONDITIONAL_TYPE':
            need(set(r)==common|{'P196_resolved','axioms','original_imported_audit','original_status','public_exports','scope','source_execution_history'} and r['P196_resolved'] is False,'Exact historical accepted-record shape')
        else:
            need(r['classification'] in ('FAILED_STRICT','BLOCKED_MISSING_ACCEPTED_PARENT') and set(r)==common|{'qualification'},'Exact failed-or-blocked record shape')
        audit=r.get('original_imported_audit')
        conditional={k:r[k] for k in ('P196_resolved','original_status','public_exports','axioms','scope','qualification') if k in r}
        records.append({'root_record_index':number,'attempt':r['attempt'],'key':r['key'],'module':r['module'],'classification':r['classification'],'source':join(r['source']),'original_imported_audit_field_present':'original_imported_audit' in r,'imported_audit':join(audit['source']) if audit else None,'literal_disposition_fields':conditional,'complete_stage_and_attempt_record':{'path':A+'/source-readings/ROOT_NATIVE171_176_REVIEW.json','record_index':number},'current_native_credit':False})
    return {'schema':'p196.tail624.terminal-original-source-status-join.v1','root_review':pin(raw),'historical_totals':root['historical_totals'],'batches':root['batches'],'interpretation':root['interpretation'],'records':records,'qualification':'Every exact attempt/source is retained independently. A typed current location preserves the original body and does not admit its historical owner profile, private module name, compiled object or current kernel replay. Missing external locations remain explicit; no original endpoint was reopened.'}


def build():
    document=json.loads((P/'ROUTES.json').read_bytes());routes=document['routes'];current,base=compose_current()
    need(base==document['base_composition'],'Literal complete base composition')
    commits=original_commits(routes,document['interval']);programs=contexts(routes);refs=references(routes,current);roles=control_candidates(routes);status_join=original_status_join(routes,current)
    files=[];witnesses={};pending=[]
    for name in ['INTAKE_SOURCE_QUALIFICATION.json','EXACT_INTERFACES.json','ROOT_NATIVE171_176_REVIEW.json','CAP_SOURCE_REVIEW.json','CAP_EXACT_INTERFACES.json']:
        f=P/name
        if not f.exists():pending.append(name);continue
        body=f.read_bytes();witnesses[name]={'identity':pin(body),'path':A+'/source-readings/'+name};files.append(put(witnesses[name]['path'],body,True))
    need(not pending,'All selected independent source and historical qualifications supplied')
    status={'schema':'p196.tail624.terminal-original-status.v1','status':'EXACT_ROOT_REVIEW_RETAINED','original_status_selector':pin((P/'STATUS_SELECTOR.json').read_bytes()),'original_preparation_scope_witnesses':pin((P/'SCOPE_WITNESSES.json').read_bytes()),'root_terminal_review':witnesses.get('ROOT_NATIVE171_176_REVIEW.json'),'root_cap_scope_review':witnesses['CAP_SOURCE_REVIEW.json'],'qualification':'A source preparation, public claim, imported audit and original terminal result are different records. Historical observations do not grant current canonical source/object acceptance. Exact Root terminal source/type/axiom dispositions are retained separately from author preparation records.','current_native_credit':False}
    for name,obj in [('COMMITS.json',commits),('PROGRAM_CONTEXTS.json',programs),('REFERENCES.json',refs),('CONTROL_ROLE_CANDIDATES.json',roles),('ORIGINAL_STATUS.json',status)]:files.append(put(A+'/'+name,obj))
    if status_join:files.append(put(A+'/ORIGINAL_SOURCE_STATUS_JOIN.json',status_join))
    catalogs=[]
    for start in range(0,len(routes),160):
        record=put(A+'/catalog/contents-'+str(start//160).zfill(3)+'.json',{'schema':'p196.tail624.terminal-catalog-part.v1','start':start,'rows':routes[start:start+160]})
        files.append(record);catalogs.append({**record,'start':start,'rows':len(routes[start:start+160])})
    origin={'schema':'p196.tail624.terminal-current-origin-composition-input.v1','base_composition':base,'interval':document['interval'],'complete_catalog_parts':catalogs,'required_fields':['content_id','tuple','destination','placement','original_versions','original_path_spellings','all_current_aliases'],'selection':None,'rule':'Consume every complete ordered catalog part; preserve all original path/version/occurrence rows, including intermediate-only content and copied contexts. This is an input to later finite request composition, not current-origin acceptance or an aggregate owner selection.'}
    files.append(put(A+'/ORIGIN_REQUEST_EXTENSION.json',origin))
    family_rows=collections.defaultdict(list)
    for r in routes:family_rows[r['family']].append(r)
    guide=['# Original first-hit refinements and Native171–176 history','',f'This package preserves {document["counts"]["new_original_contents"]:,} previously absent original typed contents and reuses {document["counts"]["exact_existing_alias_contents"]} existing exact aliases from the frozen `{document["interval"]["left"]}` through `{document["interval"]["right"]}` interval. All original byte identities, imports, source versions and author/committer headers remain literal.','',
           'The selected-exit statements preserve the original FirstHit segment, actual growing history, selected time and same witness. The original-time buffer obstructions retain their separate absolute-time and carry hypotheses. Source-only center and all-width claims remain conditional or explicitly relaxed local graph statements; they do not establish actual reachability or a complete actual196 result.','',
           link(GUIDE,A+'/INDEX.json','The complete typed catalog')+' joins every original occurrence to its preserved body. '+link(GUIDE,A+'/COMMITS.json','The complete original commit objects')+' retain chronology and attribution. Earlier proof failures or unentered candidates never inherit a later source identity\'s result.','',
           '## Source-version distinctions','',
           'The FiveNext pair contains a genuine public-conclusion and import change: the later selected source retains the next-value 14 arm and its reverse-carry condition. Other selected repeated-source pairs retain literal public headers, while their proof edits and original outcomes remain separate. Identically named imported-type audits are kept as audits, not presented as source revisions.','',
           link(GUIDE,A+'/source-readings/INTAKE_SOURCE_QUALIFICATION.json','The bounded source-family table')+' records exact reading coverage. Complete bytes and lexical declarations were authenticated for all 66 selected Intake bodies; complete proof-body reading is claimed only where explicitly marked. No original program or Lean source was executed by this placement.','',
           link(GUIDE,A+'/source-readings/CAP_SOURCE_REVIEW.json','The separate thirteen-source CapActual qualification')+' retains six exact versions with historical conditional three-stage passes, three strict failures, one blocked-only version, and three versions without a matching disposition in the selected Native171–176 scope. The SeventeenNineNonhigh wrapper is a genuine public addition whose exact Native176 build failed; its private-only draft stays separate. Both Twelve bodies retain the same public predicate and headers; their change is inside the public theorem proof. Earlier blocked histories remain attached to their exact source even when that source later passed.','',
           '## Original verification scope','',
           link(GUIDE,A+'/ORIGINAL_STATUS.json','The original status record')+' separates original preparation, source compile, imported-type and axiom outcomes from any current native acceptance. Native cohort numbers are historical identifiers. Source-only successor and center candidates retain their explicit uncompiled/zero-entry qualifications.','',
           '## Mathematical and evidence families','',
           '| Family | Typed contents | Guide |','| --- | ---: | --- |']
    for family,contents in sorted(family_rows.items()):
        child=U+'/'+family+'/history-c561-4ef1c00a.md'
        lines=['# '+family.replace('/',' / '),'',link(child,GUIDE,'Batch scope and exact status')+' · '+link(child,A+'/INDEX.json','Complete version provenance'),'']
        qrows=[r for r in contents if r['source_qualification']]
        caprows=[r for r in contents if r['cap_source_qualification']]
        if qrows or caprows:
            lines+=['## Qualified original claims','']
            for r in qrows:
                q=r['source_qualification'];lines+=['- '+link(child,r['destination'],r['tuple']['git_blob'][:12])+': '+q['qualified_original_claim']+' '+q['necessary_limit']]
            for r in caprows:
                q=r['cap_source_qualification'];attempts='; '.join('Native'+str(d['attempt'])+': '+d['classification'] for d in q['historical_dispositions']) or 'No matching disposition in the selected Native171–176 scope.'
                lines+=['- '+link(child,r['destination'],r['tuple']['git_blob'][:12])+': '+q['mathematical_scope']+' Exact historical scope: '+attempts+' No current module replay or whole-problem acceptance follows.']
            lines.append('')
        elif family.startswith('verification-history/'):
            lines+=['These are exact original control, metadata, provider, transport and outcome records. File names such as current, accepted or latest retain their historical meanings and do not select a current owner profile or native result. Opaque payloads are preserved by whole typed identity; their contents are not represented as a fresh proof review.','']
        else:
            lines+=['The separate exact source reading is retained with the batch. The inactive original body and its historical invocation/repair status remain distinct from current source verification.','']
        lines+=['## Original contents','','| Original spelling | Preserved body | Whole identity |','| --- | --- | --- |']
        for r in contents:
            label=posixpath.basename(r['selected_context']['original_path']).replace('|','\\|')
            lines+=['| '+label+' | '+link(child,r['destination'],posixpath.basename(r['destination']))+' | '+r['tuple']['git_blob']+' / '+str(r['tuple']['bytes'])+' B |']
        lines+=['','## Reproduction boundary','',
                link(child,A+'/PROGRAM_CONTEXTS.json','Exact original contexts')+' supply read-only snapshot retrieval vectors and original source directories. Execution cwd and arguments are not inferred. Historical Lean imports and private module identities remain unchanged; audit examples and saved native objects are not standalone current programs. No mathematical program was executed here.','']
        files.append(put(child,'\n'.join(lines),True));guide+=['| '+family+' | '+str(len(contents))+' | '+link(GUIDE,child,'Read this family')+' |']
    guide+=['','## References and current obligations','',
            link(GUIDE,A+'/REFERENCES.json','The reference correspondence')+' retains exact original Git citations, path/version candidates and import spellings. Candidate name matches do not supply an executable import binding. Use '+link(GUIDE,'docs/reproduction/ARCHIVED_RESEARCH.md','the established detached-snapshot convention')+' only with the exact original environment and separately authorized execution.','',
            link(GUIDE,A+'/CONTROL_ROLE_CANDIDATES.json','Manifest and selection candidates')+' remain unselected. Current maintained admission requires exact owner/input/schema predicates. The later finite current-origin request must cover every newly placed original and all original occurrences. The old75 and Exact200 domains remain unchanged.','',
            'Current mathematical obligations remain in '+link(GUIDE,'docs/OPEN_PROBLEMS.md','the authoritative backlog')+'.','']
    if status_join:
        guide+=['## Exact historical dispositions','',link(GUIDE,A+'/ORIGINAL_SOURCE_STATUS_JOIN.json','The complete source and attempt join')+' retains 77 original dispositions: 35 exact-source records with recorded three-stage passes and 51 public exports, 11 strict compilation failures, and 31 blocked entries with no native stage. These are conditional original-history types. The k23-to-k21 restriction applies only to the specified sixteen/thirteen/seven history branch; the global first-hit problem remains open. A failed or blocked body never inherits a later identity\'s outcome.','']
    files.append(put(GUIDE,'\n'.join(guide),True))
    index={'schema':'p196.tail624.terminal-preservation-index.v1','status':document['status'],'base_composition':base,'interval':document['interval'],'counts':document['counts'],'catalog_parts':catalogs,'source_readings':witnesses,'pending_readings':pending,'original_commits':{'path':A+'/COMMITS.json','records':len(commits['records'])},'program_contexts':{'path':A+'/PROGRAM_CONTEXTS.json','rows':len(programs['rows']),'executed':0},'references':{'path':A+'/REFERENCES.json','whole_retained_bodies':len(refs['rows'])},'control_candidates':{'path':A+'/CONTROL_ROLE_CANDIDATES.json','rows':len(roles['rows']),'selected':0},'finite_origin_composition_input':A+'/ORIGIN_REQUEST_EXTENSION.json','current_native_or_owner_grant':False,'later_main_coverage':False}
    files.append(put(A+'/INDEX.json',index))
    before=(P/'README_BEFORE.md').read_bytes();need(pin(before)['git_blob']=='b1a0824746958f16e5154ca43e1af28cc7cf3e10','Literal maintained README preimage')
    append=('\n## Later original source and verification history\n\n'+link(U+'/README.md',GUIDE,'The frozen c561 to 4ef1c00a continuation')+' preserves the later selected-exit refinements, original-time buffers, source-only center diagnostics and Native171–176 records. Exact source versions and original outcomes remain distinct; relaxed local feasibility does not imply actual reachability. The linked catalog retains every original occurrence and the separate current-origin/admission obligations.\n').encode()
    after=before+append;need(after[:-len(append)]==before,'Whole append inverse')
    files.append(put(U+'/README.md',after,True))
    pair={'schema':'p196.tail624.terminal-guide-append-pair.v1','path':U+'/README.md','before':pin(before),'after':pin(after),'before_utf8':before.decode(),'after_utf8':after.decode(),'append_utf8':append.decode(),'complete_forward_and_inverse':True}
    (P/'GUIDE_PAIR.json').write_bytes(encode(pair))
    need(len({r['path'] for r in files})==len(files),'Unique support paths')
    for r in files:
        if r['path']==U+'/README.md':need(current[r['path']]['git_blob']==pair['before']['git_blob'],'Current exact README preimage')
        else:need(r['path'] not in current,'Support path exact absence')
    (P/'SUPPORT_FILES.json').write_bytes(encode({'schema':'p196.tail624.terminal-support-files.v1','files':files}))
    result={'schema':'p196.tail624.terminal-support-result.v1','conditions':checks,'support_files':len(files),'support_bytes':sum(x['identity']['bytes'] for x in files),'family_guides':len(family_rows),'original_native_commit_records':len(commits['records']),'program_and_inactive_lean_contexts':len(programs['rows']),'reference_bodies':len(refs['rows']),'control_candidate_bodies':len(roles['rows']),'control_candidate_roles':sum(len(r['original_path_version_roles']) for r in roles['rows']),'pending_readings':pending,'README_append_bytes':len(append),'original_programs_executed':0,'current_native_credit':False}
    (P/'SUPPORT_RESULT.json').write_bytes(encode(result));print(json.dumps(result,indent=2))


if __name__=='__main__':build()
