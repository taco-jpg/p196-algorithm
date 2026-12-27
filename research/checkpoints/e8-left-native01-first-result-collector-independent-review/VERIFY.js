// Pure static verification of immutable collector controls / source metadata. No publisher, compiler, original, opaque, runtime or ref action.
(function verify(I,H,G){
const checks=[],pin=t=>G.textPin(t),canon=x=>JSON.stringify(H.canon(x)),C=(name,v,detail={})=>{checks.push({check:name,result:v?"PASS":"FAIL",detail});if(!v)throw Error(name);},E=(name,a,b)=>C(name,canon(a)===canon(b));
const B=sha=>{if(typeof I.bodies[sha]!=="string")throw Error("missing ordinary input "+sha);return I.bodies[sha];};
const R=role=>B(I.roles[role]),J=role=>JSON.parse(R(role)),clean=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
for(const x of I.inputs){const t=B(x.git_blob);E("complete ordinary input "+x.role,pin(t),clean(x));}
const p=J("packet"),h=J("handoff"),m=J("manifest"),cu=J("custody"),api=J("api"),iv=J("inverse"),contract=J("contract"),base=J("baseline_authority"),scope=J("scope"),terminal=J("lfc_Terminal"),baseTerminal=J("lfc_Base_terminal"),basePub=J("lfc_Base_publication"),dep=J("lfc_Dependencies"),inputMap=J("pcn_input_map"),frozen=J("lfc_FrozenPlan"),descriptor=J("lfc_SourceDescriptor"),admission=J("lfc_SourceAdmission"),nativePacket=J("lfc_ProducerPacket"),fresh=J("fresh_bindings");
const src=R("publisher"),old=R("baseline_publisher"),wf=R("workflow"),oldwf=R("baseline_workflow");
E("current publisher pin",pin(src),clean(p.current_publisher));E("current workflow pin",pin(wf),clean(p.current_workflow));
E("baseline publisher pin",pin(old),clean(base.publisher));E("baseline workflow pin",pin(oldwf),clean(base.workflow));
E("selected candidate identity",h.selected_candidate,{commit:"5b01d26a3201507008eb2230f238f98e4127950f",tree:"d0d1b98d942834cdc932ae09e902854f8363b275",sole_parent:"2d3b98bc48acafc29158359cc2213cf7c2304553"});
E("exact fixed parent",p.fixed_parent,{commit:h.selected_candidate.sole_parent,tree:"339c4133034106dc4b39b38be01d97a051ae1968"});
E("packet contract identities",[contract.identity.cp,contract.identity.ci,contract.identity.branch,contract.identity.wf,contract.identity.parent,contract.identity.parent_tree,contract.identity.output_prefix],[p.checkpoint,p.control_dir,p.proposed_branch,p.workflow_path,p.fixed_parent.commit,p.fixed_parent.tree,p.output_prefix]);
function indexes(s,t){const out=[];for(let p=0;(p=s.indexOf(t,p))>=0;p+=t.length)out.push(p);return out;}
function transform(label,before,after,desc,groups,regions){
 E(label+" exact before",pin(before),clean(desc.before));E(label+" exact after",pin(after),clean(desc.after));C(label+" exact groups",desc.groups.length===groups);C(label+" exact regions",desc.groups.reduce((n,x)=>n+x.count,0)===regions&&desc.regions===regions);
 let t=before;
 for(const g of desc.groups){
  E(label+" "+g.name+" stage-before",pin(t),clean(g.stage_before));
  E(label+" "+g.name+" exact original offsets",indexes(t,g.before),g.before_utf16);
  C(label+" "+g.name+" exact replacement count",indexes(t,g.before).length===g.count&&g.count>0);
  t=t.split(g.before).join(g.after);
  E(label+" "+g.name+" stage-after",pin(t),clean(g.stage_after));
  E(label+" "+g.name+" exact new offsets",indexes(t,g.after),g.after_utf16);
 }
 E(label+" complete forward",t,after);
 for(const g of [...desc.groups].reverse()){
  E(label+" reverse "+g.name+" stage-after",pin(t),clean(g.stage_after));
  C(label+" reverse "+g.name+" count",indexes(t,g.after).length===g.count);
  t=t.split(g.after).join(g.before);
  E(label+" reverse "+g.name+" stage-before",pin(t),clean(g.stage_before));
 }
 E(label+" complete inverse",t,before);
}
transform("publisher",old,src,iv.publisher,12,14);transform("workflow",oldwf,wf,iv.workflow,5,14);
E("allowed publisher identity groups",iv.publisher.groups.map(x=>x.name),["description","collector-subject","producer-run","producer-job","producer-head","receipt-original","data-original","output-prefix","producer-terminal-conclusion","producer-branch","producer-workflow","producer-job-conclusion"]);
E("allowed workflow identity groups",iv.workflow.groups.map(x=>x.name),["workflow-name","control-directory","collector-subject","publisher-byte-count","publisher-sha256"]);
C("only two exact producer conclusion changes",iv.publisher.groups.filter(x=>x.name.endsWith("conclusion")).length===2);
E("unchanged generic/limit semantic declaration",[iv.generic_behavior_changed,iv.limits_changed,iv.complete_archive_body_changed,iv.semantic_result_admission],[false,false,false,false]);
function defs(t){
 const starts=[...t.matchAll(/^(class|def) ([A-Za-z0-9_]+)[(:]/gm)],tail=t.indexOf('if __name__ == "__main__":');
 return starts.map((x,i)=>{const end=i+1<starts.length?starts[i+1].index:tail;const text=t.slice(x.index,end);return{name:x[2],kind:x[1],start_utf16:x.index,end_utf16:end,start_line:t.slice(0,x.index).split("\n").length,end_line:t.slice(0,end).split("\n").length,text,pin:pin(text)};});
}
const ds=defs(src),bs=defs(old);C("all nine top declarations",ds.length===9&&api.declarations.length===9);
for(let i=0;i<ds.length;i++){
 E("complete current API declaration "+ds[i].name,api.declarations[i].current,ds[i]);E("complete baseline API declaration "+bs[i].name,api.declarations[i].baseline,bs[i]);
 E("unchanged signature "+ds[i].name,ds[i].text.split("\n")[0],bs[i].text.split("\n")[0]);
 if(ds[i].name!=="main"){E("whole generic declaration "+ds[i].name,ds[i].text,bs[i].text);C("API generic unchanged "+ds[i].name,api.declarations[i].unchanged===true);}
 else{let undo=ds[i].text;for(const g of [...iv.publisher.groups].reverse())undo=undo.split(g.after).join(g.before);E("complete main body inverse",undo,bs[i].text);C("API main exact changed",api.declarations[i].unchanged===false);}
}
E("generic names",ds.filter(x=>x.name!=="main").map(x=>x.name),["NoRedirect","sha","git_blob","save","stop","request","upload_blob","download"]);
function exactSpan(label,body,s){E(label+" slice",body.slice(s.start_utf16,s.end_utf16),s.text);E(label+" full pin",pin(s.text),clean(s.pin));C(label+" start line",body.slice(0,s.start_utf16).split("\n").length===s.start_line);C(label+" end line",body.slice(0,s.end_utf16).split("\n").length===s.end_line);}
for(const n of api.nested_functions){exactSpan("nested current "+n.name,src,n.current);exactSpan("nested baseline "+n.name,old,n.baseline);E("whole nested unchanged "+n.name,n.current.text,n.baseline.text);C("nested flag "+n.name,n.unchanged===true);}
E("nested inventory",api.nested_functions.map(x=>x.name),["flush","add"]);
for(const [name,z]of [["archive",api.archive_loop],["entrypoint",api.entrypoint]]){exactSpan(name+" current",src,z.current);exactSpan(name+" baseline",old,z.baseline);E(name+" whole unchanged",z.current.text,z.baseline.text);C(name+" unchanged flag",z.unchanged===true);}
C("archive complete start/end",api.archive_loop.current.start_utf16===src.indexOf("        for aid in sorted(EXPECTED):")&&api.archive_loop.current.end_utf16===src.indexOf("        flush()\n        STATE.update(status="));
E("contract source",clean(contract.current_publisher),pin(src));E("contract workflow",clean(contract.current_workflow),pin(wf));E("API producer",api.current_producer,p.producer);E("contract producer",contract.producer,p.producer);
const producer=p.producer,run=terminal.run,job=terminal.jobs.jobs[0];
E("exact current producer tuple",[producer.run,producer.job,producer.head,producer.attempt,producer.status,producer.conclusion],[52183335851,161365721351,"c3798ff60d4fefb362d00fda4e67fc531260043b",1,"completed","failure"]);
E("saved original run metadata",[run.id,run.head_sha,run.head_branch,run.path,run.run_attempt,run.status,run.conclusion],[producer.run,producer.head,producer.branch,producer.workflow,1,"completed","failure"]);
C("saved sole original job",terminal.jobs.jobs.length===1&&job.id===producer.job&&job.conclusion==="failure");
const runtimeExpected=[...src.matchAll(/^    (\d+): \((\d+), "([0-9a-f]{64})", "(original_upload_receipt|original_output)"\),$/gm)].map(x=>({id:Number(x[1]),bytes:Number(x[2]),sha256:x[3],label:x[4]}));
E("two exact runtime artifact tuples",runtimeExpected,p.selected_originals.map(x=>({id:x.id,bytes:x.bytes,sha256:x.sha256,label:x.label})));
E("exact selected original order",p.download_order,[18005273989,18006780921]);
E("generic sorted order matches",runtimeExpected.map(x=>x.id).sort((a,b)=>a-b),p.download_order);
E("contract artifact selection",contract.selected_originals,p.selected_originals);E("API artifact selection",api.selected_originals,p.selected_originals);
for(const x of p.selected_originals){const t=terminal.artifacts.artifacts.find(y=>y.id===x.id);C("saved original artifact exists "+x.id,!!t);E("saved original exact tuple "+x.id,[t.name,t.size_in_bytes,t.digest,t.workflow_run.id,t.workflow_run.head_sha],[x.name,x.bytes,"sha256:"+x.sha256,producer.run,producer.head]);C("originals root-reserved "+x.id,x.state==="UNREQUESTED_ROOT_RESERVED");}
const authority=J("current-root-consumption-authority");E("current consumption producer",authority.producer,producer);E("current original selection",authority.selected_originals,p.selected_originals);
C("own log permanently consumed",p.original_job_log.state==="CONSUMED_FOREVER"&&p.original_job_log.never_request===true&&authority.original_job_log.state==="CONSUMED_FOREVER");
C("no log acquisition route in publisher",!src.includes('"/logs"')&&!src.includes("/logs?"));
C("source actuals unknown until collection",p.mathematical_status.current_original_master===null&&p.mathematical_status.accepted_prefix===null&&contract.unknown_native_master===null&&contract.unknown_accepted_prefix===null&&contract.output_tree===null);
C("unknown expanded layout preserved",p.archive_layout.expanded_bytes===null&&p.archive_layout.member_count===null&&!p.archive_layout.predicted_layout);
E("exact fixed source literals",[
src.match(/^BRANCH = "([^"]+)"$/m)?.[1],src.match(/^WORKFLOW = "([^"]+)"$/m)?.[1],src.match(/^ORIGINAL_RUN = (\d+)$/m)?.[1],src.match(/^ORIGINAL_JOB = (\d+)$/m)?.[1],src.match(/^ORIGINAL_HEAD = "([^"]+)"$/m)?.[1],src.match(/^PREFIX = "([^"]+)"$/m)?.[1]
],[p.proposed_branch,p.workflow_path,String(producer.run),String(producer.job),producer.head,p.output_prefix]);
const guardClauses=[
'if not __debug__: raise RuntimeError("Python optimization is forbidden")',
'assert os.environ["GITHUB_REPOSITORY"] == REPO',
'assert os.environ["GITHUB_REF_NAME"] == BRANCH',
'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
'assert os.environ["GITHUB_EVENT_NAME"] == "push"',
'assert os.environ["GITHUB_JOB"] == "preserve"',
'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
'assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]',
'assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1',
'assert original["status"] == "completed" and original["conclusion"] == "failure"',
'assert original["head_branch"] == "'+producer.branch+'"',
'assert original["path"] == "'+producer.workflow+'"',
'assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB',
'assert jobs["jobs"][0]["conclusion"] == "failure"',
'assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]',
'assert a["digest"] == "sha256:" + digest',
'assert a["workflow_run"]["id"] == ORIGINAL_RUN',
'assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD',
'assert len(data) == size and sha(data) == digest',
'assert path in ("/git/blobs", "/git/trees")',
'assert method == "GET" and body is None',
'assert path.startswith(("/actions/", "/git/commits/"))',
'assert path.startswith(PREFIX + "/") and path not in seen_paths',
'assert not out.exists()',
'STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"'
];for(const x of guardClauses)C("exact active predicate "+x,src.includes(x));
const caps=[
'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})',
'resource.setrlimit(resource.RLIMIT_CORE, (0, 0))',
'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
'signal.setitimer(signal.ITIMER_REAL, 1200)',
'assert 0 < len(infos) <= 10000',
'assert sum(i.file_size for i in infos) <= MAX_EXPANDED',
'assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER',
'assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1',
'assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts',
'assert rel.parts and rel.as_posix() == name.rstrip("/")',
'if pending_bytes >= 1000000 or len(pending) >= 150: flush()',
'assert len(data) <= 8 * 1024**2'
];for(const x of caps){C("unchanged live cap/path guard "+x,src.includes(x)&&old.includes(x));}
E("all declared limits unchanged",p.limits,{cpu_affinity:1,address_space_bytes:1073741824,cpu_seconds:600,internal_wall_seconds:1200,external_wall_seconds:1260,external_kill_after_seconds:30,job_minutes:30,part_bytes:4194304,expanded_bytes:536870912,regular_member_bytes:67108864,member_count:10000,metadata_response_bytes:8388608,network_timeout_seconds:45});E("contract exact limits",contract.limits,p.limits);
C("raw archive flush precedes ZIP parse",src.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<src.indexOf("with zipfile.ZipFile"));
C("directory flushed before size guard",src.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<src.indexOf('assert 0 < len(infos) <= 10000'));
C("complete original byte slicing / no recompression",src.includes('for i, offset in enumerate(range(0, len(data), PART)):')&&src.includes('"recompression": False')&&!src.includes("ZIP_DEFLATED")&&!src.includes("writestr("));
C("all regular original member bytes retained",src.includes("raw = z.read(info)")&&src.includes("assert len(raw) == info.file_size")&&src.includes('add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,'));
C("no runtime proof/intake/commit/ref mutation",!src.includes("subprocess")&&!src.includes('request("/git/commits", "POST"')&&!src.includes('request("/git/refs'));
const sparse=wf.split("          sparse-checkout: |\n")[1]?.split("          sparse-checkout-cone-mode:")[0].trim().split("\n").map(s=>s.trim().replace(/^\//,""));
E("only required runtime checkout",sparse,p.runtime_checkout_paths);E("exact runtime publisher path",sparse,[p.control_dir+"/publish_original_artifacts.py"]);
C("workflow pins current source bytes",wf.includes("p.stat().st_size == "+pin(src).bytes));
C("workflow pins current source digest",wf.includes("hashlib.sha256(p.read_bytes()).hexdigest() == '"+pin(src).sha256+"'"));
C("workflow complete syntax/file guards unchanged",wf.includes("ast.parse(p.read_text(encoding='utf-8'))")&&wf.includes("assert p.is_file() and not p.is_symlink()"));
C("workflow source command bound",wf.includes("1260s python3 "+p.control_dir+"/publish_original_artifacts.py"));
for(const x of ["timeout --signal=TERM --kill-after=30s 1260s","timeout-minutes: 30","persist-credentials: false","fetch-depth: 1","sparse-checkout-cone-mode: false","cancel-in-progress: false","PYTHONOPTIMIZE: '0'","LEAN_NUM_THREADS: '1'","if-no-files-found: error","retention-days: 90","if: always()","test \"$PUBLISH_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success","assert r['status']=='IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF'","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"])C("unchanged workflow active guard "+x,wf.includes(x)&&oldwf.includes(x));
E("workflow action revisions unchanged",[...wf.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]),[...oldwf.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]));
E("baseline executed tuple",[base.head,base.tree,base.run,base.job,base.attempt,base.conclusion],["be502aea54e89d4b0b70a0c33fffec002f341beb","df4eea31755340a48fc3eb877b71501d4e101944",52179098554,161352021990,1,"success"]);
E("baseline saved actual run",[baseTerminal.run.id,baseTerminal.run.head_sha,baseTerminal.run.conclusion],[base.run,base.head,"success"]);
C("baseline sole successful job",baseTerminal.jobs.jobs.length===1&&baseTerminal.jobs.jobs[0].id===base.job&&baseTerminal.jobs.jobs[0].conclusion==="success");
E("baseline full publication actual execution",[basePub.publisher_commit,basePub.publisher_run,basePub.status],[base.head,base.run,"IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"]);
C("baseline complete preserved result count",basePub.files.length===1956);
E("prepared exact actual input",scope.actual_input,dep.input);C("actual input623",Object.keys(inputMap).length===623&&dep.input.pairs===623);
C("exact100 complete required records",Object.keys(dep.records).length===100&&dep.count===100&&dep.original_record_count===100&&dep.accepted_crop_count===0&&dep.preserved_accepted_crop_count===1);
for(const [name,r]of Object.entries(dep.records)){
 E("complete required record matches actualCrop623 "+name,r,inputMap[name]);
 for(const im of r.imports)C("required supplier import closure "+name+" -> "+im,im==="Std"||im==="Lean.PrivateName"||Object.hasOwn(dep.records,im));
}
E("input map digest bound",pin(R("pcn_input_map")).sha256,dep.input.modules_sha256);
E("historical source order",scope.target_order,p.exact_original_cohort.modules);
E("frozen source order",frozen.target_order,scope.target_order);
E("descriptor source order",descriptor.target_order,scope.target_order);
E("endpoint counts",scope.endpoint_counts,[5,3,3]);
E("source descriptor endpoint counts",descriptor.scope.endpoint_counts,[5,3,3]);
const alltypes=[];
for(const row of scope.source_rows){
 const source=B(row.source.git_blob),fr=frozen.modules[row.module],sd=descriptor.targets.find(x=>x.module===row.module);
 E("full failed producer source pin "+row.module,pin(source),clean(row.source));
 E("frozen source digest/bytes "+row.module,[fr.sha256,fr.bytes],[row.source.sha256,row.source.bytes]);
 E("descriptor source digest/bytes "+row.module,[sd.sha256,sd.bytes],[row.source.sha256,row.source.bytes]);
 E("frozen complete target record "+row.module,Object.fromEntries(Object.keys(fr).map(k=>[k,sd[k]])),fr);
 E("source row imports "+row.module,[...source.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),row.imports);
 E("source row options "+row.module,[...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),row.options);
 E("source row endpoints "+row.module,row.endpoints,fr.endpoints);
 const publics=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 E("complete source public declaration names "+row.module,publics,row.public_types.map(x=>x.name));
 for(const t of row.public_types){
  C("complete exact public header present "+t.endpoint,source.includes(t.source_header+" := by"));
  E("source statement identical "+t.endpoint,t.statement,t.source_header);
  E("public statement full pin "+t.endpoint,pin(t.statement),clean(t.statement_pin));
  alltypes.push(t);
 }
 E("per-target100 supplier names "+row.module,[...dep.per_target[row.module].names].sort(),Object.keys(dep.records).sort());
}
C("eleven complete public records",alltypes.length===11);
E("scope flattened exact types",alltypes,scope.public_types);
E("actual-source admission module-qualified exact types",scope.source_rows.flatMap(row=>row.public_types.map(t=>({module:row.module,...t}))),admission.scope.public_types);
E("source identity pins retain failed historicalSeam",scope.source_rows.map(r=>r.source.git_blob),["462427e9b1f1f8bb34810521ed97169e464eb67e","6d7013b8343eac9031278589d226d13a26895120","9ceeae862f59d13a8aea80efc489b30e59c794f4"]);
C("no normalizedSeam replacement in collection source",!scope.source_rows.some(r=>r.source.git_blob==="04b80472fd8a95540750b402ee73b41d583caea2"));
E("prepared required-record pin",clean(p.complete_required_records),pin(R("lfc_Dependencies")));
E("prepared source admission pin",clean(p.source_root_admission),pin(R("lfc_SourceAdmission")));
C("scope requires no failed235 or optional companion",p.exact_original_cohort.no_failed235_dependency===true&&p.exact_original_cohort.no_companion_target===true&&p.exact_original_cohort.no_input_union===true);
C("historical uncompiled flags explicitly qualified",p.qualifiers.some(x=>x.includes("Historical source-only labels"))&&scope.qualification.includes("Historical source-only labels")&&scope.accepted_prefix===null);
C("no semantic acceptance in collector",p.mathematical_status.collector_has_semantic_admission===false&&p.mathematical_status.new_accepted_modules===0&&p.mathematical_status.new_accepted_endpoints===0&&cu.semantic_admission===null);
E("native producer workflow pin",clean(nativePacket.selected_controls.workflow),pin(R("lfc_ProducerWorkflow")));
E("native producer current scope order",nativePacket.source_rows.map(x=>x.module),scope.target_order);
const qual=J("checker-only-history");C("historical checker failure retained",qual.initial_fail===1&&qual.current_fail===0&&qual.publisher_changes===0&&qual.workflow_changes===0&&qual.source_changes===0);
E("full43 author payload count",m.primary.length,43);
E("full manifest byte total",m.primary.reduce((n,x)=>n+x.pin.bytes,0),7136645);
for(const x of m.primary){C("no opaque author payload "+x.path,x.opaque===false);E("full author payload identity "+x.path,pin(B(x.pin.git_blob)),clean(x.pin));const e=fresh.full_author_closure_bindings.leaves[x.path];C("actual detached author path "+x.path,e?.sha===x.pin.git_blob&&e.mode==="100644"&&e.type==="blob");}
const commits=fresh.commits;E("fresh candidate sole parent",commits.candidate.parents.map(x=>x.sha),[p.fixed_parent.commit]);E("fresh candidate tree",commits.candidate.tree.sha,h.selected_candidate.tree);E("fresh fixed parent tree",commits.parent.tree.sha,p.fixed_parent.tree);
E("fresh executed baseline tree",commits.baseline.tree.sha,base.tree);E("fresh producer tree",commits.producer.tree.sha,p.producer.tree);
E("fresh author closure parent",commits.author_closure.parents.map(x=>x.sha),[h.selected_candidate.commit]);E("fresh author closure tree",commits.author_closure.tree.sha,h.detached_evidence_child.tree);
function canonicalNodes(label,bindings){
 for(const [path,node]of Object.entries(bindings.nodes)){C(label+" canonical complete node "+path,G.treeHash(node.entries)===node.sha);}
}
canonicalNodes("candidate",fresh.candidate_bindings);canonicalNodes("baseline",fresh.executed_baseline_bindings);canonicalNodes("producer",fresh.actual_producer_workflow_binding);canonicalNodes("author closure",fresh.full_author_closure_bindings);
const expectedEntries=p.payloads.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.pin.git_blob})).concat([{path:p.checkpoint+"/PACKET.json",mode:"100644",type:"blob",sha:pin(R("packet")).git_blob}]);
function verifyOverlay(label,pr,es){
 E(label+" exact additions",pr.additions.map(x=>x.path).sort(),es.map(x=>x.path).sort());C(label+" no overwrites/deletions",pr.overwrites.length===0&&pr.deletions.length===0&&pr.same.length===0);
 const nodes=new Map(pr.nodes.map(n=>[n.path,n]));
 function rebuild(prefix,changes){
  const n=nodes.get(prefix);C(label+" changed node exists "+prefix,!!n);
  if(n.old_sha)C(label+" old complete canonical hash "+prefix,G.treeHash(n.old_entries)===n.old_sha);
  const next=n.old_entries.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})),groups={};
  for(const e of changes){const k=e.path.slice(prefix.length).split("/")[0];(groups[k]??=[]).push(e);}
  for(const [k,list]of Object.entries(groups)){
   const pos=next.findIndex(e=>e.path===k),exact=list.find(e=>e.path===prefix+k);
   if(exact){C(label+" actual new leaf absent from parent "+exact.path,pos===-1&&list.length===1);next.push({...exact,path:k});}
   else{const sha=rebuild(prefix+k+"/",list),entry={path:k,mode:"040000",type:"tree",sha};if(pos<0)next.push(entry);else next[pos]=entry;}
  }
  C(label+" independent reconstructed new node "+prefix,G.treeHash(next)===n.new_sha);
  return n.new_sha;
 }
 E(label+" full new root",rebuild("",es),pr.tree);
}
verifyOverlay("candidate overlay",fresh.candidate_prediction,expectedEntries);
C("candidate exact36 /10",fresh.candidate_prediction.additions.length===36&&fresh.candidate_prediction.nodes.length===10);
const closureEntries=h.detached_evidence_child.evidence_additions.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.pin.git_blob}));
verifyOverlay("author closure overlay",fresh.author_closure_prediction,closureEntries);C("author exactnine evidence additions",closureEntries.length===9);
for(const e of expectedEntries){const b=fresh.candidate_bindings.leaves[e.path];C("fresh exact selected path "+e.path,b?.sha===e.sha&&b.mode===e.mode&&b.type===e.type);}
const bp=base.publisher_path_binding.chain.at(-1).path+"/"+base.publisher_path_binding.entry.path,bw=base.workflow_path_binding.chain.at(-1).path+"/"+base.workflow_path_binding.entry.path;
E("actual executed publisher leaf",fresh.executed_baseline_bindings.leaves[bp].sha,pin(old).git_blob);E("actual executed workflow leaf",fresh.executed_baseline_bindings.leaves[bw].sha,pin(oldwf).git_blob);
E("actual producer workflow leaf",fresh.actual_producer_workflow_binding.leaves[p.producer.workflow].sha,pin(R("lfc_ProducerWorkflow")).git_blob);
E("sparse runtime binding",fresh.candidate_bindings.leaves[p.runtime_checkout_paths[0]].sha,pin(src).git_blob);
return{schema:"p196.e8.left-native-first-result-collector.independent-checks.v1",status:"PASS_CONTROL_INPUT_TREE_COMPLETE_CUSTODY_ONLY_UNINVOKED",check_count:checks.length,checks,executed_baseline:{head:base.head,run:base.run,job:base.job},producer,selected_originals:p.selected_originals,source_changes_requested:[],control_changes_requested:[],blockers:[],semantic_admission:null,actions:{compiler:0,publisher_execution:0,proof:0,original:0,opaque_body:0,runtime:0,ref:0}};
})
