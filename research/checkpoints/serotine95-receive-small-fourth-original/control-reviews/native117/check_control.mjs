function sfSorted(x){return Array.isArray(x)?x.map(sfSorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sfSorted(x[k])])):x;}
function sfPythonJson(x){return (JSON.stringify(sfSorted(x),null,2)+"\n").replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function receiverBlocks(s){const ds=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],o={};for(let i=0;i<ds.length;i++)o[ds[i][1]]=s.slice(ds[i].index,i+1<ds.length?ds[i+1].index:s.length);return o;}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractSmallFourth(source,audit){
 const namespace="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSmallFourthIncoming";
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^#print/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}
export function checkSmallFourthReceiver(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(sfSorted(a))===JSON.stringify(sfSorted(b));
 const check=(id,c)=>checks.push({id,passed:!!c}),f=k=>I.files[k].content,j=k=>JSON.parse(f(k)),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const prefix="research/checkpoints/serotine95-receive-small-fourth-original",source="d7d4edbcd5e43ff21dfb523a6e7a1af48777cd2f";
 const plan=j("plan"),contract=j("contract"),delta=j("delta"),fn=j("functions"),c=j("case"),p=c.providers[0],a=j("acceptance"),result=j("result"),u=j("union118"),authority=j("authority"),binding=j("source_binding"),correction=j("correction");
 check("complete-35-reference-boundary",Object.keys(I.files).length===35);
 for(const [k,r] of Object.entries(I.files)){
  check("complete-body-pin:"+k,eq(H(r.content),r.pin));
  check("ordinary-immutable-reference:"+k,/^[0-9a-f]{40}$/.test(r.origin.commit)&&!/(?:\.olean|\.zip|\.tar|\.gz)$|ORIGINAL[^/]*LOG/i.test(r.origin.path));
 }
 const metadata=I.metadata;
 check("actual-four-commit-chain",eq(metadata.commits.map(x=>x.commit),["792d847d7288be4ab1705fdb9906f8b361b36f02",source,"5cfe470199925dec513cbb8b7ab804a7a28cd110","ba847aa78dc60d53945d1d87c18a302f076811d8"])&&metadata.commits.slice(1).every((x,i)=>eq(x.parents,[metadata.commits[i].commit])));
 check("approved-inactive-parent",eq(metadata.commits[0].parents,["4fd51ad80b14e778501adfc0d00f6768ad83513e"]));
 for(let i=0;i<metadata.diffs.length;i++){
  const d=metadata.diffs[i];check("scoped-actual-commit-diff:"+i,d.files.every(x=>x.path.startsWith(prefix+"/"))&&d.files.length===[16,5,7,1][i]);
 }
 check("initial-source-only-adds",metadata.diffs[0].files.every(x=>x.status==="added"));
 check("corrected-four-modifications-one-add",metadata.diffs[1].files.filter(x=>x.status==="modified").length===4&&metadata.diffs[1].files.filter(x=>x.status==="added").length===1);
 check("author-docs-only-additions",metadata.diffs.slice(2).every(d=>d.files.every(x=>x.status==="added")));
 check("actual-current-binding",binding.reviewed_source_commit===source&&binding.actual_source_tree===metadata.commits[1].tree&&binding.sole_parent===metadata.commits[0].commit&&eq(binding.core_contract_pin,H(f("contract"))));
 check("current-author-disclosure",j("authorship").author==="Root95 /root"&&j("authorship").baseline_receiver_author==="native117_retry /root/native117_retry"&&j("authorship").source_commit===source);
 const currentKeys=["receiver","validator","workflow","stage","plan","contract","authority","functions","delta","manifest","stage_bindings","checkpoint","correction","case","scope","source","audit"];
 const fileMap=Object.fromEntries(currentKeys.map(k=>[I.files[k].origin.path.slice(prefix.length+1),I.files[k]]));
 const man=j("manifest");
 check("complete-current-seventeen-files",Object.keys(fileMap).length===17&&Object.keys(man.files).length===16&&man.self_excluded===true);
 for(const [path,pin] of Object.entries(man.files))check("current-manifest-file:"+path,!!fileMap[path]&&eq(pin,H(fileMap[path].content)));
 for(const [path,pin] of Object.entries(plan.input_pins))check("prepared-plan-input:"+path,!!fileMap[path]&&eq(pin,H(fileMap[path].content)));
 check("prepared-case-complete-pin",plan.cases.length===1&&eq(plan.cases[0].pin,H(f("case")))&&plan.cases[0].path==="cases/run-52201256345/CASE.json");
 for(const [role,k] of [["receiver","receiver"],["validator","validator"],["workflow","workflow"],["prepared_plan","plan"]]){
  check("bound-current-code:"+role,eq(binding.current_code[role],H(f(k))));
  check("contract-current-code:"+role,eq(contract[role==="prepared_plan"?"prepared_plan_pin":role+"_pin"],H(f(k))));
 }
 function reversible(label,before,after,spec){
  check(label+":before-pin",eq(H(before),spec.baseline));check(label+":after-pin",eq(H(after),spec.current));
  let x=before;for(const r of spec.replacements){check(label+":replacement-count:"+r.before,x.split(r.before).length-1===r.count);x=x.split(r.before).join(r.after);}
  check(label+":whole-forward",x===after);
  for(const r of [...spec.replacements].reverse())x=x.split(r.after).join(r.before);
  check(label+":whole-inverse",x===before);
 }
 reversible("receiver",f("baseline_receiver"),f("receiver"),delta.receiver);
 reversible("workflow",f("baseline_workflow"),f("workflow"),delta.workflow);
 check("validator-whole-literal",f("validator")===f("baseline_validator")&&eq(H(f("validator")),delta.validator.whole_literal?{bytes:delta.validator.bytes,sha256:delta.validator.sha256,git_blob:delta.validator.git_blob}:null));
 const blocks=receiverBlocks(f("receiver")),oldBlocks=receiverBlocks(f("baseline_receiver"));
 check("exact-26-receiver-blocks",Object.keys(blocks).length===26&&fn.receiver_block_count===26&&fn.receiver_blocks.length===26);
 for(const row of fn.receiver_blocks){
  check("whole-current-block:"+row.name,eq(H(blocks[row.name]),row.current));
  check("whole-baseline-block:"+row.name,eq(H(oldBlocks[row.name]),row.baseline));
  check("literal-flag:"+row.name,(blocks[row.name]===oldBlocks[row.name])===row.literal);
 }
 check("only-four-renamed-blocks",eq(fn.receiver_blocks.filter(x=>!x.literal).map(x=>x.name),["review_gate","publish_group","publish_batch","main"])&&fn.unchanged_receiver_blocks===22);
 check("literal-original-stage-5290",H(f("stage")).bytes===5290&&f("producer").includes(f("stage"))&&eq(H(f("stage")),j("stage_bindings").original_stage?{bytes:j("stage_bindings").original_stage.bytes,sha256:j("stage_bindings").original_stage.sha256,git_blob:j("stage_bindings").original_stage.git_blob}:null));
 check("producer-sorted-stage-serialization",f("producer").includes('json.dumps(value,indent=2,sort_keys=True)+"\\n"')&&f("stage").includes('record("stages/"+name+".json",receipt)')&&f("stage").includes('json.dumps({"name":name,**receipt})'));
 const initialCase=j("initial_case"),caseCopy=JSON.parse(JSON.stringify(c));
 check("documentary-old-evidence-disclosed",initialCase.archive_latch.evidence===correction.before&&correction.before.includes("18006254316")&&correction.identified_by==="R134 /root/verification_access");
 check("documentary-current-evidence",c.archive_latch.evidence===correction.after&&correction.after.includes("178dc4110ea7c84a3ba0462a3efb0a22723d700b")&&correction.after.includes("f8d946b2f4c283aae872d963b1d5230b37ab8495")&&correction.after.includes("18012741391"));
 caseCopy.archive_latch.evidence=correction.before;check("only-case-documentary-field-changed",eq(caseCopy,initialCase));
 const planCopy=JSON.parse(JSON.stringify(plan));planCopy.input_pins["cases/run-52201256345/CASE.json"]=H(f("initial_case"));planCopy.cases[0].pin=H(f("initial_case"));check("only-dependent-plan-pins-changed",eq(planCopy,j("initial_plan")));
 const contractCopy=JSON.parse(JSON.stringify(contract));contractCopy.prepared_plan_pin=H(f("initial_plan"));check("only-dependent-contract-pin-changed",eq(contractCopy,j("initial_contract")));
 check("initial-author-omission-visible",correction.original_author_checks_passed===86&&correction.omitted_check.includes("archive_latch.evidence")&&j("author_review").checks_passed===88&&j("author_receipt").returned_checks_passed===88);
 check("review-binding-correction-pin",eq({bytes:binding.documentary_correction.bytes,sha256:binding.documentary_correction.sha256,git_blob:binding.documentary_correction.git_blob},H(f("correction"))));
 check("inactive-prepared-plan",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 check("exact-one-provider-two-types-ten-members",plan.group_count===1&&plan.selected_module_count===1&&plan.full_endpoint_count===2&&plan.selected_member_count===10&&c.providers.length===1&&p.endpoints.length===2&&c.selected_member_count===10);
 check("exact-target-and-original-index",p.module==="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenSmallFourthIncoming"&&p.original_target_index===1&&eq(plan.module_order,[p.module])&&c.original_scope.targets[0].module===p.module);
 check("exact-original-native-identity",eq(a.identity,{run_id:52201256345,head:"ba5166e8ff3205dc76e1616bd8f25b666fd7ec85",run_attempt:1,job_id:161423333465})&&["run_id","head","run_attempt","job_id"].every(k=>c.original[k]===a.identity[k]));
 check("exact-current-archive-transport",eq(c.original,authority.bundle_transport_receipt)&&c.original.artifact_id===18012741391&&c.original.zip_bytes===11705337&&c.original.tar_bytes===11763846);
 check("exact-current-archive-digest",authority.artifact_metadata.id===c.original.artifact_id&&authority.artifact_metadata.digest==="sha256:"+c.original.zip_sha256&&authority.artifact_metadata.size_in_bytes===c.original.zip_bytes);
 check("current-formal-authority",eq({commit:authority.formal_acceptance.commit,path:authority.formal_acceptance.path},I.files.acceptance.origin)&&eq({bytes:authority.formal_acceptance.bytes,sha256:authority.formal_acceptance.sha256,git_blob:authority.formal_acceptance.git_blob},H(f("acceptance"))));
 check("formal-parser-199-attributed",a.verification.checks_passed===199&&a.verification.checks_failed===0&&result.checks_passed===199&&result.checks_failed===0);
 check("formal-partial-partition-literal",eq(c.original_partition,result.partition)&&c.original_partition.accepted.length===1&&c.original_partition.failed.length===1&&c.original_partition.unattempted.length===4&&c.original_partition.incomplete_unaccepted.length===0);
 check("failed-and-unattempted-unaccepted",c.original_partition.failed[0]==="P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection"&&c.full_cohort_acceptance_present===false&&result.full_cohort_native_acceptance===false);
 check("accepted-record-literal",eq(p.accepted_record,a.accepted_record)&&eq(c.original_accepted_records,[a.accepted_record]));
 check("accepted-source-packet",c.original_source_packet_commit===a.source_core&&a.source_core==="62b716de0cb2a34fd2953bf919f39865e78bc366"&&p.accepted_record.original_source_packet_commit===a.source_core);
 check("source-origin-current",eq(p.source_authority,a.source)&&eq(a.source,authority.source_origin)&&a.source.commit==="350e701b0f14404b3275bed0c73ba41f12299bb6");
 check("audit-original-authority",eq(p.audit_authority,a.audit)&&eq(a.audit,authority.audit_origin)&&a.audit.commit==="91a31565a10614483cc172fed56048e60f19eb6e");
 check("source-whole-native-pin",eq(p.source,H(f("source")))&&eq(p.source,{bytes:a.source.bytes,sha256:a.source.sha256,git_blob:a.source.git_blob}));
 check("audit-whole-native-pin",eq(p.audit,H(f("audit")))&&eq(p.audit,{bytes:a.audit.bytes,sha256:a.audit.sha256,git_blob:a.audit.git_blob}));
 check("accepted-object-metadata-only",eq(p.object,a.accepted_record.object)&&p.object.bytes===10447616&&p.object.sha256==="2035db4520cef13af4ad5301f907de6d6260dff47b794e8b8ce2abb61091181e");
 const api=extractSmallFourth(f("source"),f("audit"));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  check("full-accepted-api:"+key,eq(api[key],p.full_type[key])&&eq(api[key],a.full_type[key]));
 }
 check("full-api-endpoints",eq(api.public_names,p.endpoints)&&eq(p.endpoints,p.full_type.endpoints)&&p.accepted_record.explicit_imported_types===2);
 for(const endpoint of p.endpoints){
  check("complete-nine-argument-caller:"+endpoint,api.calls[endpoint].endpoint===endpoint&&eq(api.calls[endpoint].args,api.argument_order[endpoint])&&api.explicit_argument_counts[endpoint]===9);
  check("complete-source-audit-type:"+endpoint,api.raw_public_types[endpoint]===api.raw_expanded_types[endpoint]);
 }
 check("complete-raw-type-byte-counts",eq(p.endpoints.map(n=>H(api.raw_public_types[n]).bytes),[2664,19408]));
 check("accepted-standard-axioms",Object.keys(p.accepted_record.observed_axioms).length===2&&p.endpoints.every(n=>eq(p.accepted_record.observed_axioms[n],["Classical.choice","Quot.sound","propext"])));
 check("no-canonical-promotion",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null&&p.accepted_record.canonical_verifier_invoked===false&&p.accepted_record.ledger_written===false&&a.canonical_key===null&&a.p196==="UNDECIDED");
 check("full-frozen-scope-literal",f("scope")===f("scope_authority")&&eq(c.original_scope,j("scope"))&&eq(c.original_scope_pin,H(f("scope"))));
 check("original-six-target-scope",c.original_scope.new_module_count===6&&c.original_scope.new_endpoint_count===9&&c.original_scope.new_native_stages===18&&c.original_scope.old_module_count===118&&c.original_scope.targets.length===6);
 check("historical118-unique",u.provider_count===118&&u.source_object_files===236&&u.providers.length===118&&new Set(u.providers.map(x=>x.module)).size===118&&eq(u.order,u.providers.map(x=>x.module)));
 const old=Object.fromEntries(u.providers.map(x=>[x.module,pair(x.object)]));
 check("complete-historical118-object-map",c.original_old_module_count===118&&eq(c.expected_old_objects,old));
 check("selected-module-not-old",!(p.module in old)&&authority.prospective_import_provider_count===119&&a.no_rebuild_or_replay===true);
 check("source-import-order",eq([...f("source").matchAll(/^import (\S+)$/gm)].map(x=>x[1]),p.imports));
 const by=Object.fromEntries(u.providers.map(x=>[x.module,x]));
 check("four-direct-import-keys",p.imports.length===4&&eq(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
 for(const dep of p.imports)check("exact-direct-pair:"+dep,!!by[dep]&&eq(p.direct_dependency_pins[dep],{source:pair(by[dep].source),object:pair(by[dep].object)}));
 const stageBindings=j("stage_bindings"),kinds=["compile","replay","audit"],sourceMap=Object.fromEntries(c.original_scope.targets.map(t=>[t.module,t.source_sha256]));
 const nullObjects=Object.fromEntries(c.original_scope.targets.map(t=>[t.module,null])),afterObjects={...nullObjects,[p.module]:p.object},directObjects=Object.fromEntries(p.imports.map(n=>[n,p.direct_dependency_pins[n].object]));
 check("exact-three-stage-records",p.saved_stage_records.length===3&&a.saved_stage_records.length===3&&p.accepted_record.stage_receipts.length===3);
 for(let i=0;i<3;i++){
  const s=p.saved_stage_records[i],name="01-"+kinds[i],marked=a.saved_stage_records[i],withoutName=Object.fromEntries(Object.entries(marked).filter(([k])=>k!=="name"));
  check("full-stage-marker-only-name:"+name,marked.name===name&&eq(s,withoutName)&&eq(marked,result.stages[i])&&!Object.hasOwn(s,"name"));
  check("serialized-original-stage-hash:"+name,H(sfPythonJson(s)).sha256===p.accepted_record.stage_receipts[i].sha256&&p.accepted_record.stage_receipts[i].sha256===stageBindings.accepted_receipts[i].sha256);
  check("original-stage-pass:"+name,s.module===p.module&&s.kind===kinds[i]&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
  check("original-whole-source-map:"+name,eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap));
  check("original-same-object-map:"+name,eq(s.object_hashes_before,i===0?nullObjects:afterObjects)&&eq(s.object_hashes_after,afterObjects));
  check("original-direct-object-bindings:"+name,eq(s.direct_dependency_bindings,directObjects)&&s.dependency_context_sha256===c.dependency_context_sha256);
  check("original-resources:"+name,s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&[s.elapsed_seconds,s.aggregate_wall_seconds].every(v=>Number.isFinite(v)&&v>=0&&v<=1200));
  check("original-one-thread-environment:"+name,["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>s.environment[k]==="1")&&s.environment.LEAN_PATH===c.runtime.context_path&&s.environment.LC_ALL==="C");
  const exe=i===1?p.accepted_record.checker.path:s.environment.LEAN_SYSROOT+"/bin/lean",path=p.module.replaceAll(".","/");
  const command=i===0?[exe,...c.runtime.flags,"-o",path+".olean",path+".lean"]:i===1?[exe,"-v",p.module]:[exe,...c.runtime.flags,"ImportedAudit1.lean"];
  check("original-exact-command:"+name,eq(s.command,command)&&s.cwd===c.runtime.context_path);
 }
 check("source-record-keys-literal",eq(Object.keys(p.saved_stage_records[0]),stageBindings.saved_stage_record_keys));
 check("stage-context-equality",c.dependency_context_sha256===p.accepted_record.dependency_context_sha256&&c.dependency_context_sha256==="4a19ea97f284396387d8043858889c18559fdace6566269e7357f277c06effa8");
 check("original-runtime-pins",c.runtime.checker_sha256===p.accepted_record.checker.sha256&&eq(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
 const modulePath=p.module.replaceAll(".","/"),paths={source:"actual-target-files/"+modulePath+".lean",object:"actual-target-files/"+modulePath+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 check("seven-exact-selected-provider-members",eq(p.member_paths,paths));
 check("three-exact-shared-members",eq(c.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 check("ten-unique-selected-member-paths",new Set([...Object.values(paths),...Object.values(c.shared_member_paths)]).size===10);
 const oldLimits=j("baseline_case").limits;
 check("inherited-archive-safety-caps",["max_zip_members","max_tar_members","max_total_uncompressed_bytes","max_metadata_bytes"].every(k=>c.limits[k]===oldLimits[k]));
 check("current-exact-transport-caps",c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes);
 check("measured-object-selected-caps",c.limits.max_object_bytes===p.object.bytes&&c.limits.max_selected_total_bytes===p.source.bytes+p.audit.bytes+p.object.bytes+7*1048576&&c.limits.max_selected_total_bytes<=c.limits.max_total_uncompressed_bytes);
 check("unrequested-owner-latch",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
 check("spent-original-terminal-parser",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&authority.original_terminal_latch==="CLOSED_SPENT1"&&authority.saved_parser_latch==="CLOSED_SPENT1");
 check("one-request-no-retry-plan",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.forbidden_ref_mutation===true&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 check("only-git-object-publication",eq(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&blocks.api.includes('(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))'));
 check("exact-current-original-allowlist",f("receiver").includes("ORIGINAL_IDS = ((52201256345, 18012741391),)")&&!blocks.api.includes("/logs"));
 check("persisted-latch-precedes-payload",blocks.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<blocks.receive.indexOf('with api("actions/artifacts/"')&&blocks.receive.indexOf('record_state()')<blocks.receive.indexOf('with api("actions/artifacts/"'));
 check("partial-bytes-retained",blocks.copy_bounded.includes('saved.write(block)')&&blocks.copy_bounded.includes('saved.flush()')&&blocks.copy_bounded.includes("partial bytes retained")&&blocks.main.includes('"retained_zip"')&&blocks.main.includes('"retained_tar_gzip"'));
 check("no-automatic-retry-handler",blocks.main.includes('"FAILED_NO_AUTOMATIC_RETRY"')&&blocks.api.includes("no retry")&&blocks.main.includes('require(not OUT.exists() and not OUT.is_symlink()'));
 check("anonymous-bounded-redirect",blocks.api.includes('parsed.scheme == "https"')&&blocks.api.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')&&blocks.NoRedirect.includes("return None"));
 check("zip-single-member-integrity",blocks.receive.includes("Duplicate ZIP name")&&blocks.receive.includes("Special/encrypted ZIP member")&&blocks.receive.includes("Single exact raw bundle member")&&blocks.receive.includes("Actual original ZIP pin")&&blocks.receive.includes("Actual raw tar.gz pin"));
 check("tar-safe-exact-selection",blocks.receive.includes("Duplicate tar member")&&blocks.receive.includes("Only regular nonsparse tar members")&&blocks.receive.includes("Every exact selected original member required")&&blocks.receive.includes("Selected aggregate cap"));
 check("validator-full-original-source-contract",f("validator").includes('stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes')&&f("validator").includes('stage["object_hashes_before"] == (before if kind == "compile" else after)')&&f("validator").includes('stage == saved[0]'));
 check("validator-whole-original-member-pins",f("validator").includes('artifact["files"][name] == pair(pins(raw))')&&f("validator").includes('record == provider["accepted_record"] == accepted[module]')&&f("validator").includes('require(pins(members[paths[role]]) == provider[role]'));
 check("no-native-subprocess-command",f("receiver").match(/subprocess\./g).length===2&&blocks.git_show.includes('["git", "show"')&&blocks.actual_head.includes('["git", "rev-parse", "HEAD"]')&&!f("validator").includes("subprocess"));
 check("actual-git-origin-publication",blocks.publish_files.includes('actual["tree"]["sha"] == tree["sha"]')&&blocks.publish_files.includes('[p["sha"] for p in actual["parents"]] == [parent]')&&blocks.publish_files.includes("Actual receiving leaf metadata")&&blocks.publish_blob.includes('result["sha"] == pins(raw)["git_blob"]'));
 check("no-existing-leaf-overwrite",blocks.publish_files.includes("Receiving publication would overwrite")&&blocks.write_new.includes("Refuse overwrite")&&blocks.write_new.includes("Symlink destination"));
 check("literal-v2-descriptor-protocol",blocks.publish_group.includes('"schema": "p196-verified-original-modules-receiving-v2"')&&blocks.publish_group.includes('"commit": core["sha"], "tree": core["tree"]["sha"], "members": origins')&&blocks.publish_group.includes('"canonical_keys": {module: None for module in verified}')&&blocks.publish_group.includes('"historical_context_provider_count": case["original_old_module_count"]'));
 check("one-group-publication-before-batch",blocks.main.indexOf("parent = publish_group")<blocks.main.indexOf("publish_batch")&&blocks.publish_batch.includes('STATE["original_download_requests"] == 1')&&blocks.publish_batch.includes('"selected_member_count": 10'));
 check("exact-six-freeze-fields",blocks.review_gate.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 check("two-current-controls-exclude-author",blocks.review_gate.includes('report["reviewer"] != "Root95 /root"')&&blocks.review_gate.includes('require(len(reviewers) == 2')&&blocks.review_gate.includes('report["source_commit"] == source')&&blocks.review_gate.includes('pins(raw) == expected["pin"]'));
 check("current-reports-bind-programs-plan-workflow",blocks.review_gate.includes('report["receiver_sha256"] == sha(receiver_raw)')&&blocks.review_gate.includes('report["validator_sha256"] == sha(validator_raw)')&&blocks.review_gate.includes('report["workflow_sha256"] == sha(workflow_raw)')&&blocks.review_gate.includes('report["prepared_plan_sha256"] == sha(prepared)'));
 check("push-attempt1-only",blocks.review_gate.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&blocks.review_gate.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 check("candidate-workflow-inactive",!metadata.workflow_listing.names.includes(plan.workflow_path.split("/").at(-1))&&metadata.workflow_listing.commit===source);
 check("all-fourteen-retired-workflows-absent",plan.forbidden_active_workflows.length===14&&plan.forbidden_active_workflows.every(p=>!metadata.workflow_listing.names.includes(p.split("/").at(-1))));
 check("receiver-workflow-resources-literal",f("workflow").includes("ulimit -v 1048576")&&f("workflow").includes("ulimit -t 180")&&f("workflow").includes("timeout --signal=TERM --kill-after=10s 600")&&f("workflow").includes("timeout-minutes: 12"));
 check("receiver-workflow-credentials-and-custody",f("workflow").includes("persist-credentials: false")&&f("workflow").includes("cancel-in-progress: false")&&f("workflow").includes("if: always()")&&f("workflow").includes("include-hidden-files: true"));
 check("future-reception-not-claimed",authority.status==="ORIGINAL_NATIVE_ACCEPTED_PORTABLE_OBJECT_PENDING"&&authority.original_archive_requests===0&&j("author_review").archive_requests===0&&j("author_receipt").returned_checks_failed===0);
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196-small-fourth-independent-native117-checks-v1",source_commit:source,passed:checks.length-failed.length,failed:failed.length,checks};
}
