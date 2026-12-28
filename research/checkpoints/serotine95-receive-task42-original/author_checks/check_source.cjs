function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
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
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}


function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function pyJson(x){return JSON.stringify(stable(x),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}
function same(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
function blocks(s){const d=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],s.slice(m.index,d[i+1]?.index??s.length)]));}

function check(texts,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const f=Object.fromEntries(Object.entries(texts).filter(([k])=>k.startsWith("current/")).map(([k,v])=>[k.slice(8),v])),j=n=>JSON.parse(f[n]),e=n=>JSON.parse(texts["external/"+n]);
 const K="run-52305013482",cp="cases/"+K,P="research/checkpoints/serotine95-receive-task42-original",O="research/checkpoints/serotine95-received-task42-original",M="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier";
 const plan=j("RECEIVE_PLAN.json"),cs=j(cp+"/CASE.json"),p=cs.providers[0],a=j("INPUT_AUTHORITY.json"),B=j("STAGE_RECORD_BINDINGS.json"),contract=j("REVIEW_CONTRACT.json"),binding=j("binding/ACTUAL_SOURCE_BINDING.json"),bound=j("binding/CONTROL_REVIEW_CONTRACT_BOUND.json"),git=j("binding/ACTUAL_GIT_EVIDENCE.json"),delta=j("CONTROL_DELTA.json");
 const code=f["receive_originals.py"],validator=f["validate_originals.py"],workflow=f["workflow_candidate.yml.txt"],source=f[cp+"/sources/OneFiveThirteenNineReturnFrontier.lean.txt"],audit=f[cp+"/audits/OneFiveThirteenNineReturnFrontier.lean.txt"];
 const result=e("result"),input=e("input"),record=e("accepted"),accounting=e("accounting"),union=e("union"),review=e("genuine"),minimal=e("minimal-context"),oldcase=e("baseline-case");
 const pin=(body,x)=>same(H(body),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 ck("actual current source and tree",binding.source_commit==="8c44f0c8b920958b41823af8cf670f900ba20672"&&binding.source_tree==="cb3a50e45ab5809d9c019be9d05f87605b789f39"&&git.commit.sha===binding.source_commit&&git.commit.tree.sha===binding.source_tree);
 ck("actual sole accepted-result parent",binding.source_parent==="d4647d321c6a3610e86044dc4cd0eb88052b145d"&&same(git.commit.parents.map(x=>x.sha),[binding.source_parent]));
 ck("new source and output prefixes absent at parent",!git.parent_checkpoints_tree.tree.some(x=>[P.split("/").at(-1),O.split("/").at(-1)].includes(x.path)));
 ck("exact eighteen source additions",binding.files.length===18&&binding.actual_additions===18&&binding.actual_modifications===0&&binding.actual_deletions===0&&git.source_listing.tree.filter(x=>x.type==="blob").length===18);
 for(const row of binding.files){const q=git.source_listing.tree.find(x=>x.path===row.path);ck("whole source "+row.path,pin(f[row.path],row));ck("actual Git leaf "+row.path,q&&q.mode==="100644"&&q.type==="blob"&&q.size===row.bytes&&q.sha===row.git_blob);}
 for(const [n,x] of Object.entries(j("CURRENT_FILE_MANIFEST.json").files))ck("manifest "+n,pin(f[n],x));
 ck("same source in additive contract",bound.source_commit===binding.source_commit&&bound.reviewed_source_commit===binding.source_commit&&bound.source_prefix===P&&bound.source_subtree===git.source_listing.sha);
 ck("unarmed actual binding",binding.ready_to_activate===false&&bound.ready_to_activate===false&&binding.retention_performed===false&&j("ACTIVATION_INTENT.json").ready_to_activate===false);
 ck("unarmed plan",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 ck("correct three schemas",plan.schema==="p196-one-bundle-task42-receiver-plan-v1"&&bound.report_schema===contract.report_schema&&bound.report_schema==="p196-one-bundle-task42-receiver-control-review-v1"&&code.includes('"'+plan.schema+'"')&&code.includes('"'+bound.report_schema+'"'));
 for(const [k,n] of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])ck("current bound program "+k,pin(f[n],binding[k])&&same(binding[k],bound[k])&&same(bound[k],contract[k]));
 const frames=(body,fs,rev)=>{for(const fr of rev?[...fs].reverse():fs){const from=rev?fr.after:fr.before,to=rev?fr.before:fr.after;ck((rev?"inverse ":"forward ")+from,body.split(from).length-1===fr.count);body=body.split(from).join(to);}return body;};
 ck("nine receiver and two workflow frames",delta.receiver.replacements.length===9&&delta.workflow.replacements.length===2);
 for(const [key,n] of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){ck("whole forward "+key,frames(texts["baseline/"+n],delta[key].replacements,false)===f[n]);ck("whole inverse "+key,frames(f[n],delta[key].replacements,true)===texts["baseline/"+n]);}
 const before=blocks(texts["baseline/receive_originals.py"]),after=blocks(code),ledger=j("FUNCTION_BINDINGS.json");
 ck("26 callable names unchanged",Object.keys(before).length===26&&same(Object.keys(before),Object.keys(after)));
 ck("22 literal callable bodies",Object.keys(before).filter(k=>before[k]===after[k]).length===22&&same(Object.keys(before).filter(k=>before[k]!==after[k]),["review_gate","publish_group","publish_batch","main"]));
 for(const r of ledger.rows)ck("complete callable pin "+r.name,pin(before[r.name],r.before)&&pin(after[r.name],r.after)&&r.literal===(before[r.name]===after[r.name]));
 ck("whole validator literal",validator===texts["baseline/validate_originals.py"]&&H(validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349"&&H(validator).bytes===14690);
 const producer=texts["external/controller"],start=producer.indexOf("    def stage("),end=producer.indexOf("\n    def ",start+5),stage=producer.slice(start,end+1);
 ck("5290-byte stage literal to original producer",stage===f["NativeGate.stage.py.txt"]&&stage===texts["baseline/NativeGate.stage.py.txt"]&&H(stage).bytes===5290&&pin(producer,result.accepted_authority[0].source_controller_pin));
 ck("current prefix and original IDs",code.includes('PREFIX = "'+P+'"')&&code.includes("ORIGINAL_IDS = ((52305013482, 18053982265),)")&&!code.includes("52270398887")&&!code.includes("18038643782"));
 ck("current author excluded and two distinct controls",code.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&code.includes('require(len(reviewers) == 2')&&plan.source_author==="Native117 /root/native117_retry");
 ck("six activation fields literal",same(binding.activation_fields,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"])&&code.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 ck("single zip request and persisted unknown latch",code.split('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True)').length-1===1&&code.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<code.indexOf('with api("actions/artifacts/"'));
 ck("both per-module receipt multipliers literal",code.split('"original_stage_receipts": 3 * len(verified)').length-1===2&&code.includes('"original_stage_receipts": 3,')&&!code.includes('"original_stage_receipts": 8'));
 ck("exact eight-endpoint runtime guard",code.includes('config["full_endpoint_count"] == 8')&&code.includes('sum(len(p["endpoints"]) for case in cases for p in case["providers"]) == 8'));
 ck("all executable workflow paths current",workflow.split("\n").filter(x=>x.includes("research/checkpoints/")).every(x=>x.includes(P))&&!workflow.includes("task33")&&workflow.includes("Task42"));
 ck("permissions and execution caps unchanged",workflow.includes("contents: write")&&workflow.includes("actions: read")&&workflow.includes("fetch-depth: 0")&&workflow.includes("persist-credentials: false")&&workflow.includes("ulimit -v 1048576")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600"));
 ck("known owned workflows forbidden",["research-serotine95-next-history.yml","research-serotine95-receive-task33.yml","research-serotine95-receive-task19-task26.yml"].every(x=>plan.forbidden_active_workflows.includes(".github/workflows/"+x))&&!plan.forbidden_active_workflows.includes(plan.workflow_path));
 ck("no ref mutation permitted",plan.forbidden_ref_mutation===true&&same(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 ck("one request no retry caps",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 ck("exact current plan scope",plan.group_count===1&&plan.selected_module_count===1&&plan.full_endpoint_count===8&&plan.selected_member_count===10&&same(plan.module_order,[M])&&plan.cases[0].path===cp+"/CASE.json"&&plan.output_prefix===O&&cs.output_prefix===O+"/"+K);
 ck("case and eight complete input pins",pin(f[cp+"/CASE.json"],plan.cases[0].pin)&&Object.keys(plan.input_pins).length===8);
 for(const [n,x] of Object.entries(plan.input_pins))ck("complete input "+n,pin(f[n],x));


 ck("archive unrequested and original channels closed",cs.archive_latch.state==="UNREQUESTED0"&&cs.archive_latch.requests===0&&cs.archive_latch.maximum_requests===1&&cs.archive_latch.owner==="Root95"&&cs.original_terminal_latch==="CLOSED_SPENT1"&&cs.saved_parser_latch==="CLOSED_SPENT1");
 ck("current archive evidence",cs.archive_latch.evidence.includes("d4647d321c6a3610e86044dc4cd0eb88052b145d")&&cs.archive_latch.evidence.includes("18053982265"));
 ck("honest parser entry accounting",accounting.original_acquisitions===1&&accounting.wrapper_entries_total===2&&accounting.rejected_pre_generic_entries===1&&accounting.actual_generic_validator_entries===1&&cs.original_parser_entry_accounting.wrapper_entries===2&&cs.original_parser_entry_accounting.rejected_before_generic===1&&cs.original_parser_entry_accounting.generic_validator_entries===1);
 ck("saved input contains no original transcript",input.log===null&&a.original_log_body_read===false);
 ck("actual full acceptance150",result.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&result.transcript_valid===true&&result.checks_passed===150&&result.checks_failed===0&&result.native_stage_count===3&&result.accepted_module_count===1&&result.accepted_endpoint_count===8&&result.full_cohort_native_acceptance===true);
 ck("same original immutable identity",same(input.identity,result.identity)&&same(Object.fromEntries(["run_id","job_id","run_attempt","head"].map(k=>[k,cs.original[k]])),input.identity)&&input.identity.run_id===52305013482&&input.identity.job_id===161761059917&&input.identity.run_attempt===1&&input.identity.head==="0b227d3fc280de75e0bd8d2a4b959e2656009382");
 ck("terminal run and job metadata",input.originalMetadata.run.status==="completed"&&input.originalMetadata.run.conclusion==="success"&&input.originalMetadata.job.status==="completed"&&input.originalMetadata.job.conclusion==="success"&&input.originalMetadata.job.id===cs.original.job_id&&cs.original_conclusion==="success");
 ck("accepted current record",same(record,result.accepted[0])&&same(record,result.accepted_authority[0].accepted_record)&&same(record,p.accepted_record)&&record.object.bytes===5043904&&record.object.sha256==="e454e7cef5ebe2a97c1715ad47356922dfa6eee222d49f2cbd803cd76e432374");
 ck("accepted original packet",record.source_commit===cs.original.head&&record.original_source_packet_commit===cs.original_source_packet_commit&&cs.original_source_packet_commit===result.source_core&&result.source_core==="d06c3647d214c0af59e5f964caf565d65fc5d440");
 ck("complete accepted partition",same(cs.original_partition,result.partition)&&same(cs.original_partition,{accepted:[M],failed:[],incomplete_unaccepted:[],unattempted:[]})&&same(cs.original_accepted_records,result.accepted)&&cs.full_cohort_acceptance_present===true);
 ck("exact original scope bytes and full content",f[cp+"/ORIGINAL_SCOPE.json"]===texts["external/scope"]&&pin(f[cp+"/ORIGINAL_SCOPE.json"],cs.original_scope_pin)&&same(cs.original_scope,input.scope));
 const selected=accounting.archive_metadata.artifacts.filter(x=>x.id===18053982265),art=selected[0];
 ck("saved artifact exact",selected.length===1&&same(art,a.artifact_metadata)&&same(j("ARTIFACT_METADATA.json"),accounting.archive_metadata));
 ck("artifact head/name/success",art.name==="serotine95-affine-nine-consumers-bundle-52305013482-1"&&art.workflow_run.id===cs.original.run_id&&art.workflow_run.head_sha===cs.original.head&&art.expired===false);
 ck("exact ZIP",art.size_in_bytes===10361373&&art.digest==="sha256:73ca009b78c598f2b15f7e9982230670ff0b510655cc8fa90d41e30399694a41"&&cs.original.zip_bytes===art.size_in_bytes&&cs.original.zip_sha256===art.digest.slice(7));
 ck("exact inner tar.gz",cs.original.tar_bytes===10395646&&cs.original.tar_sha256==="b0823e11118a6447928f8a5189f781df08d304f3f99acafbc14d708793653727"&&cs.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&same(accounting.inner_bundle,a.bundle_transport_receipt));
 ck("saved metadata only no new artifact request",a.artifact_metadata_reads_by_author===0&&a.artifact_metadata_reads_by_root_historical===1&&a.artifact_metadata_authority.new_network_metadata_requests_by_preparation===0&&accounting.archive_transfers===0);
 ck("complete exact126 historical context",union.provider_count===126&&union.source_object_files===252&&cs.original_old_module_count===126&&Object.keys(cs.expected_old_objects).length===126&&same(cs.expected_old_objects,result.complete_expected_old_objects)&&pin(texts["external/union"],result.provider_union_pin));
 const by=Object.fromEntries(union.providers.map(x=>[x.module,x]));
 ck("unique historical order",Object.keys(by).length===126&&same(union.order,union.providers.map(x=>x.module))&&!by[M]);
 for(const row of union.providers)ck("original object "+row.module,same(pair(row.object),cs.expected_old_objects[row.module]));
 ck("current provider is sole fresh original target",same(cs.providers.map(x=>x.module),[M])&&p.original_target_index===1&&cs.original_scope.targets[0].module===M);
 ck("original current source/audit bodies",source===texts["external/source"]&&source===texts["external/compiled-source"]&&audit===texts["external/audit"]&&audit===texts["external/compiled-audit"]);
 ck("source/audit/source-record pins",pin(source,p.source)&&pin(audit,p.audit)&&H(source).sha256===record.source_sha256&&H(source).bytes===record.source_bytes);
 ck("current e239 source and original8a73 audit",p.source_authority.commit==="e239adf758721315335a28fc16ca5633f7fb4cae"&&same(p.source_authority,result.accepted_authority[0].source_origin)&&p.audit_authority.commit==="8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f"&&same(p.audit_authority,result.accepted_authority[0].audit_origin));
 const imports=source.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 ck("three exact original direct imports",imports.length===3&&same(imports,p.imports)&&same(imports,cs.original_scope.targets[0].imports)&&same([...imports].sort(),Object.keys(p.direct_dependency_pins).sort()));
 for(const dep of imports){ck("direct source/object "+dep,by[dep]&&same(p.direct_dependency_pins[dep],{source:pair(by[dep].source),object:pair(by[dep].object)}));for(const st of p.saved_stage_records)ck("direct stage dependency "+st.kind+" "+dep,same(st.direct_dependency_bindings[dep],pair(by[dep].object)));}
 ck("accepted Task26 object remains exact",p.direct_dependency_pins["P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"].object.sha256==="7ad4b5c17014baacef02f51995138dccfe5b86ad8fb41f1f98b1072ad355f270");
 ck("no canonical or replay promotion",record.old_module_builds===0&&record.old_module_replays===0&&record.old_mathematical_credit===0&&record.trace===null&&record.canonical_replay_key===null&&record.canonical_verifier_invoked===false&&record.ledger_written===false);
 const api=extractNative119(source,audit,M);
 ck("eight exact complete source/audit endpoints",api.example_count===8&&same(api.public_names,record.endpoints)&&same(p.endpoints,record.endpoints)&&record.explicit_imported_types===8);
 ck("saved full type inventory exact",same(p.full_type,result.full_type_inventory.modules[0])&&same(p.full_type,result.accepted_authority[0].full_type_inventory));
 ck("strict genuine origin and path contract",review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.source_origin===p.source_authority.commit&&review.audit_origin===p.audit_authority.commit&&review.source.path===p.source_authority.path&&review.audit.path===p.audit_authority.path&&review.explicit_imported_types===8);
 for(const name of record.endpoints){
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck(key+" "+name,api[key][name]===p.full_type[key][name]&&api[key][name]===review[key][name]);
  ck("exact imported caller "+name,api.calls[name].endpoint===name&&same(api.calls[name].args,api.argument_order[name])&&same(api.argument_order[name],p.full_type.argument_order[name])&&api.explicit_argument_counts[name]===p.full_type.explicit_argument_counts[name]);
  ck("strict accepted axiom set "+name,Array.isArray(record.observed_axioms[name])&&new Set(record.observed_axioms[name]).size===record.observed_axioms[name].length&&record.observed_axioms[name].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 }
 for(const [kind,body] of [["source",source],["audit",audit]])ck("actual eight prints "+kind,same(body.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14).trim()),record.endpoints));
 const wanted={source:"actual-target-files/"+M.replace(/\./g,"/")+".lean",object:"actual-target-files/"+M.replace(/\./g,"/")+".olean",audit:"original-target-inputs/"+M+"/audit.lean.txt",accepted_record:"accepted-modules/"+M+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 ck("seven exact selected original roles",same(p.member_paths,wanted));
 ck("three exact shared metadata roles",same(cs.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 ck("ten distinct selected members",new Set([...Object.values(wanted),...Object.values(cs.shared_member_paths)]).size===10&&cs.selected_member_count===10);
 ck("no invented object Git identity or carrier",same(p.object,record.object)&&same(Object.keys(p.object).sort(),["bytes","sha256"])&&result.accepted_authority[0].received_carrier===null&&!binding.carrier&&!binding.descriptor_origin);
 ck("standalone expected authority only",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&binding.retention_performed===false);
 ck("original runtime hash pins literal",cs.runtime.lean_sha256===minimal.toolchain.lean.sha256&&cs.runtime.checker_sha256===minimal.toolchain.checker.sha256&&cs.runtime.checker_sha256===record.checker.sha256&&same(cs.runtime,oldcase.runtime));
 ck("strict flags and proof caps unchanged",same(cs.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&cs.runtime.address_space_limit_bytes===8589934592&&cs.runtime.max_native_wall_seconds===1200);


 const saved=result.stages.map(st=>Object.fromEntries(Object.entries(st).filter(([k])=>k!=="name")));
 ck("three complete current stage records",same(p.saved_stage_records,saved)&&same(result.stages,result.accepted_authority[0].original_stage_records)&&same(B.bindings,result.stage_record_bindings));
 let known=p.source.bytes+p.audit.bytes+p.object.bytes+H(pyJson(record)).bytes;
 for(let idx=0;idx<3;idx++){
  const st=saved[idx],kind=["compile","replay","audit"][idx],receipt=record.stage_receipts[idx],hash=H(pyJson(st)),br=result.stage_record_bindings[idx];known+=hash.bytes;
  ck("original serialized receipt "+kind,receipt.name==="01-"+kind&&receipt.status==="PASS"&&receipt.sha256===hash.sha256&&same(B.serialized_record_pins[idx],{name:receipt.name,...hash,status:"PASS"}));
  ck("saved receipt assurance "+kind,br.name===receipt.name&&br.receipt_sha256===receipt.sha256&&br.checks_passed===true&&br.status==="PASS");
  ck("strict stage identity "+kind,st.module===M&&st.kind===kind&&st.status==="PASS"&&st.returncode===0);
  ck("strict stage failure flags "+kind,st.failure===null&&st.warning_seen===false&&st.timed_out===false&&st.interrupted===false);
  ck("unchanged complete source map "+kind,same(st.source_hashes_before,{[M]:p.source.sha256})&&same(st.source_hashes_after,st.source_hashes_before));
  ck("same accepted object "+kind,same(st.object_hashes_after,{[M]:p.object})&&same(st.object_hashes_before,{[M]:kind==="compile"?null:p.object}));
  ck("same historical context hash "+kind,st.dependency_context_sha256===record.dependency_context_sha256&&st.dependency_context_sha256===cs.dependency_context_sha256);
  const lean=st.environment.LEAN_SYSROOT+"/bin/lean",cmd=kind==="compile"?[lean,...cs.runtime.flags,"-o",M.replace(/\./g,"/")+".olean",M.replace(/\./g,"/")+".lean"]:kind==="replay"?[record.checker.path,"-v",M]:[lean,...cs.runtime.flags,"ImportedAudit1.lean"];
  ck("official original command "+kind,same(st.command,cmd)&&st.cwd===cs.runtime.context_path);
  ck("original resource bounds "+kind,st.address_space_limit_bytes===8589934592&&st.cpu_affinity.length===1&&Number.isInteger(st.cpu_affinity[0])&&st.cpu_affinity[0]>=0&&["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(st[k])&&st[k]>=0&&st[k]<=1200));
  ck("original environment "+kind,st.environment.LEAN_PATH===cs.runtime.context_path&&st.environment.LC_ALL==="C"&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>st.environment[k]==="1"));
  ck("original log hash only "+kind,/^[0-9a-f]{64}$/.test(st.log_sha256));
 }
 ck("three accepted receipts literal",same(B.accepted_receipts,record.stage_receipts)&&B.serialized_record_pins.length===3);
 ck("exact measured object cap",cs.limits.max_object_bytes===5043904&&cs.limits.max_object_bytes===p.object.bytes);
 ck("derived aggregate cap",known===5117489&&cs.limits.max_selected_total_bytes===known+3*1048576&&cs.limits.max_selected_total_bytes===8263217&&a.caps.known_selected_nonshared_bytes===known);
 ck("exact ZIP and inner caps",cs.limits.max_zip_bytes===cs.original.zip_bytes&&cs.limits.max_zip_uncompressed_bytes===cs.original.tar_bytes&&cs.limits.max_tar_gzip_bytes===cs.original.tar_bytes);
 ck("other caps inherited literally",["max_metadata_bytes","max_tar_members","max_total_uncompressed_bytes","max_zip_members"].every(k=>cs.limits[k]===oldcase.limits[k])&&cs.limits.max_total_uncompressed_bytes===134217728);
 ck("historical and prospective contexts distinct",binding.historical_provider_count===126&&binding.prospective_selected_provider_count===127&&binding.known_portable_pool_before===127&&binding.known_portable_pool_after_if_admitted===128&&a.scope_qualification.includes("Task33"));
 ck("all author operational counters zero",["archive_requests","original_log_requests","original_parser_invocations","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"].every(k=>binding[k]===0));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-task42-receiver-current-author-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,
 scope:{providers:1,endpoints:8,selected_members:10,receipts:3,historical_providers:126,source_commit:binding.source_commit},
 qualification:"Current source, exact saved authority and reversible-delta checks only. No receiver, validator, original parser, native compiler, proof replay, archive or opaque-body action was executed."};
}
module.exports={check};
