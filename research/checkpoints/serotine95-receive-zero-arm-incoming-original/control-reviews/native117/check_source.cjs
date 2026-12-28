"use strict";
module.exports.check = function check(I,H0) {
  const checks=[], cache=new Map();
  const H=t=>{if(!cache.has(t))cache.set(t,H0(t));return cache.get(t);};
  const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
  const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(!pass&&detail!==undefined?{detail}: {})});
  const F=id=>{if(!I.files[id])throw Error("Missing reference "+id);return I.files[id].text;};
  const J=id=>JSON.parse(F(id)), C=n=>F("current/"+n), CJ=n=>J("current/"+n);
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const pair=x=>({bytes:x.bytes,sha256:x.sha256});
  const origin=(id,o)=>{const r=I.files[id];return r&&r.commit===o.commit&&r.path===o.path&&eq(r.pin,pin(o.pin||o));};
  const n=(s,x)=>s.split(x).length-1;
  const ascii=s=>s.replace(/[\u0080-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const pyjson=v=>ascii(JSON.stringify(sort(v),null,2))+"\n";
  const blocks=t=>{const ms=[...t.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)[(:]/gm)];return Object.fromEntries(ms.map((m,i)=>{let end=i+1<ms.length?ms[i+1].index:t.indexOf('if __name__ == "__main__":',m.index);if(end<0)end=t.length;return[m[1],t.slice(m.index,end).trimEnd()+"\n"];}));};
  const S="bbecb1693cffc64d356692237a34c3fed228c3ff",B="5d866ddd2bec97d352de9ac63459a14308e860cd";
  const P="research/checkpoints/serotine95-receive-zero-arm-incoming-original";
  const MOD="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions";
  const identity={head:"fb0d1032fd36c98a97b3249d1eac51343a604981",run_id:52385031878,job_id:162034972129,run_attempt:1};
  const scope={groups:1,providers:1,endpoints:5,members:10,receipts:3,historical_context:132};
  const receiver=C("receive_originals.py"),validator=C("validate_originals.py"),workflow=C("workflow_candidate.yml.txt"),stage=C("NativeGate.stage.py.txt");
  const plan=CJ("RECEIVE_PLAN.json"),contract=CJ("binding/REVIEW_CONTRACT.json"),binding=CJ("binding/ACTUAL_SOURCE_BINDING.json"),leaves=CJ("binding/ACTUAL_GIT_LEAVES.json"),manifest=CJ("CORE_MANIFEST.json"),delta=CJ("CONTROL_DELTA.json");
  const ca=CJ("cases/run-52385031878/CASE.json"),p=ca.providers[0],inv=CJ("FULL_TYPE_INVENTORY.json"),types=inv.modules[0],a=CJ("INPUT_AUTHORITY.json"),sb=CJ("STAGE_RECORD_BINDINGS.json");
  const result=J("result_origin"),call=J("invocation_origin"),union=J("provider_union_origin"),genuine=J("accepted_genuine_authority"),full=J("full_type_inventory_origin"),native=F("current_controller_origin");
  for(const [id,r] of Object.entries(I.files)){ck("whole ordinary reference pin: "+id,eq(H(r.text),r.pin));ck("immutable ordinary origin: "+id,/^[0-9a-f]{40}$/.test(r.commit)&&typeof r.path==="string"&&!/\.(?:olean|zip|tar\.gz)$/.test(r.path));}
  ck("current source/binding identities",I.config.source_core===S&&I.config.binding_commit===B);
  ck("fixed data-only scope",eq(I.scope,scope)&&eq(delta.scope,scope)&&eq(binding.scope,scope));
  ck("actual core ancestry",I.actual.core.commit.sha===S&&eq(I.actual.core.commit.parents.map(x=>x.sha),["085b43dd7c4436555d5b65d8e9bfa8282f219625"]));
  ck("actual binding sole core parent",I.actual.binding.commit.sha===B&&eq(I.actual.binding.commit.parents.map(x=>x.sha),[S]));
  ck("core path metadata complete",I.actual.core.subtree.truncated===false&&I.actual.core.subtree.tree.filter(x=>x.type==="blob").length===17);
  ck("binding path metadata complete",I.actual.binding.subtree.truncated===false&&I.actual.binding.subtree.tree.filter(x=>x.type==="blob").length===20);
  const coreMap=Object.fromEntries(I.actual.core.subtree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const boundMap=Object.fromEntries(I.actual.binding.subtree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  for(const [name,e]of Object.entries(coreMap)){const r=I.files["current/"+name];ck("actual core whole leaf: "+name,r&&e.mode==="100644"&&r.pin.bytes===e.size&&r.pin.git_blob===e.sha&&r.commit===S);ck("binding preserves core leaf: "+name,eq(e,boundMap[name]));}
  for(const [name,e]of Object.entries(boundMap).filter(([n])=>n.startsWith("binding/"))){const r=I.files["current/"+name];ck("actual additive binding leaf: "+name,r&&e.mode==="100644"&&r.pin.bytes===e.size&&r.pin.git_blob===e.sha&&r.commit===B);}
  ck("complete manifest coverage",Object.keys(manifest.files).length===16&&Object.keys(coreMap).filter(x=>x!=="CORE_MANIFEST.json").every(x=>manifest.files[x]));
  for(const [name,x] of Object.entries(manifest.files))ck("core manifest pin: "+name,eq(H(C(name)),x));
  ck("source identity exact core/tree",binding.source_commit===S&&binding.source_tree===I.actual.core.commit.tree.sha&&binding.preparation_tree===I.actual.core.subtree.sha&&binding.source_parent===I.actual.core.commit.parents[0].sha);
  ck("bound contract current source/tree",contract.reviewed_source_commit===S&&contract.source_tree===binding.source_tree&&contract.source_binding_path===P+"/binding/ACTUAL_SOURCE_BINDING.json");
  ck("contract code pins",eq(contract.receiver_pin,H(receiver))&&eq(contract.validator_pin,H(validator))&&eq(contract.workflow_pin,H(workflow))&&eq(contract.prepared_plan_pin,H(C("RECEIVE_PLAN.json"))));
  ck("actual Git evidence identity",leaves.source_commit===S&&leaves.source_tree===binding.source_tree&&eq(leaves.source_git_commit,I.actual.core.commit));
  ck("complete source bindings",Object.keys(binding.whole_current_files).length===17&&Object.keys(leaves.leaves).length===17);
  for(const [name,o]of Object.entries(binding.whole_current_files)){ck("current immutable binding: "+name,origin("current/"+name,o));const l=leaves.leaves[name],e=coreMap[name];ck("actual-bound leaf agreement: "+name,l&&eq(pin(l),H(C(name)))&&l.path===o.path&&l.path_proof.at(-1).entry.sha===e.sha&&l.path_proof.at(-1).entry.size===e.size);let tree=binding.source_tree,ok=true;const parts=o.path.split("/");for(let i=0;i<l.path_proof.length;i++){const q=l.path_proof[i],tr=leaves.tree_metadata[q.tree],hit=tr?.tree.find(v=>v.path===parts[i]);if(q.tree!==tree||!hit||!eq(hit,q.entry)||tr.truncated!==false)ok=false;tree=q.entry.sha;}ck("complete actual path chain: "+name,ok&&l.path_proof.length===parts.length);}
  ck("Git evidence full pin",eq(binding.actual_git_leaves_pin,H(C("binding/ACTUAL_GIT_LEAVES.json"))));
  ck("current author excluded",binding.source_author==="Serotine134 /root/verification_access"&&contract.author===binding.source_author&&contract.two_distinct_non_author_reviewers_required===true&&I.config.reviewer!==contract.author);
  ck("receiver review schema",contract.report_schema==="p196-one-bundle-zero-arm-incoming-receiver-control-review-v1"&&contract.report_directory===P+"/control-reviews/");
  ck("unarmed source plan",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
  ck("exact source prefix and plan path",receiver.includes('PREFIX = "'+P+'"')&&receiver.includes('CONFIG = HERE / "RECEIVE_PLAN.json"'));
  ck("exact baseline derivative identity",delta.baseline.source_commit==="57f01e924b387b5a8b1930719652beffbb5bddb7"&&delta.baseline.author_final==="696330082b21b6310499394368447e1be51da0ad");
  function reversible(label,base,current,frames,count){ck(label+" frame count",frames.length===count);let x=base;for(const f of frames){ck(label+" forward occurrence "+f.id,n(x,f.before)===f.count);x=x.split(f.before).join(f.after);}ck(label+" complete forward bytes",x===current);for(const f of [...frames].reverse()){ck(label+" inverse occurrence "+f.id,n(x,f.after)===f.count);x=x.split(f.after).join(f.before);}ck(label+" complete inverse bytes",x===base);}
  reversible("receiver",F("baseline/receive_originals.py"),receiver,delta.receiver_frames,13);
  reversible("workflow",F("baseline/workflow_candidate.yml.txt"),workflow,delta.workflow_frames,2);
  ck("baseline/current full program pins",eq(H(F("baseline/receive_originals.py")),delta.baseline.receiver_pin)&&eq(H(receiver),delta.current_receiver_pin)&&eq(H(F("baseline/workflow_candidate.yml.txt")),delta.baseline.workflow_pin)&&eq(H(workflow),delta.current_workflow_pin));
  const oldBlocks=blocks(F("baseline/receive_originals.py")),newBlocks=blocks(receiver);
  ck("complete26 callable names",Object.keys(oldBlocks).length===26&&eq(Object.keys(oldBlocks),Object.keys(newBlocks))&&delta.callable_bindings.length===26);
  let literal=0;for(const x of delta.callable_bindings){ck("baseline callable full pin "+x.name,eq(H(oldBlocks[x.name]),x.before));ck("current callable full pin "+x.name,eq(H(newBlocks[x.name]),x.after));const same=oldBlocks[x.name]===newBlocks[x.name];ck("literal callable classification "+x.name,same===x.literal);if(same)literal++;}
  ck("22 literal / four changed callables",literal===22&&eq(delta.callable_bindings.filter(x=>!x.literal).map(x=>x.name),["review_gate","publish_group","publish_batch","main"]));
  ck("validator14690 literal",validator===F("baseline/validate_originals.py")&&H(validator).bytes===14690&&eq(H(validator),delta.literal_validator));
  ck("producer stage5290 literal",stage===F("baseline/NativeGate.stage.py.txt")&&H(stage).bytes===5290&&eq(H(stage),delta.literal_native_stage)&&n(native,stage)===1);
  for(const id of ["baseline-control:root95","baseline-control:serotine134"]){const r=J(id),d=delta.baseline_controls.find(x=>x.id===id);ck("historical baseline control "+id,origin(id,d)&&r.status==="PASS"&&r.source_commit===delta.baseline.source_commit&&r.checks_failed===0&&r.checks_passed===d.checks_passed);}


  ck("plan one case and exact order",plan.cases.length===1&&plan.cases[0].path==="cases/run-52385031878/CASE.json"&&eq(plan.module_order,[MOD]));
  ck("plan fixed1/5/10 counts",plan.group_count===1&&plan.selected_module_count===1&&plan.full_endpoint_count===5&&plan.selected_member_count===10);
  ck("plan current case complete pin",eq(plan.cases[0].pin,H(C(plan.cases[0].path))));
  ck("all9 plan inputs enumerated",Object.keys(plan.input_pins).length===9);
  for(const [name,x] of Object.entries(plan.input_pins))ck("executable input pin "+name,eq(H(C(name)),x));
  ck("plan current workflow exact",eq(plan.workflow_pin,H(workflow))&&plan.workflow_path===".github/workflows/research-serotine95-receive-zero-arm-incoming.yml");
  ck("case original identity",Object.entries(identity).every(([k,v])=>ca.original[k]===v)&&ca.original_source_packet_commit==="b6f003fd882dafd709f38e792815b65e7bc9beeb");
  ck("formal result exact current source and identity",result.source_core===ca.original_source_packet_commit&&eq(result.identity,identity));
  ck("formal result valid partial248",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.transcript_valid===true&&result.partial_acceptance_verified===true&&result.checks_passed===248&&result.checks_failed===0&&result.blockers.length===0);
  ck("saved result exact1/5/4 stage partition",result.accepted_module_count===1&&result.accepted_endpoint_count===5&&result.native_stage_count===4&&result.stages.length===4&&eq(result.verified_accepted_modules,[MOD]));
  ck("full original8/21/24/132 retained",eq(result.fixed_counts,{modules:8,endpoints:21,native_stages:24,retained_providers:132,prospective_modules:140})&&ca.original_scope.targets.length===8&&ca.original_scope.new_endpoint_count===21);
  ck("failed02 and six unattempted retained",eq(result.partition,ca.original_partition)&&eq(result.partition.accepted,[MOD])&&result.partition.failed.length===1&&result.partition.failed[0].endsWith(".ZeroArmHighSecondChainObstruction")&&result.partition.unattempted.length===6&&result.partition.incomplete_unaccepted.length===0);
  ck("no failed sorryAx acceptance",result.failed_stage_axiom_diagnostics.length===1&&result.failed_stage_axiom_diagnostics[0].contains_unapproved_axioms===true&&result.failed_stage_axiom_diagnostics[0].accepted===false&&result.accepted.every(x=>x.module===MOD));
  ck("partial versus full cohort explicitly separate",ca.full_cohort_acceptance_present===false&&result.full_cohort_native_acceptance===false&&result.all_selected_modules_admitted===false&&result.provider_retention_performed===false&&result.retained_provider_count===132);
  ck("complete saved accepted authority retained",eq(a.accepted_authority,result.accepted_authority)&&eq(ca.original_accepted_records,result.accepted)&&eq(p.accepted_record,result.accepted[0]));
  ck("one selected provider only",ca.providers.length===1&&p.module===MOD&&p.original_target_index===1&&p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
  ck("no premature received origin",result.accepted_authority[0].received_carrier===null&&a.status==="PARTIAL_NATIVE_ACCEPTANCE_RECEIVING_PENDING");
  ck("case132 context retained",ca.original_old_module_count===132&&a.original_old_module_count===132&&Object.keys(ca.expected_old_objects).length===132&&union.providers.length===132&&union.provider_count===132&&union.ready_provider_count===132);
  ck("complete historical object map agreement",eq(ca.expected_old_objects,a.expected_old_objects)&&eq(ca.expected_old_objects,result.complete_expected_old_objects));
  for(const row of union.providers){ck("historical132 object "+row.module,eq(pair(row.object),ca.expected_old_objects[row.module]));ck("historical source/object pair well formed "+row.module,[row.source,row.object].every(x=>Number.isSafeInteger(x.bytes)&&x.bytes>0&&/^[0-9a-f]{64}$/.test(x.sha256)));}
  ck("selected target excluded from old132",!union.providers.some(x=>x.module===MOD)&&!Object.prototype.hasOwnProperty.call(ca.expected_old_objects,MOD));
  ck("full scope literal saved activated bytes",C("cases/run-52385031878/ORIGINAL_SCOPE.json")===F("original_scope_origin")&&eq(ca.original_scope,J("original_scope_origin"))&&eq(ca.original_scope_pin,H(F("original_scope_origin"))));
  ck("scope source/status/old count",ca.original_scope.status==="FROZEN"&&ca.original_scope.source_commit===result.source_core&&ca.original_scope.old_module_count===132&&ca.original_scope.mode==="standalone-strict-compile-official-same-object-replay-expanded-type-and-axiom-audit");
  for(const k of ["result_origin","invocation_origin","original_metadata_origin","intake_origin","original_scope_origin","full_type_inventory_origin","provider_union_origin","current_controller_origin"])ck("input authority exact immutable "+k,origin(k,a[k]));
  ck("source/controller/union accepted pins",eq(result.accepted_authority[0].source_controller_pin,H(native))&&eq(result.accepted_authority[0].retained_provider_union_pin,H(F("provider_union_origin")))&&eq(result.provider_union_pin,H(F("provider_union_origin"))));
  ck("source/audit/genuine authority origins",origin("accepted_source_authority",p.source_authority)&&origin("accepted_audit_authority",p.audit_authority)&&origin("accepted_genuine_authority",result.accepted_authority[0].source_review));


  const source=C("cases/run-52385031878/sources/ZeroArmIncomingObstructions.lean.txt"),audit=C("cases/run-52385031878/audits/ZeroArmIncomingObstructions.lean.txt");
  ck("accepted source copy literal",source===F("accepted_source_authority")&&eq(H(source),p.source)&&eq(p.source_authority,result.accepted_authority[0].source_origin));
  ck("accepted original audit copy literal",audit===F("accepted_audit_authority")&&eq(H(audit),p.audit)&&eq(p.audit_authority,result.accepted_authority[0].audit_origin));
  ck("accepted source/genuine schema and string origins",genuine.schema==="p196-independent-source-api-review-v1"&&genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&genuine.source_origin===p.source_authority.commit&&genuine.audit_origin===p.audit_authority.commit&&genuine.source.path===p.source_authority.path&&genuine.audit.path===p.audit_authority.path);
  ck("selected inventory exact one/five",inv.new_module_count===1&&inv.new_endpoint_count===5&&inv.modules.length===1&&types.module===MOD&&p.endpoints.length===5);
  ck("selected inventory exact original subset",eq(types,full.modules.find(x=>x.module===MOD))&&eq(types,p.full_type)&&eq(types,result.accepted_authority[0].full_type_inventory)&&eq(full,result.full_type_inventory));
  ck("four full/raw map keys complete",["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>eq(Object.keys(types[k]).sort(),[...p.endpoints].sort())));
  const examples=[...audit.matchAll(/^example([\s\S]*?)\s*:=\s*([^\n]+)\n([^\n]+)/gm)];
  ck("five complete imported examples",examples.length===5&&genuine.explicit_imported_types===5&&p.accepted_record.explicit_imported_types===5);
  for(let i=0;i<p.endpoints.length;i++){const ep=p.endpoints[i],short=ep.split(".").at(-1),pos=source.indexOf("theorem "+short),start=pos+("theorem "+short).length,end=source.indexOf(":=",start),raw=source.slice(start,end);
    ck("full theorem raw extraction "+short,pos>=0&&raw===types.raw_public_types[ep]);
    ck("full theorem trimmed extraction "+short,raw.trim()===types.full_public_types[ep]);
    for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("genuine "+k+" "+short,genuine[k][ep]===types[k][ep]);
    ck("source/audit complete type identity "+short,types.raw_public_types[ep]===types.raw_expanded_types[ep]&&types.full_public_types[ep]===types.full_expanded_types[ep]&&examples[i][1].trim()===types.full_expanded_types[ep]);
    const caller=examples[i][3].trim().split(/\s+/);
    ck("explicit audit endpoint/callers "+short,examples[i][2].trim()===ep&&eq(caller,types.argument_order[ep])&&caller.length===types.explicit_argument_counts[ep]&&eq(caller,genuine.argument_order[ep]));
    ck("source print endpoint "+short,source.includes("#print axioms "+ep)||source.includes("#print axioms "+short));
    ck("audit full print endpoint "+short,audit.includes("#print axioms "+ep));
    const axs=p.accepted_record.observed_axioms[ep];
    ck("accepted standard axioms "+short,Array.isArray(axs)&&new Set(axs).size===axs.length&&axs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  }
  const imports=[...source.matchAll(/^import\s+([^\n]+)$/gm)].map(x=>x[1].trim());
  ck("exact two direct imports",eq(imports,p.imports)&&eq(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&eq(Object.keys(p.direct_dependency_pins),imports));
  for(const dep of imports){const row=union.providers.find(x=>x.module===dep);ck("direct original source/object identity "+dep,!!row&&eq(p.direct_dependency_pins[dep],{source:pair(row.source),object:pair(row.object)}));}
  ck("exact accepted object pin",eq(p.object,{bytes:1370544,sha256:"988ebf0efa866bf4b5ea5918a54901139142c9c0cdb68eba4aa6a044d7a36148"})&&eq(p.object,result.accepted_authority[0].object));
  ck("accepted trace/key absent",p.accepted_record.trace===null&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.canonical_verifier_invoked===false&&p.accepted_record.ledger_written===false);
  ck("literal accepted no proof replay credit",p.accepted_record.old_module_builds===0&&p.accepted_record.old_module_replays===0&&p.accepted_record.old_mathematical_credit===0);
  ck("saved metadata actual run job attempt",eq(J("original_metadata_origin"),result.original_metadata)&&J("original_metadata_origin").run.id===identity.run_id&&J("original_metadata_origin").job.id===identity.job_id&&J("original_metadata_origin").run.event==="push"&&J("original_metadata_origin").run.run_attempt===1);
  ck("external original and parser closed",call.original_requests===1&&call.parser_invocations===1&&call.original_latch==="CLOSED"&&call.parser_latch==="CLOSED"&&eq(call.identity,identity)&&call.checks_passed===248&&call.checks_failed===0);
  ck("case closed original/parser latches",ca.original_terminal_latch==="CLOSED_SPENT1"&&ca.saved_parser_latch==="CLOSED_SPENT1");
  ck("current future archive latch only",eq({owner:ca.archive_latch.owner,state:ca.archive_latch.state,requests:ca.archive_latch.requests,maximum_requests:ca.archive_latch.maximum_requests},{owner:"Root95",state:"UNREQUESTED0",requests:0,maximum_requests:1}));
  ck("intake receipt historic then parser completed",J("intake_origin").status==="ORIGINAL_SAVED_PARSER_PENDING"&&J("intake_origin").parser_invocations===0&&call.parser_invocations===1&&eq(J("intake_origin").identity,call.identity));
  ck("external and pure function counters not conflated",result.original_endpoint_requests===0&&result.actual_original_invocation_claimed_by_this_source===false&&a.external_accounting.original_acquisitions===1&&a.external_accounting.wrapper_entries===1&&a.external_accounting.generic_validator_entries===1);


  const artifact=CJ("ARTIFACT_METADATA.json"),original=ca.original,L=ca.limits;
  ck("exact artifact id/name/digest",original.artifact_id===18086283657&&original.artifact_name==="serotine95-affine-nine-consumers-bundle-52385031878-1"&&artifact.selected_artifact.id===original.artifact_id&&artifact.selected_artifact.name===original.artifact_name&&artifact.selected_artifact.digest==="sha256:"+original.zip_sha256);
  ck("outer ZIP exact length/hash",original.zip_bytes===9489453&&original.zip_sha256==="89d7270c777193ca7e0428d98d6ac328c5db9e26031018d1f569c79726641cdd"&&artifact.selected_artifact.size_in_bytes===original.zip_bytes);
  ck("inner tar exact length/hash",original.tar_bytes===9512761&&original.tar_sha256==="5ce92742f0a71c3473276283046c568c38d41cd094303014c42a3b9c6caeda0f"&&original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&eq(result.original_inner_bundle,{member:original.tar_member,bytes:original.tar_bytes,sha256:original.tar_sha256,mode:"standalone"}));
  ck("all artifact binding copies literal",eq(artifact.inner_bundle,original)&&eq(a.inner_bundle,original)&&eq(artifact.selected_artifact,a.selected_artifact));
  ck("artifact metadata author attribution",artifact.status==="ROOT_METADATA_HANDOFF_NO_PAYLOAD_READ"&&artifact.payload_requests_by_author===0&&a.author_accounting.artifact_metadata_requests===0);
  ck("exact archive caps",L.max_zip_bytes===original.zip_bytes&&L.max_zip_uncompressed_bytes===original.tar_bytes&&L.max_tar_gzip_bytes===original.tar_bytes&&L.max_zip_members===32&&L.max_tar_members===4096&&L.max_total_uncompressed_bytes===134217728);
  ck("metadata/object caps",L.max_metadata_bytes===1048576&&L.max_object_bytes===p.object.bytes);
  const shared={dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"};
  ck("exact shared member paths",eq(ca.shared_member_paths,shared));
  const path=MOD.replaceAll(".","/"),memberPaths={source:"actual-target-files/"+path+".lean",object:"actual-target-files/"+path+".olean",audit:"original-target-inputs/"+MOD+"/audit.lean.txt",accepted_record:"accepted-modules/"+MOD+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
  ck("seven exact accepted member paths",eq(p.member_paths,memberPaths));
  const allPaths=[...Object.values(shared),...Object.values(memberPaths)];
  ck("ten unique safe selected paths",new Set(allPaths).size===10&&ca.selected_member_count===10&&allPaths.every(x=>!x.startsWith("/")&&!x.includes("\\")&&!x.split("/").some(y=>y===".."||y==="."||y==="")));
  ck("whole original record serializer",sb.original_record_function.text==='def record(name,value):\n    put(EVIDENCE/relative(name),(json.dumps(value,indent=2,sort_keys=True)+"\\n").encode())\n\n'&&n(native,sb.original_record_function.text)===1&&eq(H(sb.original_record_function.text),sb.original_record_function.pin));
  ck("three receipt inventories",p.saved_stage_records.length===3&&p.accepted_record.stage_receipts.length===3&&sb.serialized_record_pins.length===3&&sb.bindings.length===3&&sb.modules.length===1&&sb.modules[0]===MOD);
  ck("complete accepted receipt list",eq(sb.accepted_receipts,p.accepted_record.stage_receipts)&&eq(sb.bindings,result.stage_record_bindings.slice(0,3)));
  ck("original stage source authority",origin("current_controller_origin",sb.original_stage)&&eq(sb.original_stage.extracted_pin,H(stage)));
  const sourceMap=Object.fromEntries(ca.original_scope.targets.map(x=>[x.module,x.source_sha256])),emptyMap=Object.fromEntries(ca.original_scope.targets.map(x=>[x.module,null])),afterMap={...emptyMap,[MOD]:p.object};
  const receipts=["compile","replay","audit"];
  let selectedKnown=p.source.bytes+p.audit.bytes+p.object.bytes;
  for(let i=0;i<3;i++){const kind=receipts[i],s=p.saved_stage_records[i],name="01-"+kind,raw=pyjson(s),hp=H(raw),rr=p.accepted_record.stage_receipts[i],fromResult={...result.stages[i]};delete fromResult.name;
    ck("saved stage literal result "+kind,eq(s,fromResult)&&eq(Object.keys(s).sort(),[...sb.saved_stage_record_keys].sort()));
    ck("stage full serialization pin "+kind,eq(hp,pin(sb.serialized_record_pins[i]))&&rr.sha256===hp.sha256&&rr.name===name&&rr.status==="PASS"&&sb.bindings[i].receipt_sha256===hp.sha256);
    ck("stage accepted flags "+kind,s.kind===kind&&s.module===MOD&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
    ck("stage complete eight-source maps "+kind,eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap));
    ck("stage same-object complete map "+kind,eq(s.object_hashes_before,i===0?emptyMap:afterMap)&&eq(s.object_hashes_after,afterMap));
    ck("stage context and dependency objects "+kind,s.dependency_context_sha256===ca.dependency_context_sha256&&eq(s.direct_dependency_bindings,Object.fromEntries(imports.map(dep=>[dep,p.direct_dependency_pins[dep].object]))));
    const lean=s.environment.LEAN_SYSROOT+"/bin/lean",checker=p.accepted_record.checker.path,cmd=i===0?[lean,...ca.runtime.flags,"-o",path+".olean",path+".lean"]:i===1?[checker,"-v",MOD]:[lean,...ca.runtime.flags,"ImportedAudit1.lean"];
    ck("stage official command and cwd "+kind,eq(s.command,cmd)&&s.cwd===ca.runtime.context_path);
    ck("stage environment limits "+kind,s.environment.LEAN_PATH===ca.runtime.context_path&&s.environment.LC_ALL==="C"&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>s.environment[k]==="1"));
    ck("stage resource and bounded clocks "+kind,s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&Number.isSafeInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&[s.elapsed_seconds,s.aggregate_wall_seconds].every(x=>Number.isFinite(x)&&x>=0&&x<=1200));
    ck("stage observed axioms preserved "+kind,i===1?eq(sb.bindings[i].observed_axioms,{}):eq(sb.bindings[i].observed_axioms,p.accepted_record.observed_axioms));
    selectedKnown+=hp.bytes;
  }
  const acceptedPin=H(pyjson(p.accepted_record));selectedKnown+=acceptedPin.bytes;
  ck("complete accepted record serialization",eq(acceptedPin,pin(sb.serialized_accepted_record_pins[0]))&&sb.serialized_accepted_record_pins[0].module===MOD);
  ck("measured aggregate cap derivation",selectedKnown===1406553&&L.max_selected_total_bytes===selectedKnown+3*1048576&&L.max_selected_total_bytes===4552281);
  ck("context/checker/runtime pins",ca.dependency_context_sha256===p.accepted_record.dependency_context_sha256&&ca.dependency_context_sha256===result.accepted_authority[0].dependency_context_sha256&&ca.runtime.checker_sha256===p.accepted_record.checker.sha256&&ca.runtime.checker_sha256===result.declared_checker_sha256);
  ck("literal strict native flags and limits",eq(ca.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&native.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&native.includes("CAP=8*1024**3")&&native.includes("BUDGET=1200"));


  const protocol=[
    ["persist-before-transfer","receive",'group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})'],
    ["single-batch-request-cap","receive",'require(STATE["original_download_requests"] <= 1, "Batch original request cap")'],
    ["one-zip-call","receive",'with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:'],
    ["outer-exact-bytes-hash","receive",'require(len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"], "Actual original ZIP pin")'],
    ["inner-exact-bytes-hash","receive",'require(len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"], "Actual raw tar.gz pin")'],
    ["single-inner-member","receive",'require(len(regular) == 1 and regular[0].filename == original["tar_member"] and regular[0].file_size == original["tar_bytes"], "Single exact raw bundle member")'],
    ["zip-duplicate-reject","receive",'require(len({item.filename for item in infos}) == len(infos), "Duplicate ZIP name")'],
    ["tar-regular-nonsparse","receive",'require(item.isfile() and not item.issparse() and not item.linkname, "Only regular nonsparse tar members")'],
    ["tar-bounds","receive",'require(type(item.size) is int and item.size >= 0 and item.offset_data + item.size <= uncompressed_size, "Tar member bounds")'],
    ["exact-selected-set","receive",'require(set(members) == set(wanted), "Every exact selected original member required")'],
    ["selected-total-bound","receive",'require(selected_total <= limits["max_selected_total_bytes"], "Selected aggregate cap")'],
    ["verified-before-publication","receive",'verified = validator.validate_original_members(case, members)'],
    ["per-module-receipts-validation","receive",'"original_stage_receipts": 3 * len(verified)'],
    ["per-module-receipts-descriptor","publish_group",'"original_stage_receipts": 3 * len(verified)'],
    ["exact-three-batch-receipts","publish_batch",'"original_stage_receipts": 3,'],
    ["closed-once-group","publish_batch",'all(row["status"] == "CLOSED_VERIFIED_PUBLISHED" and row["original_download_requests"] == 1'],
    ["source-pin-actual-git","review_gate",'require(git_show(source, PREFIX + "/" + name) == raw, "Actual reviewed code differs")'],
    ["six-activation-fields","review_gate",'changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'],
    ["current-review-full-pin","review_gate",'require(pins(raw) == expected["pin"], "Current report full pin")'],
    ["current-author-exclusion","review_gate",'require(report["reviewer"] != "Serotine134 /root/verification_access", "Author cannot supply an independent control")'],
    ["two-distinct-controls","review_gate",'require(len(reviewers) == 2, "Distinct Root and independent controls")'],
    ["closed-native-original-parser","review_gate",'require(case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1", "Original terminal/parser remain closed")'],
    ["archive-unrequested-only","review_gate",'case["archive_latch"]["requests"] == 0 and case["archive_latch"]["maximum_requests"] == 1'],
    ["no-existing-output","review_gate",'require(tree_lookup(commit["tree"]["sha"], config["output_prefix"], {}) is None,'],
    ["no-other-active-workflow","review_gate",'require(not (ROOT / relative(name)).exists(), "Another native/receiving workflow is still active")'],
    ["metadata-live-artifact","verify_original_metadata",'and artifact["expired"] is False, "Original artifact identity")'],
    ["metadata-live-zip","verify_original_metadata",'require(artifact["size_in_bytes"] == original["zip_bytes"] and artifact["digest"] =='],
    ["metadata-live-run","verify_original_metadata",'run["run_attempt"] == original["run_attempt"] == 1'],
    ["metadata-live-job","verify_original_metadata",'require(len(selected) == 1 and selected[0]["run_id"] == original["run_id"] and'],
    ["api-operation-allowlist","api",'(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))'],
    ["anonymous-redirect-no-token","api",'anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})'],
    ["https-allowed-redirect","api",'require(parsed.scheme == "https" and allowed and not parsed.username and not parsed.password and parsed.port in (None, 443), "Invalid signed artifact destination")'],
    ["submitted-once-before-post","api",'"status": "SUBMITTED_ONCE"'],
    ["publication-no-overwrite","publish_files",'require(tree_lookup(base_tree, path, cache) is None, "Receiving publication would overwrite")'],
    ["publication-exact-prefix","publish_files",'require(path.startswith(prefix + "/"), "Publication outside exact receiving prefix")'],
    ["publication-actual-ancestry","publish_files",'require(actual["tree"]["sha"] == tree["sha"] and [p["sha"] for p in actual["parents"]] == [parent], "Actual publication ancestry")'],
    ["publication-actual-leaf","publish_files",'leaf["sha"] == pins(raw)["git_blob"] and leaf["size"] == len(raw), "Actual receiving leaf metadata")'],
    ["one-entrypoint-no-retry","main",'require(not OUT.exists() and not OUT.is_symlink(), "Existing receiving directory; no retry")'],
    ["failure-state-no-retry","main",'STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"'],
    ["failure-retains-acquired-bytes","main",'for name, key in (("ORIGINAL_ARTIFACT.zip", "retained_zip"), ("ORIGINAL_BUNDLE.tar.gz", "retained_tar_gzip")):']
  ];
  for(const [id,fn,text]of protocol)ck("current protocol guard "+id,newBlocks[fn].includes(text));
  const recv=newBlocks.receive;
  ck("latch persisted before sole archive call",recv.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<recv.indexOf('record_state()')&&recv.indexOf('record_state()')<recv.indexOf('with api("actions/artifacts/"'));
  ck("two multiplicative receipt formulas only",n(receiver,'"original_stage_receipts": 3 * len(verified)')===2&&n(receiver,'"original_stage_receipts": 3,')===1);
  ck("no executable native/replay/transcript operation",!receiver.includes("subprocess.Popen")&&!receiver.includes("subprocess.run")&&!receiver.includes("/logs")&&!receiver.includes("gh run")&&!receiver.includes('api("git/refs')&&n(receiver,"subprocess.check_output(")===2);
  ck("only exact original API ids",receiver.includes("ORIGINAL_IDS = ((52385031878, 18086283657),)")&&!receiver.includes("52362779322")&&!receiver.includes("18077828936"));
  ck("current schemas aligned",receiver.includes(plan.schema)&&receiver.includes(contract.report_schema)&&receiver.includes(plan.batch_schema)&&receiver.includes(plan.descriptor_schema));
  ck("case/plan outputs aligned",ca.output_prefix===plan.output_prefix+"/run-52385031878"&&plan.output_prefix==="research/checkpoints/serotine95-received-zero-arm-incoming-original");
  ck("workflow current prefix everywhere",n(workflow,P)===4&&!workflow.includes("receive-upper-fourth-original"));
  ck("workflow current branch and one push",workflow.includes("branches: ["+plan.branch+"]")&&workflow.includes("  push:")&&!workflow.includes("workflow_dispatch"));
  ck("workflow limited token permissions",workflow.includes("  contents: write\n  actions: read")&&workflow.includes("persist-credentials: false"));
  ck("workflow bounded execution",workflow.includes("timeout-minutes: 12")&&workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -t 180")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600"));
  ck("workflow evidence retained on failure",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("retention-days: 90")&&workflow.includes("cancel-in-progress: false"));
  const vguards=[
    'require(record == provider["accepted_record"] == accepted[module], "Literal saved accepted record")',
    'require(record["endpoints"] == provider["endpoints"] == provider["full_type"]["endpoints"]',
    'all(len(values) == len(set(values)) and set(values) <= ALLOWED',
    'require(stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes, "Whole original source map")',
    'require(stage["object_hashes_before"] == (before if kind == "compile" else after)',
    'require(stage == saved[0], "Complete saved stage metadata equality")',
    'require(sha(context_raw) == case["dependency_context_sha256"], "Exact complete historical context hash")',
    'require(dep in available and available[dep] == provider["direct_dependency_pins"][dep], "Direct accepted dependency identity")',
    'require(stage["command"] == command and stage["cwd"] == runtime["context_path"], "Official original command")',
    'require(record["trace"] is None and record["canonical_replay_key"] is None',
    'require(len(receipts) == 3, "Three original stages")',
    'require(list(verified) == [row["module"] for row in case["providers"]], "Exact selected order")'
  ];
  vguards.forEach((x,i)=>ck("literal validator semantic guard "+i,validator.includes(x)));
  ck("no author or parser execution by reviewer",Object.values(I.actions).every(x=>x===0));


  const af=I.actual.author_final,ar=J("author/author_checks/AUTHOR_REPORT.json"),receipt=J("author/author_checks/PUBLICATION_READBACK.json"),am=J("author/author_checks/INPUTS_MANIFEST.json");
  ck("actual author-final exact identity",af.commit.sha===I.config.author_final&&af.commit.sha==="b8c9a6f1cd2295e2cfc76e53f89a94dbcd57311a"&&af.commit.tree.sha==="0092ea23445fb43c90b2b988bbe3e5add295002b");
  ck("actual author-final publication subtree",af.subtree.sha==="f2b7d650dd622bfd533778c3a0ff0003d6753234"&&af.subtree.truncated===false&&af.subtree.tree.filter(x=>x.type==="blob").length===41);
  const finalMap=Object.fromEntries(af.subtree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  for(const [name,e]of Object.entries(boundMap))ck("author seal retains current source/binding "+name,eq(e,finalMap[name]));
  for(const name of ["AUTHOR_REPORT.json","PUBLICATION_READBACK.json","INPUTS_MANIFEST.json"]){const ref=I.files["author/author_checks/"+name],e=finalMap["author_checks/"+name];ck("whole actual author documentary leaf "+name,e?.mode==="100644"&&e.sha===ref.pin.git_blob&&e.size===ref.pin.bytes);}
  const returned=I.actual.author_ancestry["52fc63c7055e60b097e55778f768f5191cb47c76"],author=I.actual.author_ancestry["22765a761d28d59edb2c30d0da28afd6842b0e13"];
  ck("actual completed author ancestry",eq(af.commit.parents.map(x=>x.sha),[returned.sha])&&eq(returned.parents.map(x=>x.sha),[author.sha])&&eq(author.parents.map(x=>x.sha),[B]));
  ck("author source/binding exact current",ar.source_commit===S&&ar.binding_commit===B&&ar.source_tree===binding.source_tree&&ar.binding_tree===I.actual.binding.commit.tree.sha&&ar.source_prefix===P);
  ck("author evidence attribution only",ar.author===contract.author&&ar.current_source_checks.passed===390&&ar.current_source_checks.failed===0&&ar.current_binding_checks.passed===76&&ar.current_binding_checks.failed===0);
  ck("author returned499 separately attributed",ar.returned_reproduction.checks_passed===499&&ar.returned_reproduction.checks_failed===0&&ar.returned_reproduction.source===390&&ar.returned_reproduction.binding===76&&ar.returned_reproduction.reference_hashes===33);
  ck("author complete-input manifest disclosure",am.complete_reference_count===33&&am.complete_reference_bytes===2248291&&am.parts.length===8&&eq(am.input_pin,ar.complete_input_pin));
  ck("author receipt runtime unchanged",receipt.source_commit===S&&receipt.binding_commit===B&&receipt.source_changes_after_core===0&&receipt.current_files_before_receipt===40&&receipt.publication_versions_before_receipt===41&&eq(receipt.scope,scope));
  ck("author receipt actual commits",receipt.author_commit===author.sha&&receipt.author_tree===author.tree.sha&&receipt.returned_commit===returned.sha&&receipt.returned_tree===returned.tree.sha);
  ck("author observer corrections disclosed not candidate",receipt.observer_correction.candidate_changed===false&&receipt.observer_correction.initial.checks_failed===5&&ar.source_corrections===0);
  ck("reviewer prior baseline and compatibility roles disclosed",contract.baseline_receiver_author==="Native117 /root/native117_retry"&&I.config.reviewer==="/root/native117_retry"&&contract.author!==I.config.reviewer);
  const resultOut={schema:"p196-native117-current-receiver-checks-v1",source_commit:S,binding_commit:B,author_final:I.config.author_final,scope,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Independent current source/data/control checks only. No candidate Python, validator, native process, original transcript/parser, archive, opaque body or prior author suite was executed."};
  return resultOut;
};
