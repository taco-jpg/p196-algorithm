function checkReceiverPacket(I,H){
 const checks=[];const ck=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const F=I.files, P=JSON.parse(F["RECEIVE_PLAN.json"]), E=JSON.parse(F["EXTRA_PROVIDER_RESTORATION_PLAN.json"]);
 const U=JSON.parse(F["PROVIDER_UNION.json"]), A=JSON.parse(F["SAVED_PARTIAL_ACCEPTANCES.json"]), S=JSON.parse(F["SAVED_FROZEN_SCOPE.json"]);
 const X=JSON.parse(F["SAVED_ORIGINAL_ACCESS.json"]), M=JSON.parse(F["SAVED_ARTIFACT_METADATA.json"]);
 const R=F["receive_three.py"], G=F["restore_received_git3.py"], W=F["workflow_candidate.yml.txt"];
 const modules=E.providers.map(x=>x.module);
 ck("actual core sole actual EIGHT retirement parent",I.core_metadata.sha===I.source_commit&&eq(I.core_metadata.parents.map(x=>x.sha),[I.parent_metadata.sha]));
 ck("actual root tree bound",I.core_metadata.tree.sha===I.core_tree);
 ck("exact14 additions within new research prefix",I.delta.length===14&&I.delta.every(x=>x.status==="added"&&x.path.startsWith(I.prefix+"/")));
 ck("all14 complete source readbacks",I.readbacks.length===14&&I.readbacks.every(x=>H(F[x.path]).git_blob===x.git_blob&&H(F[x.path]).sha256===x.sha256&&H(F[x.path]).bytes===x.bytes));
 const manifest=JSON.parse(F["SOURCE_FILE_PINS.json"]);
 ck("source core manifest excludes only itself",Object.keys(manifest.files).length===13&&manifest.self_excluded===true);
 for(const [name,pin] of Object.entries(manifest.files))ck("whole source-core pin "+name,eq(H(F[name]),pin));
 ck("prepared receiver remains unarmed",P.status==="PREPARED_NOT_AUTHORIZED_TO_RUN"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 ck("installer remains blocked pending actual receiving",E.status==="PREPARED_AWAITING_VERIFIED_RECEIVING"&&E.carrier===null&&E.descriptor_origin===null&&E.shared_members===null&&E.providers.every(x=>x.members===null));
 ck("six exact activation binding fields enforced",R.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 for(const [name,pin] of Object.entries(P.input_pins))ck("pinned immutable receiver input "+name,eq(H(F[name]),pin));
 ck("restorer pin in receiver plan",eq(P.restorer_pin,H(G)));
 ck("workflow pin in receiver plan",P.workflow_sha256===H(W).sha256);
 ck("embedded prepared installer plan pin",G.includes("PLAN_PIN = "+JSON.stringify(H(F["EXTRA_PROVIDER_RESTORATION_PLAN.json"]))+"\n"));
 ck("embedded exact base91 union pin",G.includes("BASE_UNION_PIN = "+JSON.stringify(H(F["PROVIDER_UNION.json"]))+"\n")&&eq(E.base_union_pin,H(F["PROVIDER_UNION.json"])));
 ck("only earlier NINE identity",eq(A.identity,{head:E.original.head,run_id:E.original.run_id,job_id:E.original.job_id,run_attempt:E.original.run_attempt})&&E.original.run_id===52115152059&&E.original.job_id===161146927915);
 ck("current original target cardinality preserved",S.new_module_count===9&&S.new_endpoint_count===9&&S.new_native_stages===27&&S.old_module_count===91);
 ck("saved partial outcome remains exact",A.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&A.checks_passed===414&&A.checks_failed===0&&A.partition.accepted.length===3&&A.partition.failed.length===1&&A.partition.unattempted.length===5);
 ck("failed/unattempted partition literal",eq(E.original_partition,A.partition)&&eq(modules,A.partition.accepted));
 ck("terminal/parser closed; original archives unrequested",X.original_terminal.state==="CLOSED_SPENT1"&&X.saved_parser.state==="CLOSED_SPENT1"&&X.archive_requests===0);
 ck("terminal remains pin-only",eq(E.original_terminal_pin,X.original_terminal.pin)&&!Object.keys(F).some(k=>/TERMINAL|PARSER_INPUT|\.log$/.test(k)));
 const artifact=M.artifacts.filter(x=>x.id===17978452969);
 ck("one selected original artifact metadata",artifact.length===1&&artifact[0].size_in_bytes===E.original.zip_bytes&&artifact[0].digest==="sha256:"+E.original.zip_sha256&&artifact[0].workflow_run.head_sha===E.original.head);
 ck("exact raw tar supplied Root pin",E.original.tar_bytes===8767935&&E.original.tar_sha256==="8bae01d2005f1c7b6c119eaaaf6706f1def7266fa76ec2a82da0ae973b350ced"&&E.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz");
 ck("original collector confirms exact bundle path",I.original_producer.body.includes('bundle=TEMP/"r95-affine-nine-consumers-evidence.tar.gz"')&&I.original_workflow.body.includes("/r95-affine-nine-consumers-evidence.tar.gz"));
 ck("saved original scope whole-byte exact",I.actual_original_scope===F["SAVED_FROZEN_SCOPE.json"]);
 ck("original producer full source pin",eq(H(I.original_producer.body),I.original_producer.pin));
 ck("original workflow full source pin",eq(H(I.original_workflow.body),I.original_workflow.pin));
 ck("old receiver reference without current approval",eq(H(I.prior_receiver.body),I.prior_receiver.pin)&&I.operations.original_requests===0&&I.operations.python_execution===false);
 ck("base91 and old6/111 retained",U.provider_count===91&&U.legacy_module_count===6&&U.legacy_graft_count===111&&U.providers.length===91&&eq(U.order,U.providers.map(x=>x.module)));
 const available=new Map(U.providers.map(x=>[x.module,x])), memberNames=[...Object.values(E.shared_member_paths)];
 E.providers.forEach((p,i)=>{
  const t=S.targets[i], a=A.original_full_receipts[i];
  ck("selected module order "+i,p.module===t.module&&p.module===a.module);
  ck("complete original accepted record "+i,eq(p.accepted_record,a));
  ck("source original pin "+i,eq(p.source,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  ck("audit original authority "+i,eq(p.audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&eq(p.audit_origin,{commit:t.audit_origin_commit,path:t.audit_origin_path}));
  ck("object exact accepted bytes/hash "+i,eq(p.object,a.object)&&p.object.bytes>0&&p.object.bytes<=2097152);
  ck("one full original endpoint "+i,a.explicit_imported_types===1&&a.endpoints.length===1&&eq(p.endpoints,t.endpoints));
  ck("null original keys and trace "+i,a.trace===null&&a.canonical_replay_key===null&&p.accepted_key===null&&a.canonical_verifier_invoked===false&&a.ledger_written===false);
  ck("topological selected imports "+i,eq(p.imports,t.imports)&&p.imports.every(x=>available.has(x))&&!available.has(p.module));
  ck("three exact PASS stage pins "+i,a.stage_receipts.length===3&&a.stage_receipts.every((r,j)=>r.name===String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][j]&&r.status==="PASS"&&/^[a-f0-9]{64}$/.test(r.sha256)));
  ck("shared original context "+i,a.dependency_context_sha256===E.dependency_context_sha256);
  ck("accepted source packet "+i,a.original_source_packet_commit===S.source_commit&&a.source_commit===E.original.head);
  for(const n of Object.values(p.member_paths))memberNames.push(n);
  available.set(p.module,p);
 });
 ck("exact24 unique selected member paths",memberNames.length===24&&new Set(memberNames).size===24);
 ck("OffDiagonal imports both earlier selected objects",E.providers[2].imports.includes(modules[0])&&E.providers[2].imports.includes(modules[1])&&!U.order.includes(modules[0])&&!U.order.includes(modules[1]));
 ck("exact91 to94 and182 to188 interface",E.provider_count_before===91&&E.provider_count_after===94&&E.extra_provider_count===3&&E.source_object_files_before===182&&E.source_object_files_added===6&&E.source_object_files_after===188&&available.size===94);
 const requirements=[
 ["fixed topological Python order",G.indexOf('"'+modules[0]+'"')<G.indexOf('"'+modules[1]+'"')&&G.indexOf('"'+modules[1]+'"')<G.indexOf('"'+modules[2]+'"')],
 ["installer has no network/process imports",!/^import .*(urllib|subprocess|socket|requests)/m.test(G)],
 ["installer requires current descriptor",G.includes('descriptor["status"] == "VERIFIED"')&&G.includes('plan["status"] == "VERIFIED_RECEIVED_MEMBERS"')],
 ["original record equality",G.includes('record == provider["accepted_record"]')],
 ["all original source maps and objects retained",G.includes('stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes')&&G.includes('stage["object_hashes_before"] == (before if kind == "compile" else after)')],
 ["original stage direct dependencies use ordered available map",G.includes('stage["direct_dependency_bindings"][dep] == available[dep]["object"]')&&G.includes('available[module] = verified[module]')],
 ["original stage flags and official commands verified",G.includes('stage["command"] == command')&&G.includes('stage["address_space_limit_bytes"] == runtime["address_space_limit_bytes"]')],
 ["null canonical authority preserved",G.includes('record["canonical_replay_key"] is None')&&G.includes('record["trace"] is None')],
 ["actual installer dependency bytes checked",G.includes('pair_pin(pins(path.read_bytes())) == selected[role]')],
 ["installed output readback and readonly mode",G.includes('path.chmod(0o444)')&&G.includes('pair_pin(pins(path.read_bytes())) == output[module][role]')],
 ["no overwrite or symlink destinations",G.includes('not path.exists() and not path.is_symlink()')&&G.includes('not any(parent.is_symlink() for parent in path.parents)')],
 ["existing91 result and file count required",G.includes('base_result["source_object_files"] == 182')&&G.includes('base_result["provider_count"] == 91')],
 ["output exact six files and agreed status",G.includes('"source_object_files": 6')&&G.includes('"VERIFIED_RECEIVED_GIT3_DATA_ONLY"')],
 ["duplicate JSON rejected in both programs",G.includes('"Duplicate JSON key"')&&R.includes('"Duplicate JSON key"')],
 ["one actual ZIP call",R.split('with api("actions/artifacts/17978452969/zip", original_redirect=True)').length===2],
 ["no credential forwarding to redirect",R.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')],
 ["no automatic redirect handler",R.includes('class NoRedirect')&&R.includes('return None')],
 ["ZIP persisted before verification",R.indexOf('copy_bounded(stream, archive_path')<R.indexOf('"Actual original ZIP pin"')],
 ["raw tar persisted before verification",R.indexOf('copy_bounded(stream, tar_path')<R.indexOf('"Actual raw tar.gz pin"')],
 ["bounded decompression before tar parse",R.includes('copy_bounded(stream, unpacked, limits["max_total_uncompressed_bytes"])')],
 ["duplicate archive names and regular types guarded",R.includes('"Duplicate ZIP name"')&&R.includes('"Duplicate tar member"')&&R.includes('item.isfile() and not item.issparse() and not item.linkname')],
 ["selected exact24 verified before publication",R.indexOf('validator.validate_original_members(expected, members, union)')<R.indexOf('def publish(config')],
 ["receiver never invokes restorer entry",!R.includes('.restore(')&&R.includes('validator.validate_original_members')],
 ["actual publication metadata and leaves checked",R.includes('"Actual publication ancestry"')&&R.includes('"Actual receiving leaf metadata"')],
 ["source pin binding exact inverse",R.includes('"Exact installer pin inverse"')&&R.includes('"all_other_program_bytes_unchanged": True')],
 ["only two subprocess call sites, both Git reads",R.split("subprocess.check_output(").length===3&&R.includes('["git", "show"')&&R.includes('["git", "rev-parse", "HEAD"]')],
 ["both non-author current controls",R.includes('len(reviewers) == 2')&&R.includes('report["reviewer"] != "R134 / verification_access"')],
 ["Root attempt1 push scope",R.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&R.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')],
 ["no API ref or workflow dispatch mutation",R.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&!R.includes('method="PATCH"')],
 ["failed original cannot automatically retry",R.includes('not OUT.exists()')&&R.includes('"UNKNOWN_NO_RETRY"')&&R.includes('"CLOSED_VERIFIED_PUBLICATION_INCOMPLETE"')],
 ["syntax check precedes original receiving workflow",W.indexOf("-m py_compile")<W.indexOf("receive_three.py receive")],
 ["failure upload retained",W.includes("if: always()")&&W.includes("include-hidden-files: true")],
 ["scoped sparse checkout",W.includes("fetch-depth: 0")&&W.includes("persist-credentials: false")&&W.includes(I.prefix)],
 ["no live workflow installed in source core",I.delta.every(x=>!x.path.startsWith(".github/"))]
 ];for(const [name,ok] of requirements)ck(name,ok);
 const modelCases=[];
 const model=(name,got,want)=>{modelCases.push({name,got,want,passed:got===want});ck("boundary model "+name,got===want);};
 const safePath=s=>typeof s==="string"&&s.length>0&&!s.includes("\0")&&!s.includes("\\")&&!s.startsWith("/")&&!s.split("/").some(x=>x===""||x==="."||x==="..");
 for(const path of ["actual-target-files/P196/A.olean","stages/01-compile.json"])model("safe member "+path,safePath(path),true);
 for(const path of ["../x","/x","x/../y","x\\y","x//y","x/./y","x/",""])model("unsafe member "+JSON.stringify(path),safePath(path),false);
 const apiAllowed=(method,suffix)=>(method==="POST"&&["git/blobs","git/trees","git/commits"].includes(suffix))||(method==="GET"&&(/^git\/(commits|trees)\/[0-9a-f]{40}$/.test(suffix)||["actions/artifacts/17978452969","actions/artifacts/17978452969/zip","actions/runs/52115152059","actions/runs/52115152059/jobs?filter=all&per_page=100"].includes(suffix)));
 for(const [method,suffix,want] of [["GET","actions/artifacts/17978452969/zip",true],["GET","actions/artifacts/17978452969",true],["GET","actions/artifacts/17978338490/zip",false],["GET","actions/runs/52115152059/logs",false],["POST","actions/runs/52115152059/rerun",false],["PATCH","git/refs/heads/x",false],["POST","git/commits",true],["POST","git/blobs",true],["POST","git/trees",true]])model("API "+method+" "+suffix,apiAllowed(method,suffix),want);
 function topology(rows){const seen=new Set(U.order);if(rows.length!==3||rows.some((x,i)=>x.module!==modules[i]))return false;for(const row of rows){if(seen.has(row.module)||row.imports.some(x=>!seen.has(x)))return false;seen.add(row.module);}return seen.size===94;}
 model("selected original topology",topology(E.providers),true);
 model("OffDiagonal first rejected",topology([E.providers[2],E.providers[0],E.providers[1]]),false);
 model("missing prior accepted module rejected",topology(E.providers.slice(1)),false);
 const bad=JSON.parse(JSON.stringify(E.providers));bad[0].imports.push(modules[2]);model("forward new import rejected",topology(bad),false);
 const originalTargets=E.original_targets.map(x=>x.module), produced={};
 for(let i=0;i<3;i++){const before=Object.fromEntries(originalTargets.map(m=>[m,produced[m]||null]));const after={...before,[modules[i]]:E.providers[i].object};model("single compile object change "+i,Object.keys(after).filter(k=>!eq(after[k],before[k])).length===1,true);model("future targets remain absent "+i,originalTargets.slice(i+1).every(m=>after[m]===null),true);produced[modules[i]]=E.providers[i].object;}
 const oldLine="PLAN_PIN = "+JSON.stringify(H(F["EXTRA_PROVIDER_RESTORATION_PLAN.json"]));
 const modelPin=H(JSON.stringify(E)+"\n"),newLine="PLAN_PIN = "+JSON.stringify(modelPin);
 const bound=G.replace(oldLine+"\n",newLine+"\n");
 model("single literal pin binding inverse",bound.replace(newLine+"\n",oldLine+"\n")===G,true);
 model("all non-pin installer bytes unchanged",bound.split("\n").filter(x=>!x.startsWith("PLAN_PIN = ")).join("\n")===G.split("\n").filter(x=>!x.startsWith("PLAN_PIN = ")).join("\n"),true);
 const failure=(requests,bytes,selected)=>requests===0?"FAILED_BEFORE_ORIGINAL_REQUEST":selected?"CLOSED_VERIFIED_PUBLICATION_INCOMPLETE":bytes?"CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED":"UNKNOWN_NO_RETRY";
 model("pre-original failure",failure(0,false,false)==="FAILED_BEFORE_ORIGINAL_REQUEST",true);
 model("partial original no retry",failure(1,false,false)==="UNKNOWN_NO_RETRY",true);
 model("verified bytes member rejection closed",failure(1,true,false)==="CLOSED_BYTES_VERIFIED_MEMBERS_REJECTED",true);
 model("publication failure retains verified members",failure(1,true,true)==="CLOSED_VERIFIED_PUBLICATION_INCOMPLETE",true);
 ck("source object sum inside fixed selected cap",E.providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes,0)<8388608);
 ck("one fixed original request and no native/ref",P.original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0);
 ck("all unselected native scopes unchanged",I.operations.native_runs===0&&I.operations.ref_actions===0&&I.operations.original_payload_reads===0&&I.operations.original_parser_runs===0);
 return {schema:"p196-original-three-author-static-checks-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",
  checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,
  model_count:modelCases.length,checks,models:modelCases,python_syntax_or_execution_tested:false,
  archive_or_object_payload_read:false,original_requests:0,native_processes:0,ref_actions:0,
  qualification:"Source/metadata checks and explicit JavaScript boundary models only. Actual original receiving and Python syntax/execution remain pending."};
}
