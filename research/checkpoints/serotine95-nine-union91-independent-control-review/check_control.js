function checkNineControl(I,H,L,runAuthor){
const checks=[];const C=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
const canonical=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
const eq=(a,b)=>canonical(a)===canonical(b), pick=(o,ks)=>Object.fromEntries(ks.map(k=>[k,o[k]]));
const F=Object.fromEntries(Object.entries(I.bodies).filter(([k])=>k.startsWith("core:")).map(([k,v])=>[k.slice(5),v]));
const B=n=>I.bodies["binding:"+n],P=n=>JSON.parse(F[n]),E=I.evidence,prefix=E.prefix;
const rel=p=>p.slice(prefix.length+1),pin=x=>pick(x,["bytes","sha256","git_blob"]);
const scope=P("scope.json"),contract=JSON.parse(B("CONTROL_REVIEW_CONTRACT.json")),project=P("PROJECT_CLOSURE.json"),union=P("PROVIDER_UNION.json"),inventory=P("CARRIER85_INVENTORY.json"),manifest=P("CARRIER85_MANIFEST.json"),native=P("CARRIER85_NATIVE_ACCEPTANCES.json"),received=P("RECEIVED_1912.json"),receiving=P("RECEIVING_BINDING.json"),expected=P("RECEIVER_EXPECTED_PLAN.json"),nativeExpected=P("NATIVE_1912_EXPECTED.json");
const source=F["prepare_nine_union91_gate.py"],baseline=F["recovery/BASELINE_CONTROLLER.py.txt"],restorer=F["restore_union91.py"],workflow=F["research-serotine134-nine-source-union91.yml.txt"];
const blocks=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*\n/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length)]));};
const bb=blocks(baseline),cb=blocks(source),rb=blocks(restorer);
const classBlock=(s,name)=>{const a=s.indexOf("    def "+name+"(");if(a<0)return null;const b=s.indexOf("\n    def ",a+1);return s.slice(a,b<0?s.length:b+1);};
const glob=name=>JSON.parse(source.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\]|\\{[\\s\\S]*?\\n\\})","m"))[1]);
const names=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints);
C("input.reference_count",I.references.files.length===109);
for(const r of I.references.files){C("input.pin."+r.id,eq(H(I.bodies[r.id]),pin(r)));const b=E.input_path_bindings.find(x=>x.id===r.id);C("input.path."+r.id,!!b&&b.commit===r.commit&&b.path===r.path&&b.binding.entry.sha===r.git_blob&&b.binding.entry.size===r.bytes);}
C("core.identity",E.core.sha==="fb3acc6ea41bfb33aba2d3fa1e9a15c64eca11bf"&&E.core.tree.sha==="a042a39f31546ab109a72710bf2c24f2e13a502c");
C("binding.sole_parent",eq(E.binding.parents.map(x=>x.sha),[E.core.sha]));
C("final.sole_parent",eq(E.author_final.parents.map(x=>x.sha),[E.binding.sha]));
C("core.delta_scope",E.core_delta.length===199&&E.core_delta.filter(x=>x.status==="added").length===197&&E.core_delta.filter(x=>x.status==="modified").length===2&&E.core_delta.every(x=>x.path.startsWith(prefix+"/")));
C("binding.delta",eq(E.binding_delta.map(x=>[rel(x.path),x.status]).sort(),[["CONTROL_REVIEW_CONTRACT.json","modified"],["CORE_READBACK_RECEIPT.json","added"],["FUNCTION_BINDINGS.json","modified"],["READINESS.json","modified"],["SOURCE_PUBLICATION.json","modified"]].sort()));
C("final.receipt_only",E.author_final_delta.length===1&&E.author_final_delta[0].status==="added"&&E.author_final_delta[0].path===prefix+"/PUBLICATION_READBACK.json");
const publication=JSON.parse(B("SOURCE_PUBLICATION.json"));
C("core.actual_parents",eq(publication.actual_parents,E.core.parents.map(x=>x.sha))&&eq(publication.actual_parents,[publication.primary_parent,...publication.additional_parent_plan]));
C("core.primary",E.primary.sha===publication.primary_parent);
C("workflow.inactive",!E.workflows.tree.tree.some(x=>x.path==="research-serotine134-nine-source-union91.yml"));
C("scope.inactive",scope.status==="PREPARED_INACTIVE"&&scope.activation_base===null&&scope.source_commit===null&&scope.root_control_review===null&&scope.independent_control_review===null);
C("scope.counts",eq([scope.new_module_count,scope.new_endpoint_count,scope.new_native_stages,scope.old_module_count,scope.legacy_module_count,scope.legacy_graft_count],[9,9,27,91,6,111]));
C("scope.no_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>scope[k]===0));
C("scope.original_semantics",scope.canonical_verifier_invoked===false&&scope.target_sources_unchanged===true&&scope.authentic_original_receipt_binding===true&&scope.receiving_binding_required===true&&eq(scope.pending119_dependencies,[]));
C("scope.modules",eq(names,glob("EXPECTED_MODULES"))&&new Set(names).size===9);
C("scope.endpoints",eq(endpoints,glob("EXPECTED_ENDPOINTS"))&&new Set(endpoints).size===9);
C("scope.descriptor",H(canonical(scope.targets)).sha256===contract.target_descriptor_sha256&&source.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
C("review.contract_core",contract.reviewed_commit===E.core.sha&&contract.source_identity_binding_pending===false&&contract.current_approval===false);
C("review.roles17",Object.keys(contract.roles).length===17);
for(const [role,r] of Object.entries(contract.roles))C("review.role."+role,eq(H(F[rel(r.path)]),pin(r)));
const currentManifest=P("CURRENT_FILE_PINS.json");
C("manifest92",currentManifest.files.length===92);
for(const r of currentManifest.files)C("manifest."+rel(r.path),eq(H(F[rel(r.path)]),pin(r)));
const receipt=JSON.parse(B("CORE_READBACK_RECEIPT.json"));
C("binding.frame_count",receipt.documentary_binding_frames.length===4);
for(const r of receipt.documentary_binding_frames){const p=rel(r.path);C("binding.before."+p,F[p]===r.before&&eq(H(r.before),r.before_pin));C("binding.after."+p,B(p)===r.after&&eq(H(r.after),r.after_pin));}
C("binding.only_origin_function",eq({...JSON.parse(B("FUNCTION_BINDINGS.json")),current_source_origin:null},P("FUNCTION_BINDINGS.json")));
C("binding.only_origin_readiness",eq({...JSON.parse(B("READINESS.json")),source_commit:null},P("READINESS.json")));
C("binding.only_origin_contract",eq({...contract,reviewed_commit:null,source_identity_binding_pending:true},P("CONTROL_REVIEW_CONTRACT.json")));
C("author.final_receipt_identity",JSON.parse(I.bodies.author_final).source_core===E.core.sha&&JSON.parse(I.bodies.author_final).documentary_binding===E.binding.sha);
const delta=P("CONTROL_DELTA.json"),fn=JSON.parse(B("FUNCTION_BINDINGS.json"));
function transform(text,frames,reverse,label){for(const f of reverse?[...frames].reverse():frames){const from=reverse?f.after:f.before,to=reverse?f.before:f.after;const count=from?text.split(from).length-1:0;C(label+"."+f.label,count===f.count);if(!from||count!==f.count)throw Error("Invalid complete transformation frame "+label+"."+f.label);text=text.split(from).join(to);}return text;}
C("controller.complete_forward",transform(baseline,delta.controller_frames,false,"controller.forward")===source);
C("controller.complete_inverse",transform(source,delta.controller_frames,true,"controller.inverse")===baseline);
C("workflow.complete_forward",transform(F["recovery/BASELINE_WORKFLOW.yml.txt"],delta.workflow_frames,false,"workflow.forward")===workflow);
C("workflow.complete_inverse",transform(workflow,delta.workflow_frames,true,"workflow.inverse")===F["recovery/BASELINE_WORKFLOW.yml.txt"]);
const changed=Object.keys(bb).filter(n=>bb[n]!==cb[n]),unchanged=Object.keys(bb).filter(n=>bb[n]===cb[n]),added=Object.keys(cb).filter(n=>!Object.hasOwn(bb,n));
C("functions.changed6",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate","collect"]));
C("functions.unchanged20",unchanged.length===20);
C("functions.added_union_only",eq(added,["union_module"]));
C("functions.stage_exact",classBlock(bb.NativeGate,"stage")===classBlock(cb.NativeGate,"stage"));
for(const r of fn.old_callables){C("function.before."+r.name,eq(H(bb[r.name]),r.baseline));C("function.after."+r.name,eq(H(cb[r.name]),r.current));C("function.equality."+r.name,(bb[r.name]===cb[r.name])===r.unchanged);}
C("functions.added_pin",eq(H(cb.union_module),fn.added[0].pin));
for(const r of E.external_origin_bindings){C("origin."+r.role+"."+(r.module??r.path),r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes&&eq(H(F[r.local]),pin(r)));if(!r.role.startsWith("baseline"))C("origin.ancestor."+r.role+"."+r.module,E.core.parents.some(p=>p.sha===r.commit));}
C("origins.32",E.external_origin_bindings.length===32);
const pathChecks=E.provider_origin_bindings;
C("provider_origins.23",pathChecks.length===23);
for(const r of pathChecks)C("provider_origin."+r.role+"."+r.path,r.binding.entry.sha===r.git_blob&&r.binding.entry.size===r.bytes&&r.binding.entry.type==="blob");
C("grafts.111",E.graft_bindings.length===111);
for(const r of E.graft_bindings)C("graft."+r.path,r.current_binding.entry.sha===r.git_blob&&r.current_binding.entry.size===r.bytes&&r.baseline_binding.entry.sha===r.git_blob&&r.baseline_binding.entry.size===r.bytes&&r.current_binding.entry.mode===r.baseline_binding.entry.mode&&r.body_read===false);
const full=P("FULL_TYPE_INVENTORY.json");C("type_inventory.count",full.modules.length===9&&full.new_endpoint_count===9);
const sourceDetails=[];
for(const [i,t] of scope.targets.entries()){
const body=F[rel(t.source_path)],audit=F[rel(t.audit_path)],review=P("reviews/"+t.module.split(".").at(-1)+".COMBINED_REVIEW.json");
C("target."+i+".source",eq(H(body),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
C("target."+i+".audit",eq(H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
const imports=s=>s.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
C("target."+i+".imports",eq(imports(body),t.imports)&&eq(imports(audit),[t.module]));
C("target."+i+".review_identity",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&eq(review.endpoints,t.endpoints));
C("target."+i+".review_status",review.checks_failed===0&&eq(review.blockers,[])&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
for(const role of ["source","audit"]){const r=review[role];C("target."+i+".review_"+role,r.commit===t[role+"_origin_commit"]&&r.path===t[role+"_origin_path"]&&r.bytes===t[role+"_bytes"]&&r.sha256===t[role+"_sha256"]&&r.git_blob_sha1===t[role+"_git_blob"]);}
const ds=L.declarationList(body).filter(x=>x.kind==="theorem"&&!x.private),as=L.auditList(audit);
const pub=Object.fromEntries(ds.map(x=>[t.module+"."+x.name,x.raw_type.trim()])),exp=Object.fromEntries(as.map((x,j)=>[t.endpoints[j],x.raw_type.trim()]));
C("target."+i+".single_full_type",ds.length===1&&as.length===1&&t.explicit_imported_types===1&&eq(Object.keys(pub),t.endpoints));
C("target."+i+".literal_type",ds.length===as.length&&ds.every((x,j)=>x.raw_type===as[j].raw_type));
C("target."+i+".peer_types",eq(pub,review.full_public_types)&&eq(exp,review.full_expanded_types)&&eq(pub,exp));
const ti=full.modules.find(x=>x.module===t.module);C("target."+i+".inventory",!!ti&&eq(ti.full_public_types,pub)&&eq(ti.full_expanded_types,exp)&&eq(ti.raw_public_types,Object.fromEntries(ds.map(x=>[t.module+"."+x.name,x.raw_type])))&&eq(ti.raw_expanded_types,Object.fromEntries(as.map((x,j)=>[t.endpoints[j],x.raw_type]))));
C("target."+i+".literal_application",as.every((x,j)=>x.body.trim().replace(/^by\s+exact\s+/,"").replace(/\s+/g," ")===t.endpoints[j]+" "+L.binderInfo(ds[j].raw_type).arguments.join(" ")));
const cmds=[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),acmds=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
C("target."+i+".print_commands",eq(cmds,t.source_axiom_commands)&&eq(cmds.map(x=>x.includes(".")?x:t.module+"."+x),t.endpoints)&&eq(acmds,t.endpoints));
C("target."+i+".namespace",eq([...body.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[t.module])&&eq([...body.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[t.module]));
C("target."+i+".standalone_audit_scope",audit.includes("set_option autoImplicit false")&&audit.includes("open DecimalDigits")&&audit.includes("Lychrel196")&&(!/\b(?:Admissible|carry|nextWidth|nextColumns)\b/.test(as[0].raw_type)||audit.includes("FoldedDecimal")));
C("target."+i+".no_placeholder",!/\bsorry\b|\badmit\b/.test(L.masked(body))&&!/^axiom\s/m.test(L.masked(body)));
sourceDetails.push({module:t.module,endpoints:t.endpoints,raw_type_bytes:ds.map(x=>H(x.raw_type).bytes),trimmed_type_bytes:ds.map(x=>H(x.raw_type.trim()).bytes),source:H(body),audit:H(audit),review:t.original_source_review});
}
C("union.counts",union.providers.length===91&&union.provider_count===91&&union.legacy_module_count===6&&union.legacy_graft_count===111);
C("union.unique",new Set(union.providers.map(x=>x.module)).size===91&&eq(union.order,union.providers.map(x=>x.module)));
C("union.expected_order",eq(union.order,glob("EXPECTED_OLD_MODULES")));
C("union.legacy",eq(union.legacy_modules,glob("EXPECTED_LEGACY_MODULES"))&&union.legacy_modules.length===6);
C("union.partition",eq(["carrier85","old6","received1912"].map(k=>union.providers.filter(x=>x.restoration===k).length),[85,5,1]));
C("union.no_new_execution",["original_artifact_requests","accepted_proof_processes","native_processes","canonical_keys_recomputed","new_trace_files"].every(k=>union[k]===0));
C("union.target_disjoint",names.every(x=>!union.order.includes(x)));
C("project.counts",eq([project.old_module_count,project.new_module_count,project.new_endpoint_count,project.new_native_stages],[91,9,9,27]));
C("project.order",eq(project.project_order,[...union.order,...names]));
C("project.provider_projection",eq(project.old_modules,union.providers.map(x=>pick(x,["module","imports","source","object","restoration","accepted_key","acceptance_kind"]))));
C("project.target_projection",eq(project.new_modules,scope.targets.map(x=>pick(x,["module","imports","endpoints"]))));
C("project.closed",eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
let seen=new Set();
for(const x of [...union.providers,...scope.targets]){C("dag."+x.module,x.imports.every(y=>y==="Std"||seen.has(y))&&eq(project.project_edges[x.module],x.imports.filter(y=>y.startsWith("P196."))));seen.add(x.module);}
const foundation="P196.Foundations.LychrelDigitSums",oldCoverage=P("original-foundation-acceptance.json");
C("coverage.status",oldCoverage.status==="EXACT_ACCEPTED_DEPENDENCY_RESTORATION_ONLY"&&oldCoverage.toolchain==="leanprover/lean4:v4.19.0"&&oldCoverage.new_compilation_performed===false&&oldCoverage.new_kernel_replay_performed===false);
const cover=new Map(oldCoverage.coverage.map(x=>[x.module,x]));C("coverage.unique",cover.size===oldCoverage.coverage.length&&cover.size===147);
const providers=new Map(union.providers.map(x=>[x.module,x])),carrier=union.providers.filter(x=>x.restoration==="carrier85");
C("carrier.authority_partition",carrier.filter(x=>x.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY").length===83&&carrier.filter(x=>x.acceptance_kind==="ORIGINAL_NATIVE_PASS_WITHOUT_CANONICAL_KEY").length===2);
for(const x of carrier){
for(const role of ["source","object"])C("carrier.member."+x.module+"."+role,eq(inventory[x[role].member],pick(x[role],["bytes","sha256"])));
if(x.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY"){
 const entry=cover.get(x.module);C("carrier.key."+x.module,entry?.accepted_kernel_key===x.accepted_key);
 for(const [role,suffix] of [["source",".lean"],["object",".olean"]]){const a=entry?.files.filter(f=>f.path==="lean/"+x.module.replaceAll(".","/")+suffix);C("carrier.accepted_"+role+"."+x.module,a?.length===1&&eq(pick(a[0],["bytes","sha256"]),pick(x[role],["bytes","sha256"])));}
}}
C("carrier.native2",native.records.length===2&&new Set(native.records.map(x=>x.module)).size===2);
for(const r of native.records){
const row=providers.get(r.module),rec=r.record,body=I.bodies["authority:"+r.pin.git_blob];
C("native_authority.full_text."+r.module,eq(H(body),r.pin)&&eq(JSON.parse(body),rec));
C("native_authority.passed."+r.module,rec.status==="passed"&&rec.module===row.module&&rec.same_object_preserved===true&&rec.accepted_dependency_rebuilds===0&&rec.accepted_dependency_replays===0);
C("native_authority.no_key."+r.module,rec.canonical_accepted_module_key===null&&rec.target_lake_trace===null&&row.accepted_key===null);
C("native_authority.checker."+r.module,rec.official_checker.toolchain==="leanprover/lean4:v4.19.0"&&rec.official_checker.executable_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
C("native_authority.allowed_axioms."+r.module,Object.values(rec.observed_axioms).every(a=>a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
for(const role of ["source","object"])C("native_authority."+role+"."+r.module,eq(pick(row[role],["bytes","sha256"]),pick(rec[role],["bytes","sha256"])));
C("native_authority.record_inventory."+r.module,eq(inventory[r.member],pick(r.pin,["bytes","sha256"])));
C("native_authority.stages6."+r.module,Object.keys(rec.actual_stage_receipts).length===6&&Object.keys(rec.actual_stage_receipts).filter(x=>x.endsWith(".json")).length===3);
for(const [p,pin] of Object.entries(rec.actual_stage_receipts))C("native_authority.stage."+r.module+"."+p,eq(inventory[r.stage_prefix+p],pin));
}
C("carrier.inventory605",Object.keys(inventory).length===605&&Object.values(inventory).reduce((n,x)=>n+x.bytes,0)===105944620);
C("carrier.member_paths",Object.keys(inventory).every(p=>!p.startsWith("/")&&!p.endsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>!x||x==="."||x==="..")));
C("carrier.limits",manifest.max_part_bytes===4194304&&manifest.max_decompressed_bytes===134217728&&manifest.max_member_bytes===13922984&&manifest.max_selected_bytes===67108864&&manifest.max_archive_entries===4096);
C("carrier.whole_pin",manifest.commit==="65c04074009dfc15152cc169b9ed002d34653964"&&manifest.parts.length===8&&manifest.bytes===30703875&&manifest.sha256==="b6ed8f7f9ac6766186b436d9ae6362ed3282622fde9e394d4dafcb79327deea5");
let off=0;for(const [i,x] of manifest.parts.entries()){C("carrier.part."+i,x.index===i&&x.offset===off&&x.commit===manifest.commit&&x.bytes<=manifest.max_part_bytes);off+=x.bytes;}C("carrier.parts_total",off===manifest.bytes);
const selected=new Set(carrier.flatMap(x=>[x.source.member,x.object.member])),meta=new Set(native.records.flatMap(x=>[x.member,...Object.keys(x.record.actual_stage_receipts).map(y=>x.stage_prefix+y)]));
C("carrier.selection170_14",selected.size===170&&meta.size===14&&[...meta].every(x=>!selected.has(x)));
C("carrier.selection_budget",[...selected,...meta].reduce((n,p)=>n+inventory[p].bytes,0)<=manifest.max_selected_bytes);
const foundationRow=providers.get(foundation),legacyFoundation=JSON.parse(F["minimal-dependency-closure.json"]).modules.find(x=>x.module===foundation);
C("foundation.overlap",foundationRow.restoration==="carrier85"&&union.legacy_modules.includes(foundation));
for(const role of ["source","object"])C("foundation.exact_"+role,foundationRow[role].bytes===legacyFoundation[role+"_bytes"]&&foundationRow[role].sha256===legacyFoundation[role+"_sha256"]);
C("foundation.key",foundationRow.accepted_key===legacyFoundation.original_accepted_key);
const receivedModule="P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile",receivedRow=providers.get(receivedModule);
C("received.binding",receiving.schema==="p196-received-module-git-binding-v1"&&receiving.status==="VERIFIED_BOUND_ROOT_RECEIVING"&&receiving.ready===true&&receiving.module===receivedModule&&eq(H(F["RECEIVED_1912.json"]),pin(receiving.descriptor_origin)));
C("received.status",received.status==="VERIFIED"&&received.module===receivedModule&&received.received_original_requests===1&&received.accepted_proof_processes===0&&received.native_processes===0&&received.ref_mutations===0&&received.canonical_key===null);
C("received.original",eq(received.original,expected.original)&&eq(received.original_terminal,expected.terminal));
C("received.accepted_record",eq(received.accepted_record,expected.accepted_record)&&eq(nativeExpected.accepted_record,expected.accepted_record));
C("received.roles10",eq(Object.keys(received.carrier.members).sort(),["source","object","audit","accepted_record","dependency_context","run_identity","artifact_bindings","compile_receipt","replay_receipt","audit_receipt"].sort()));
C("received.carrier_tree",E.provider_origin_bindings.filter(x=>x.role.startsWith("received1912_")&&x.role!=="received1912_descriptor").every(x=>x.metadata.sha===received.carrier.commit&&x.metadata.tree.sha===received.carrier.tree));
for(const role of ["source","object"]){C("received.union_"+role,eq(pick(receivedRow[role],["bytes","sha256","git_blob"]),received[role])&&eq(receiving[role+"_origin"],received.carrier.members[role]));}
C("received.stage_set",eq(received.accepted_record.stage_receipts.map(x=>[x.name,x.status]),[["01-compile","PASS"],["01-replay","PASS"],["01-audit","PASS"]]));
C("received.no_key",receivedRow.accepted_key===null&&receivedRow.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&received.accepted_record.trace===null&&received.accepted_record.canonical_replay_key===null);
C("received.original_latches",nativeExpected.terminal_latch==="CLOSED1"&&nativeExpected.parser_latch==="CLOSED1");
const controllerChecks={
"load_scope.frozen":cb.load_scope.includes('scope["status"]=="FROZEN"')&&cb.load_scope.includes('scope["root_control_review"],dict')&&cb.load_scope.includes('scope["independent_control_review"],dict'),
"load_scope.fixed_descriptor":cb.load_scope.includes('sha(canonical_json(scope["targets"]))==TARGET_DESCRIPTOR_SHA'),
"bind.review_core":cb.bind_control_review.includes('review["reviewed_commit"]==scope["source_commit"]'),
"bind.review_roles":cb.bind_control_review.includes('git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()'),
"preflight.actual_push":['GITHUB_EVENT_NAME")=="push"','GITHUB_RUN_ATTEMPT")=="1"','GITHUB_REF")=="refs/heads/"+BRANCH'].every(x=>cb.preflight.includes(x)),
"preflight.actual_head":cb.preflight.includes('os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()'),
"preflight.base":cb.preflight.includes('git("merge-base","--is-ancestor",base,"HEAD")'),
"preflight.protected_code":cb.preflight.includes('git("diff","--exit-code",base,"--","lean","tools")'),
"preflight.no_injection":cb.preflight.includes('"LEAN4CHECKER" not in os.environ'),
"preflight.scope_freeze":cb.preflight.includes('if k not in FREEZE_FIELDS'),
"preflight.distinct_reviewers":cb.preflight.includes('len(reviewers)==len(set(reviewers))==2'),
"preflight.literal_origin":cb.preflight.includes('git("show",origin)==path.read_bytes()'),
"preflight.known_count":cb.preflight.includes('0<=index<len(EXPECTED_MODULES)==9'),
"preflight.full_types":cb.preflight.includes('public==expanded')&&cb.preflight.includes('reviewed["full_public_types"]==public'),
"prepare.restoration_order":cb.prepare.indexOf('old=restore_original_imports')<cb.prepare.indexOf('extra=adapter.restore')&&cb.prepare.indexOf('extra=adapter.restore')<cb.prepare.indexOf('restoration=union_module().restore')&&cb.prepare.indexOf('restoration=union_module().restore')<cb.prepare.indexOf('provider=provider_module()'),
"prepare.runtime_only":cb.prepare.includes('set(config["archives"])=={"runtime"}'),
"prepare.fresh_targets":cb.prepare.includes('assert not source.with_suffix(".olean").exists()'),
"prepare.no_traces":cb.prepare.includes('assert not list(CONTEXT.rglob("*.trace"))')&&cb.prepare.includes('assert not list(CONTEXT.rglob("kernel-replay-ok.json"))'),
"native.restore_receipt":cb.NativeGate.includes('restored_result["status"]=="VERIFIED"')&&cb.NativeGate.includes('restored_result["source_object_files"]==182'),
"native.target_dependency_gate":cb.NativeGate.includes('assert module in self.accepted, "new import has not completed its own expanded audit"'),
"native.no_old_execution":!classBlock(cb.NativeGate,"execute").includes("EXPECTED_OLD_MODULES")&&classBlock(cb.NativeGate,"execute").includes('enumerate(self.scope["targets"],1)'),
"native.full_stages":cb.NativeGate.includes('len(self.receipts)==27 and len(self.accepted)==9'),
"native.flags":source.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'),
"native.limits":source.includes('CAP=8*1024**3')&&source.includes('BUDGET=1200'),
"collect.all_audits":cb.collect.includes('range(1,len(scope["targets"])+1)'),
"union.hash_before_import":cb.union_module.indexOf('check(path,INPUT_PINS')<cb.union_module.indexOf('spec.loader.exec_module')
};
for(const [id,ok] of Object.entries(controllerChecks))C("runtime."+id,ok);
const restorerChecks={
"json.duplicate_reject":rb.parse.includes('object_pairs_hook=no_duplicates')&&rb.no_duplicates.includes('Duplicate JSON key'),
"paths.canonical":rb.relative.includes('".." not in path.parts')&&rb.relative.includes('str(path) == name.rstrip("/")')&&rb.relative.includes('not path.is_absolute()'),
"writes.exclusive":rb.write_new.includes('path.open("xb")'),
"git.immutable":rb.ensure_commit.includes('[0-9a-f]{40}')&&rb.git_member.includes('actual_blob == origin["git_blob"] and actual_size == origin["bytes"]'),
"git.full_pin":rb.git_member.includes('pins(data) == {k: origin[k] for k in ("bytes", "sha256", "git_blob")}'),
"git.timeout":rb.git_member.includes('timeout=120')&&rb.ensure_commit.includes('timeout=180'),
"install.no_changed_overwrite":rb.install.includes('path.read_bytes() == data')&&rb.install.includes('path.chmod(0o444)'),
"install.imports":rb.install.includes('imports == row["imports"]'),
"authority.no_new_replay":rb.validate_authorities.includes('coverage["new_compilation_performed"] is False')&&rb.validate_authorities.includes('coverage["new_kernel_replay_performed"] is False'),
"authority.key_comparison":rb.validate_authorities.includes('entry["accepted_kernel_key"] == row["accepted_key"]'),
"authority.native_same_object":rb.validate_authorities.includes('record["same_object_preserved"] is True'),
"authority.partitions":rb.validate_authorities.includes('key_count == 83 and len(native["records"]) == 2'),
"archive.part_order":rb.assemble_archive.includes('part["index"] == index and part["offset"] == offset'),
"archive.whole_hash":rb.assemble_archive.includes('running.hexdigest() == manifest["sha256"]'),
"archive.stream_cap":rb.BoundedReader.includes('self.total <= self.maximum')&&rb.restore_carrier.includes('BoundedReader(stream, manifest["max_decompressed_bytes"])'),
"archive.streaming":rb.restore_carrier.includes('tarfile.open(fileobj=bounded, mode="r|")'),
"archive.regular_only":rb.restore_carrier.includes('member.isfile() and not member.issparse()'),
"archive.complete_inventory":rb.restore_carrier.includes('observed == set(inventory)')&&rb.restore_carrier.includes('name in inventory and name not in observed'),
"archive.metadata_limit":rb.restore_carrier.includes('len(data) <= 1048576'),
"archive.selected_budget":rb.restore_carrier.includes('selected_bytes <= 67108864'),
"archive.drain":rb.restore_carrier.includes('while bounded.read(1024 * 1024)'),
"received.actual_descriptor":rb.restore_received.includes('actual == local'),
"received.all10_members":rb.restore_received.includes('set(carrier["members"]) == set(wanted)'),
"received.role_caps":rb.restore_received.includes('4194304 if role in ("source", "object", "audit") else 1048576')&&rb.restore_received.includes('total <= 16777216'),
"received.original_identity":rb.restore_received.includes('descriptor["original"] == expected["original"]')&&rb.restore_received.includes('identity["github_run_id"] == str(expected["original"]["run_id"])'),
"received.artifact_hashes":rb.restore_received.includes('artifact_binding["files"][name] == {"bytes": len(members[role]), "sha256": sha(members[role])}'),
"received.stage_status":rb.restore_received.includes('item["status"] == stage["status"] == "PASS"')&&rb.restore_received.includes('stage["returncode"] == 0'),
"received.stage_clean":['stage["timed_out"] is False','stage["interrupted"] is False','stage["failure"] is None','stage["warning_seen"] is False'].every(x=>rb.restore_received.includes(x)),
"received.source_unchanged":rb.restore_received.includes('stage["source_hashes_before"] == stage["source_hashes_after"]'),
"received.same_object":rb.restore_received.includes('stage["object_hashes_before"] == stage["object_hashes_after"]'),
"received.clean_compile":rb.restore_received.includes('stage["object_hashes_before"][RECEIVED] is None'),
"received.context":rb.restore_received.includes('dependency["old_module_count"] == len(dependency["dependencies"]) == 6')&&rb.restore_received.includes('dependency["source_object_files"] == 12'),
"received.direct_deps":rb.restore_received.includes('dependency["dependencies"][module]["object"] == pin'),
"union.old6_first":rb.restore.indexOf('Legacy provider disagrees with union')<rb.restore.indexOf('carrier = restore_carrier'),
"union.closed":rb.restore.includes('all(item == "Std" or item in seen for item in imports)'),
"union.no_ledger":rb.restore.includes('not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json"))'),
"union.failure":rb.restore.includes('"FAILED_NO_NATIVE_AUTHORIZATION"')&&rb.restore.trim().endsWith("raise"),
"union.no_math_process":!/\b(?:lean4checker|python3|lake|lean)\s*[",]\s*\]/.test(restorer)&&!/(?:urlopen|urllib|requests\.|update_ref|git.*push)/.test(restorer)
};
for(const [id,ok] of Object.entries(restorerChecks))C("restorer."+id,ok);
C("workflow.push_only",workflow.includes("branches: [research/serotine134-nine-source-union91-native-20261224]")&&!/workflow_dispatch|pull_request/.test(workflow));
C("workflow.read_permissions",workflow.includes("contents: read")&&workflow.includes("actions: read")&&!/\bwrite\b/.test(workflow));
C("workflow.fetch2",workflow.includes("fetch-depth: 2"));
C("workflow.one_cpu_limits",workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -s 65536")&&workflow.includes("ulimit -t 1200")&&workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
C("workflow.failure_collection",workflow.includes("if: always()")&&workflow.includes("prepare_nine_union91_gate.py collect"));
C("workflow.artifacts3",(workflow.match(/uses: actions\/upload-artifact@v4/g)||[]).length===3);
const prod=I.bodies.archive_producer;
C("archive.producer_pin",eq(H(prod),pick(E.archive_producer_origin,["bytes","sha256","git_blob"])));
C("archive.producer_canonical",prod.includes('p.is_file() and not p.is_symlink()')&&prod.includes('arcname=str(path.relative_to(OUT)),recursive=False'));
const author=runAuthor(F);
C("author.whole_runner",author.status==="SOURCE_PREPARATION_PASS_UNEXECUTED"&&author.checks_passed===986&&author.checks_failed===0&&author.python_executed===false&&author.native_executed===false);
C("review.no_native_operations",Object.values(E.operations).every(x=>x===0));
const failed=checks.filter(x=>!x.pass);
return {schema:"p196-incoming-nine-independent-checks-v1",status:failed.length?"BLOCKED":"CONTROL_SOURCE_PASS_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,source_details:sourceDetails,author_checks_reproduced:author,full_callables_changed:changed,full_callables_unchanged:unchanged,new_callable:added,original196_status:"UNDECIDED",python_executed:false,lean_executed:false};
}
