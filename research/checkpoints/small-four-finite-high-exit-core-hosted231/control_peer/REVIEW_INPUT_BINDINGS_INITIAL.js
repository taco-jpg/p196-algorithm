function review231CurrentBindings(F,H){
const checks=[];function ck(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=b=>H.fingerprint(b),match=(p,b)=>typeof b==="string"&&p.bytes===pin(b).bytes&&p.sha256===pin(b).sha256&&p.git_blob_sha1===pin(b).git_blob_sha1;
const P=p=>JSON.parse(F[p]),I=P("INPUT_BINDINGS.json"),T=P("ACTIVATION.TEMPLATE.json"),G=P("SOURCE_IMPORT_CLOSURE.json"),M=P("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ID=P("ACCEPTED_OBJECT_IDENTITIES_52.json"),BM=P("reference/baseline228r1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),BG=P("reference/baseline228r1/SOURCE_IMPORT_CLOSURE.json"),BI=P("reference/baseline228r1/ACCEPTED_OBJECT_IDENTITIES_51.json");
const R=F["HOSTED_RUNNER.py"],W=F["HOSTED_WORKFLOW.yml.txt"],target=JSON.parse(R.match(/^TARGETS = (.*)$/m)[1]),selected=JSON.parse(R.match(/^SELECTED_PROVIDERS = (.*)$/m)[1]);
ck("pins_and_paths_same_keys",same(Object.keys(I.pins),Object.keys(I.pin_paths)));
for(const[k,p]of Object.entries(I.pins))ck("input_pin:"+k,match(p,F[I.pin_paths[k]]));
ck("sole_target_order",target.length===1&&target[0].module==="OneEightLow111SmallFourFiniteExit"&&same(I.ordered_targets,target)&&same(T.target_order,target.map(x=>x.module))&&T.maximum_new_targets===1&&same(M.target_order,T.target_order));
ck("recorded52",ID.objects.length===52&&new Set(ID.objects.map(x=>x.module)).size===52);
ck("selected36",selected.length===36&&new Set(selected).size===36&&same(selected,I.provider_selection.selected36));
ck("carriers36",M.objects.length===36&&new Set(M.objects.map(x=>x.module)).size===36&&same(M.objects.map(x=>x.module),selected));
const joins={historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36};ck("all_six_recorded_input_joins",same(I.count_joins,joins));
const strings={historical:'len(recorded) == 52 and len({row["module"] for row in recorded}) == 52',selected:'len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36',carriers:'len(carriers) == 36 and len({row["module"] for row in carriers}) == 36',restored:'len(self.provider_paths) == 36, "Selected accepted providers did not all restore"',finalized:'len(self.report["restored_accepted_objects"]) == 36',authority:'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36'};
for(const[k,v]of Object.entries(strings))ck("actual_runner_count:"+k,R.split(v).length-1===1);
ck("template_provider_authority36",same(T.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:36,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
ck("recorded_old51_count",BI.objects.length===51);for(let j=0;j<51;j++)ck("unchanged_identity:"+BI.objects[j].module,same(ID.objects[j],BI.objects[j]));
ck("old35_carriers_count",BM.objects.length===35);for(let j=0;j<35;j++)ck("unchanged_carrier:"+BM.objects[j].module,same(M.objects[j],BM.objects[j]));
ck("old35_graph_edges_preserved",Object.keys(BG.accepted_imports).length===35&&same(Object.fromEntries(Object.entries(G.accepted_imports).filter(([k])=>k!=="OneEightLow111SmallSurvivorSuccessor")),BG.accepted_imports));
ck("manifest_graph_join",same(M.accepted_imports,G.accepted_imports)&&same(selected,G.topological_order)&&G.selected_total===36);
const reached=new Set(),visiting=new Set();let cycle=false,gap=false;
function visit(n){if(n==="Std")return;if(reached.has(n))return;if(visiting.has(n)){cycle=true;return;}if(!Object.hasOwn(G.accepted_imports,n)){gap=true;return;}visiting.add(n);for(const child of G.accepted_imports[n])visit(child);visiting.delete(n);reached.add(n);}
for(const n of G.direct_imports)visit(n);ck("minimal_reachable36",!cycle&&!gap&&reached.size===36&&selected.every(n=>reached.has(n)));
for(const n of selected)ck("topological:"+n,G.accepted_imports[n].every(d=>d==="Std"||selected.indexOf(d)<selected.indexOf(n)));
for(const x of M.objects){const id=ID.objects.find(y=>y.module===x.module),e=x.expected_object;ck("original_object_identity:"+x.module,!!id&&e.module===x.module&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>id[k]===e[k]));}
ck("72parts_81937768bytes",M.objects.reduce((n,x)=>n+x.parts.length,0)===72&&M.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768&&G.encoded_parts===72&&G.total_object_bytes===81937768&&I.provider_selection.encoded_parts===72&&I.provider_selection.total_object_bytes===81937768);
ck("closed_manifest_enabled_false",M.complete===true&&M.activation_enabled===false&&M.unresolved.length===0&&ID.unresolved.length===0);
const A=P("accepted228/ROOT_COMPONENT_ADMISSION.json"),TR=P("accepted228/OBJECT_TRANSPORT.json"),newRow=M.objects.at(-1),newID=ID.objects.at(-1),commit="098ee3a5d04930cebaf8db06120f5754e10c7fe9";
ck("actual228_admitted",A.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&A.module==="OneEightLow111SmallSurvivorSuccessor"&&A.root_independent_checks.length===44);
ck("exact_actual228_object",same(A.actual_generated_object,TR.original_object)&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>newRow.expected_object[k]===A.actual_generated_object[k]&&newID[k]===A.actual_generated_object[k])&&A.actual_generated_object.bytes===3894032&&A.actual_generated_object.git_blob_sha1==="8d76c4f4321ac00e691d55cea1852d700a9c970e");
ck("new_parent_source_audit",A.exact_source===pin(F["accepted228/source/OneEightLow111SmallSurvivorSuccessor.lean.txt"]).git_blob_sha1&&A.exact_audit===pin(F["accepted228/source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt"]).git_blob_sha1);
ck("new_parent_admission_receipt_transport",newRow.admission.commit===commit&&match(newRow.admission,F["accepted228/ROOT_COMPONENT_ADMISSION.json"])&&match(newRow.admission.actual_receipt,F["accepted228/LEAN_VERIFICATION.redacted.json"])&&match(newRow.provenance.transport,F["accepted228/OBJECT_TRANSPORT.json"]));
ck("new10parts",newRow.encoding==="base64"&&newRow.parts.length===10&&TR.parts.length===10);
for(let j=0;j<10;j++){const {commit:c,...p}=newRow.parts[j];ck("actual228_part:"+j,c===commit&&same(p,TR.parts[j])&&p.order===j+1);}
ck("no_physical_presence_claim",newID.exists===null&&newID.resolved_path===null&&I.provider_selection.current_physical_presence_claimed===false);
const Q=P("QUERY_INVENTORY.json"),tg=target[0],SP="source/"+tg.module+".lean.txt",AP="source/"+tg.module+"Audit.lean.txt",S=F[SP],L=F[AP];
const names=["same_small_pair_low010_finite_high_exit","same_small_four_low011_finite_support","same_small_low110_four_finite_high_exit"];
for(const[side,body,namespace,prefix]of[["source",S,"P196.Research.OneEightLow111SmallFourFiniteExit",""],["audit",L,"P196.Research.OneEightLow111SmallFourFiniteExitAudit","literal_"]]){
const cmds=names.flatMap(n=>["#check "+prefix+n,"#print axioms "+prefix+n]),queries=names.flatMap(n=>[["check",namespace+"."+prefix+n],["axioms",namespace+"."+prefix+n]]),actual=body.split("\n").filter(l=>l.startsWith("#"));
ck(side+":full_exact_pin",tg[side+"_pin"][0]===pin(body).bytes&&tg[side+"_pin"][1]===pin(body).sha256&&tg[side+"_git_sha1"]===pin(body).git_blob_sha1&&match(Q[side],body));
ck(side+":all_six_commands",same(actual,cmds)&&same(tg[side+"_commands"],cmds)&&same(Q[side+"_commands"],cmds));
ck(side+":ordered_qualified_queries",same(tg[side+"_queries"],queries)&&same(Q[side+"_queries"],queries));
ck(side+":namespace",body.includes("namespace "+namespace+"\n")&&body.endsWith("end "+namespace+"\n"));
ck(side+":exact_imports",same(body.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),tg[side+"_imports"]));
}
ck("only_actual228_import",same(tg.source_imports,["OneEightLow111SmallSurvivorSuccessor"])&&same(tg.source_imports,G.direct_imports));
ck("three_full_literals",L.split("\n").filter(l=>/^theorem literal_/.test(l)).length===3&&tg.literal_declarations===3&&Q.literal_declarations===3&&Q.ordered_outputs===12&&same(Q.public_arities,[18,18,17])&&same(Q.full_literal_arities,[18,18,17]));
const PM=P("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"),PD=P("reference/source_peer/PEER_COMPLETE.json");
ck("genuine_source170_18_reused",PM.reviewer==="/root/cap_continuation"&&PM.author==="/root/audit_existing"&&PM.outcome.current_independent_comparisons===170&&PM.outcome.manual_assessments===18&&PD.current_comparisons===170&&PD.manual_proof_interface_assessments===18);
ck("source_peer_exact_files",match(PM.candidate.source,S)&&match(PM.candidate.audit,L)&&match(PD.source,S)&&match(PD.full_audit,L)&&match(PD.main,F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]));
ck("source_peer_target_pins",tg.source_review_blob===pin(F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1&&tg.source_peer_descriptor===pin(F["reference/source_peer/PEER_COMPLETE.json"]).git_blob_sha1&&tg.source_peer_readback===pin(F["reference/source_peer/PEER_READBACK.json"]).git_blob_sha1&&I.reused_source_peer.publication==="dd55cda85b12f96a9e74d5ef64c0acce36d0b64b");
ck("source_target_excludes_wrappers",I.source_scope.wrapper26_selected===false&&I.source_scope.additional_target_selected===false&&I.source_scope.source_edited===false&&I.source_scope.audit_edited===false&&I.source_scope.accepted_parent_queried_or_recompiled===false);
return {schema:"p196-independent231-input-closure-query-checks-v1",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),raw_receipts_JS_parsed:false,native_execution:0,old_suite_runs:0};
}