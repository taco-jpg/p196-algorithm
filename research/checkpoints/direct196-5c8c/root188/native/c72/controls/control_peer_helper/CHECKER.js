const H=new Function(I.hash_helper)();const checks=[];const check=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail});const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const J=k=>JSON.parse(I.files[k].body);
for(const[k,v]of Object.entries(I.files))check("identity:"+k,equal(H.pin(v.body),v.pin));
const delta=J("delta");let forward=I.files.baseline_helper.body;check("exact20",delta.edits.length===20);
for(const e of delta.edits){const n=forward.split(e.before).length-1;check("unique-forward:"+e.id,n===1);if(n===1)forward=forward.replace(e.before,e.after);}
check("whole-forward",forward===I.files.helper.body);let inverse=I.files.helper.body;
for(const e of delta.edits.slice().reverse()){const n=inverse.split(e.after).length-1;check("unique-inverse:"+e.id,n===1);if(n===1)inverse=inverse.replace(e.after,e.before);}
check("whole-inverse",inverse===I.files.baseline_helper.body);
check("delta-original-pin",equal(delta.original_helper,I.files.baseline_helper.pin));
check("delta-selected-pin",equal(delta.selected_helper,I.files.helper.pin));
const plan=J("plan"),old=J("original_plan"),spec=J("target"),pm=J("peer_map"),report=J("peer_report"),bindings=J("bindings"),packet=J("packet"),actual=J("metadata_result");
const MODULE="P196.Direct196Overflow.BFifteenZeroNineGrowingCuts",OLD="P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn";
check("124-whole-rows-literal",equal(plan.providers,old.providers)&&Object.keys(plan.providers).length===124);
check("minimal-counts",plan.inherited_provider_count===124&&plan.pending_provider_count===0&&plan.target_count===1&&plan.node_count===125&&plan.project_import_edges===193&&Object.keys(plan.pending_providers).length===0);
const rename=m=>m===OLD?MODULE:m;const graph=Object.fromEntries(Object.entries(old.graph).map(([m,deps])=>[rename(m),deps.map(rename)]));
check("literal-renamed-graph",equal(plan.graph,graph));check("literal-renamed-topology",equal(plan.topological_order,old.topological_order.map(rename)));
check("same-standard-roots",equal(plan.standard_roots,old.standard_roots));
const endpoints=["actual_fifteen_zero_fifteen_three_impossible","actual_fifteen_nine_fifteen_seventeen_small_impossible","actual_fifteen_zero_six_cross_small_impossible","actual_fifteen_zero_or_nine_parameter_restrictions"].map(x=>"Direct196Overflow.BFifteenZeroNineGrowingCuts."+x);
check("four-target-endpoints",equal(plan.targets[0].theorem_endpoints,endpoints)&&plan.targets[0].full_theorems===4&&plan.targets[0].predicate_bodies===0);
check("source-only-target",plan.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&plan.targets[0].object===null);
check("target-metadata-identities",equal(plan.targets[0].source,I.files.source.pin)&&equal(plan.targets[0].audit,I.files.full.pin)&&equal(plan.targets[0].imported_audit,I.files.imported.pin));
const projected=JSON.parse(JSON.stringify(J("original_targets")[0]));projected.module=MODULE;
const NAME="BFifteenZeroNineGrowingCuts";
projected.source_path=projected.source_relative_path="P196/Direct196Overflow/"+NAME+".lean";projected.source_archive_path="source/"+projected.source_path+".txt";projected.object_relative_path="P196/Direct196Overflow/"+NAME+".olean";
for(const[k,suffix]of[["audit","FullAudit"],["imported_axiom","ImportedAxioms"]]){projected[k+"_path"]=projected[k+"_relative_path"]="audits/"+NAME+suffix+".lean";projected[k+"_archive_path"]="source/"+projected[k+"_path"]+".txt";}
for(const[k,f]of[["source","source"],["audit","full"],["imported_axiom","imported"]]){const body=I.files[f].body,p=H.pin(body),commands=body.split(/\r?\n/).filter(line=>line.trimStart().startsWith("#")),expected=k==="source"?[]:endpoints.map(name=>"#print axioms "+name),imports=Array.from(body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);check("ordered-queries:"+k,equal(commands,expected));check("direct-imports:"+k,equal(imports,k==="source"?["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]:[MODULE]));projected[k+"_pin"]=[p.bytes,p.sha256];projected[k+"_git_sha1"]=p.git_blob;projected[k+"_commands"]=commands;projected[k+"_queries"]=k==="source"?[]:endpoints.map(name=>["axioms",name]);projected[k+"_imports"]=imports;}
projected.literal_declarations=projected.public_theorem_declarations=4;projected.predicate_declarations=0;projected.source_plan_git_sha1=I.files.plan.pin.git_blob;projected.source_review_blob=I.files.peer_report.pin.git_blob;projected.source_review_packet=I.files.peer_map.pin.git_blob;projected.source_review_scope="Existing complete distinct Root source/API peer26/0+12 binds exact unchanged C72 source, full4/imported4 audits and old124 plan. Source-stage queries remain zero; no pending supplier or provider execution is introduced.";
check("whole-independent-descriptor",equal(projected,spec));
check("four-gate-order",equal(spec.required_leaf_stage_order,["compile","default_replay","imported_axiom_audit","full_literal_audit"])&&spec.required_leaf_stage_count===4);
check("no-enabled-field",spec.enabled===false&&spec.activation_authority==="NONE_UNACTIVATED_REVIEW_REQUIRED");
check("source-peer-map-status",pm.status==="CLOSED_SOURCE_API_REVIEW_NATIVE_PENDING"&&pm.actual_checks===26&&pm.findings===0&&pm.assessments===12);
check("source-peer-exact-selected",equal(pm.selected,{source:I.files.source.pin.git_blob,full:I.files.full.pin.git_blob,imported:I.files.imported.pin.git_blob,plan:I.files.plan.pin.git_blob}));
check("whole-peer-report-pin",equal(pm.report,I.files.peer_report.pin));
check("distinct-existing-reviewer",report.reviewer==="/root"&&report.author==="/root/issue_frontier"&&report.whole_source_read===true&&report.findings.length===0&&report.checks.passed===26&&report.checks.failed===0&&report.assessments.length===12);
check("source-peer-report-joins",report.status===pm.status&&equal(report.selected,pm.selected));
check("complete-peer-payloads",equal(pm.files.map(x=>x.path).sort(),["INPUTS.json","CHECKER.js","ACTUAL_CHECKS.json","REVIEW.json","INTEGRITY_UTILITY.js"].sort()));
for(const row of pm.files){const f=bindings.source_repair.files["peer_"+row.path];check("bound-original-peer:"+row.path,!!f&&equal(f.pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}));}
check("helper-binding",equal(bindings.source_repair.helper_pin,I.files.helper.pin));
for(const[k,f]of[["source","source"],["audit","full"],["imported_axiom","imported"],["selected_plan","plan"],["selected_target","target"],["peer_map","peer_map"]])check("selected-file-binding:"+k,equal(bindings.source_repair.files[k].pin,I.files[f].pin));
check("unchanged-custody-tail",I.files.helper.body.slice(I.files.helper.body.indexOf('    helper=safe(ROOT,files["custody_helper"]["path"])')).replace('D=C["targets"]["c72"]','D=C["targets"]["d790"]')===I.files.baseline_helper.body.slice(I.files.baseline_helper.body.indexOf('    helper=safe(ROOT,files["custody_helper"]["path"])')));
check("fixed-original-custody-helper",I.files.helper.body.includes('"custody_helper":"5ada0e48be9129a3c702118bedc9dbced21faf18"'));
check("no-execution-imports",!/\b(?:subprocess|socket|urllib|requests|Popen|os\.system|execv)\b/.test(I.files.helper.body));
check("no-current-authority-in-binding",!["current","reservation","consumed","activation","native_context"].some(k=>Object.hasOwn(bindings,k)));
check("metadata-only-actual",actual.status==="PASS_COMPLETE_METADATA_INTAKE_NO_CURRENT_AUTHORITY_OR_ENTRY"&&actual.native_actions===0&&actual.source_entries===0&&actual.provider_object_reads===0&&actual.provider_rows===124&&actual.runtime_metadata_rows===1497&&equal(actual.query_counts,[0,0,4,4]));
check("metadata-actual-identities",equal(actual.helper,I.files.helper.pin)&&equal(actual.target,I.files.target.pin)&&equal(actual.source_bindings,I.files.bindings.pin));
check("packet-status",packet.status==="METADATA_PREPARATION_ONLY_CURRENT_AUTHORITY_AND_NATIVE_NOT_ENTERED"&&packet.source_entries===0&&packet.native_actions===0&&packet.provider_object_reads===0);
check("packet-no-current-gate",packet.not_present.includes("current public reservation")&&packet.not_present.includes("fresh current-consumption union")&&packet.not_present.includes("CONFIG.local.json"));
return{schema:"p196.c72.metadata-helper-peer.actual.v1",status:checks.every(x=>x.pass)?"PASS_BOUNDED_METADATA_HELPER_DELTA":"FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:I.scope,native_actions:0,python_executions:0,provider_object_reads:0};