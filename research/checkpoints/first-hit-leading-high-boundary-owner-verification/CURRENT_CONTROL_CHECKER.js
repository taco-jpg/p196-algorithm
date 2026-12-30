function checkLeadingBoundaryControls(D,H,U){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const r=D.runner.raw,w=D.workflow.raw,t=D.template.obj,m=D.manifest.obj,id=D.identities.obj,c=D.closure.obj,p=D.source_peer.obj,a=D.donor_addon.obj,ad=D.donor_admission.obj,target=D.target,paths=D.paths;
 const ed=D.executable_delta.obj;
 for(const [name,current,baseline,delta]of[["runner",r,D.baseline_runner.raw,ed.runner],["workflow",w,D.baseline_workflow.raw,ed.workflow]]){
  let fw=baseline;
  for(const g of delta.groups){const n=fw.split(g.old_text).length-1;ck(name+" current span: "+g.label,n===g.occurrences);fw=fw.split(g.old_text).join(g.new_text);}
  ck(name+" whole forward reconstruction",fw===current);
  let inv=current;for(const g of [...delta.groups].reverse())inv=inv.split(g.new_text).join(g.old_text);
  ck(name+" whole inverse reconstruction",inv===baseline);
  ck(name+" exact current fingerprint",same(H.fingerprint(current),delta.current));
 }
 for(const d of D.metadata_delta.obj.metadata){
  ck(d.name+" metadata whole forward",JSON.stringify(U.applyJsonDelta(D["baseline_"+d.name].obj,d,false),null,2)+"\n"===D[d.name].raw);
  ck(d.name+" metadata whole inverse",JSON.stringify(U.applyJsonDelta(D[d.name].obj,d,true),null,2)+"\n"===D["baseline_"+d.name].raw);
 }
 ck("Exact actual executed runner and workflow origins",D.baseline_runner_origin.commit===ad.actual.head&&D.baseline_workflow_origin.commit===ad.actual.head&&D.baseline_runner_origin.whole_read&&D.baseline_workflow_origin.whole_read);
 ck("Baseline control genuine peer matches actual admission",D.baseline_peer.pin.git_blob_sha1===ad.control_peer.git_blob_sha1&&ad.actual.conclusion==="success"&&ad.validation.comparisons.leaf_stages===3);
 ck("Donor identity matches actual admitted object",["module","bytes","sha256","git_blob_sha1","permissions"].every(k=>a.identity[k]===ad.object[k]));
 ck("Donor admission locator exact",a.identity.root_admission.git_blob_sha1===D.donor_admission.pin.git_blob_sha1&&a.identity.root_admission.bytes===D.donor_admission.pin.bytes&&a.identity.root_admission.sha256===D.donor_admission.pin.sha256);
 ck("New donor carrier has exact eight supported original parts",a.carrier.encoding==="base64"&&a.carrier.parts.length===8&&a.carrier.parts.every(x=>x.commit==="ac5ed74e2793d0752f7d8e9bab2caecf023e2d3d"&&/^[0-9a-f]{40}$/.test(x.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(x.sha256)));
 ck("Original184 carrier records literal",same(m.objects.slice(0,184),D.baseline_manifest.obj.objects));
 ck("Original200 identity records literal",same(id.objects.slice(0,200),D.baseline_identities.obj.objects));
 ck("Sole appended carrier and identity exact",same(m.objects[184],a.carrier)&&same(id.objects[200],a.identity));
 ck("Original three archive definitions exact",same(m.archives,D.baseline_manifest.obj.archives));
 ck("Original accepted import entries exact",Object.keys(D.baseline_manifest.obj.accepted_imports).every(n=>same(m.accepted_imports[n],D.baseline_manifest.obj.accepted_imports[n])));
 ck("Only admitted297 added to provider graph",Object.keys(m.accepted_imports).length===185&&same(m.accepted_imports[a.identity.module],a.accepted_imports[a.identity.module]));
 ck("New target excluded from accepted graph and providers",!(target.module in m.accepted_imports)&&!m.objects.some(x=>x.module===target.module));
 const selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);
 ck("Selected order retains184 then adds admitted297",same(selected,[...D.baseline_identities.obj.current_selected_providers,a.identity.module])&&same(selected,id.current_selected_providers));
 const graph={...m.accepted_imports,[target.module]:target.source_imports},seen=new Set(),active=new Set();
 function visit(n){if(n==="Std")return;if(active.has(n))throw Error("cycle");if(seen.has(n))return;active.add(n);if(!graph[n])throw Error("missing "+n);for(const d of graph[n])visit(d);active.delete(n);seen.add(n);}
 visit(target.module);
 ck("Exact reachable185 provider closure",seen.size===186&&selected.every(n=>seen.has(n))&&Object.keys(m.accepted_imports).every(n=>seen.has(n)));
 ck("Closure graph and target imports match",same(c.graph,graph)&&same(c.direct_imports,[a.identity.module])&&same(target.source_imports,c.direct_imports));
 ck("Closure topological order valid",c.topological_order.length===186&&new Set(c.topological_order).size===186&&c.topological_order.every(n=>graph[n].every(d=>d==="Std"||c.topological_order.indexOf(d)<c.topological_order.indexOf(n))));
 const counts={providers:m.objects.length,historical_identities:id.objects.length,git_carrier_parts:m.objects.reduce((v,x)=>v+x.parts.length,0),archive_object_members:m.objects.filter(x=>x.encoding==="archive-member").length,archives:Object.keys(m.archives).length,archive_download_bytes:29394818,decoded_object_bytes:m.objects.reduce((v,x)=>v+x.expected_object.bytes,0)};
 ck("Current exact185/201/92/138/3 counts and142292744 bytes",same(counts,{providers:185,historical_identities:201,git_carrier_parts:92,archive_object_members:138,archives:3,archive_download_bytes:29394818,decoded_object_bytes:142292744}));
 ck("All count metadata joins",same(counts,t.expected_provider_counts)&&same(counts,c.counts)&&same(counts,m.selected_provider_counts));
 ck("Current identity hash joins",m.physical_custody_sha256===D.identities.pin.sha256&&t.physical_custody_sha256===D.identities.pin.sha256&&r.includes('PHYSICAL_CUSTODY_GIT = "'+D.identities.pin.git_blob_sha1+'"'));
 ck("Current manifest and closure pins join",same(t.closed_manifest,D.manifest.pin)&&same(t.exact_selected_closure,D.closure.pin)&&same(c.manifest,D.manifest.pin)&&same(c.identities,D.identities.pin));
 ck("Genuine source peer binds exact current source and full audit",same(p.source,D.source.pin)&&same(p.full_audit,D.audit.pin)&&p.decision==="PASS_SOURCE_ONLY_NATIVE_PENDING");
 ck("Genuine source interface10/1 and4+4 retained",same(p.interfaces.source_input_counts,[10,1])&&same(p.interfaces.literal_input_counts,[10,1])&&p.interfaces.source_outputs===4&&p.interfaces.audit_outputs===4);
 ck("Source publication paths whole-read",["source","audit","source_peer"].every(n=>D[n+"_origin"].whole_read&&D[n+"_origin"].blob_sha===D[n].pin.git_blob_sha1));
 ck("Operative target source and audit fingerprints exact",same(target.source_pin,[D.source.pin.bytes,D.source.pin.sha256])&&target.source_git_sha1===D.source.pin.git_blob_sha1&&same(target.audit_pin,[D.audit.pin.bytes,D.audit.pin.sha256])&&target.audit_git_sha1===D.audit.pin.git_blob_sha1);
 ck("Current target source review origin exact",same(target.source_review_origin,D.source_peer_origin)&&target.source_review_blob===D.source_peer.pin.git_blob_sha1);
 const commands=raw=>raw.split("\n").filter(x=>/^#(check|print axioms) /.test(x));
 ck("Four exact source and four exact audit commands",same(target.source_commands,commands(D.source.raw))&&same(target.audit_commands,commands(D.audit.raw))&&target.source_commands.length===4&&target.audit_commands.length===4);
 ck("Exact source and audit imports",same(D.source.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),target.source_imports)&&same(D.audit.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),target.audit_imports));
 ck("Two exact predicates and two literal/public declarations",target.predicate_declarations===(D.source.raw.match(/^def /gm)||[]).length&&target.predicate_declarations===2&&target.literal_declarations===2&&target.public_theorem_declarations===2);
 ck("Single target remains disabled",JSON.parse(JSON.parse(r.match(/^TARGETS = json.loads\((.+)\)$/m)[1])).length===1&&target.enabled===false&&target.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY"&&t.maximum_new_targets===1&&t.enabled===false&&m.activation_enabled===false);
 ck("Fresh owner/control/claim/ACT authority stays null",["activation_id","approved_preparation_commit","current_control_review_pin","owner_authorization","legacy_preflight","authority_delta_review","operative_ledger","source_consumption_record","current_root_ledger","current_genuine_control_review","physical_installation"].every(k=>t[k]===null));
 ck("Distinct source claim and activation filenames",t.claim_path.endsWith("/"+D.source.pin.sha256+".json")&&t.activation_path===paths.packet+"/activations/"+D.source.pin.sha256+".json"&&w.split(D.source.pin.sha256).length-1===2);
 ck("New workflow identity bound in runner and template",r.includes('"/'+paths.workflow+'@refs/heads/main"')&&t.workflow_path===paths.workflow&&w.includes('workflow=fetch("'+paths.workflow+'"'));
 ck("Runner hash bound twice in workflow and template",w.split(D.runner.pin.sha256).length-1===2&&t.approved_runner_sha256===D.runner.pin.sha256&&t.approved_workflow_sha256===D.workflow.pin.sha256);
 ck("Shared concurrency and read-only permissions unchanged",w.includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false")&&w.includes("permissions:\n  actions: read\n  contents: read"));
 ck("All strict gates and resource envelope unchanged",same(t.limits,D.baseline_template.obj.limits)&&t.runner_budget_seconds===750&&same(t.required_leaf_actions,["compile","default_replay","full_literal_audit"])&&same(target.required_leaf_stage_order,t.required_leaf_actions)&&target.required_leaf_stage_count===3);
 ck("Current labels describe LeadingHighBoundary",r.includes("PASS_FIRST_HIT_LEADING_HIGH_BOUNDARY_THREE_GATES")&&r.includes("p196-first-hit-leading-high-boundary-native-result-v1")&&t.required_activation_status==="OWNER_APPROVED_FIRST_HIT_LEADING_HIGH_BOUNDARY_THREE_GATES");
 const install=D.installation.obj,files=install.operative_files;
 ck("Ten operative installation paths unique",files.length===10&&new Set(files.map(x=>x.path)).size===10);
 ck("Physical source and audit aliases exactly match staging",files.find(x=>x.role==="source").path===paths.packet+"/"+target.source_archive_path&&files.find(x=>x.role==="audit").path===paths.packet+"/"+target.audit_archive_path&&files.find(x=>x.role==="audit").git_blob_sha1===D.audit.pin.git_blob_sha1);
 ck("Published literal origin remains original filename",files.find(x=>x.role==="audit").origin.path===D.audit_origin.path&&D.audit_origin.path.endsWith("CoreLiteralAudit.lean.txt")&&target.audit_archive_path.endsWith("CoreAudit.lean.txt"));
 ck("Standard pins physical alias retained",files.find(x=>x.role==="standard_runtime").git_blob_sha1===D.standard_pin.git_blob_sha1&&files.find(x=>x.role==="standard_runtime").path===paths.packet+"/STANDARD_LIBRARY_PINS.json");
 ck("Identity and closed-manifest physical aliases exact",files.find(x=>x.role==="identities").path.endsWith("/ACCEPTED_OBJECT_IDENTITIES_201.json")&&files.find(x=>x.role==="identities").git_blob_sha1===D.identities.pin.git_blob_sha1&&files.find(x=>x.role==="manifest").git_blob_sha1===D.manifest.pin.git_blob_sha1);
 ck("Fresh genuine Root review installation is unresolved",install.current_control_review_installation.pin===null&&install.current_control_review_installation.authoritative_reviewer==="Root797"&&install.ACT===null);
 ck("Source/control authorship is distinguished",t.current_source_authority.source_reviewer==="/root/uniform_gluing"&&t.current_source_authority.current_control_author==="/root/cap_continuation"&&t.current_source_authority.current_control_reviewer_required.includes("Root797"));
 ck("Provider execution remains forbidden",t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0&&target.provider_scope.provider_execution_permitted===false&&c.provider_compile===0&&c.provider_replay===0);
 ck("No current target failure/charge inherited",t.current_target_attempt_status==="DISABLED_NEW_SOURCE_NATIVE_UNENTERED"&&!t.actual_failed_source_baseline&&t.current_admitted297_donor.charged_to_current_target===false&&t.historical_donor_original_source_failure.already_charged_once===true);
 return{schema:"P196_LEADING_HIGH_BOUNDARY_CURRENT_AUTHOR_COMPARISONS_V1",count:checks.length,checks,failed:checks.filter(x=>!x.pass),native_executions:0,provider_payload_reads:0,provider_executions:0,historical_suite_reruns:0,source_suite_reruns:0,authority_claims:0,ref_writes:0};
}
