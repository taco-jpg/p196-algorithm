// Source-only preparation checks. No network, artifact access, Python, Lean, or native execution.
// Inputs are the complete immutable metadata/text bindings identified in CONTROL_DELTA.json.
function verifySourceInputs(v,U,D){
 const checks=[]; const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw new Error(name);};
 const H=s=>{const b=U.utf8encode(s),g=D.gitCreate(b.length);D.update(g,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const target=v.scope.targets[0],r=v.review;
 for(const [role,text,pin] of [["source",v.newSource,r.source],["audit",v.newAudit,r.audit]]){const h=H(text);for(const k of ["bytes","sha256"])check(role+" genuine "+k,h[k]===pin[k]);check(role+" genuine Git",h.git_blob===pin.git_blob_sha1);check(role+" paired origin",pin.commit===v.sourcePair);}
 const p=v.delta.patch;
 check("exact one proof-local patch count",v.delta.patch_count===1);
 check("one original needle",v.oldSource.split(p.before).length===2);
 check("one revised needle",v.newSource.split(p.after).length===2);
 check("whole source forward",v.oldSource.replace(p.before,p.after)===v.newSource);
 check("whole source inverse",v.newSource.replace(p.after,p.before)===v.oldSource);
 check("old source Git from original scope",H(v.oldSource).git_blob===target.source_git_blob);
 check("audit whole identity unchanged",H(v.newAudit).git_blob===target.audit_git_blob&&H(v.newAudit).sha256===target.audit_sha256);
 check("source review schema",r.schema==="p196-independent-source-api-review-v1");
 check("source review genuine paired commit",r.reviewed_commit===v.sourcePair);
 check("source review module",r.module===target.module);
 check("source review endpoints",eq(r.endpoints,target.endpoints));
 check("source review status",r.status==="SOURCE_API_PASS_NATIVE_PENDING");
 check("source review no blockers",eq(r.blockers,[]));
 check("source review checks_failed zero",r.checks_failed===0);
 check("source review full expanded audit",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("native acceptance remains false",r.native_acceptance===false);
 const imports=[...v.newSource.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim());
 check("all direct source imports unchanged",eq(imports,target.source_imports));
 check("project imports unchanged",eq(imports.filter(x=>x!=="Std"),target.imports));
 check("source axiom queries unchanged",eq([...v.newSource.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.source_axiom_commands));
 check("audit axiom queries unchanged",eq([...v.newAudit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),target.endpoints));
 const ex=[...v.newAudit.matchAll(/^example(?=\s|\()/gm)];
 check("three complete audit examples",ex.length===3&&ex.length===target.endpoints.length);
 for(let i=0;i<target.endpoints.length;i++){
   const e=target.endpoints[i],d="theorem "+e.split(".").pop()+"\n";
   check("unique source declaration "+i,v.newSource.split(d).length===2);
   const start=v.newSource.indexOf(d)+d.length,end=v.newSource.indexOf(" := by",start),raw=v.newSource.slice(start,end),t=raw.trim();
   check("complete source type unchanged "+i,target.public_source_types[e]===d+raw);
   const es=ex[i].index+ex[i][0].length,ee=i+1<ex.length?ex[i+1].index:v.newAudit.length,et=v.newAudit.slice(es,ee);
   const delimiter=/ :=[ \t]*(?:by[ \t]*\n|\n)/.exec(et);check("outer audit delimiter "+i,!!delimiter);
   const at=et.slice(0,delimiter.index).trim();
   check("complete audit type equals source "+i,at===t);
   check("complete audit descriptor unchanged "+i,target.expanded_audit_types[e]===at);
   check("genuine review full source map "+i,r.full_public_types[e].trim()===t);
   check("genuine review full expanded map "+i,r.full_expanded_types[e].trim()===at);
 }
 check("public map exact keys",eq(Object.keys(r.full_public_types).sort(),target.endpoints.slice().sort()));
 check("expanded map exact keys",eq(Object.keys(r.full_expanded_types).sort(),target.endpoints.slice().sort()));
 check("review source original path",r.source.path===v.sourceOriginPath);
 check("review audit original path",r.audit.path===v.auditOriginPath);
 check("dependency closure target order",eq(v.closure.new_modules,v.scope.targets.map(x=>x.module)));
 check("dependency closure old nine",v.closure.old_modules.length===9&&eq(v.closure.old_modules,v.scope.selected_old_modules));
 check("accepted Bound excluded",!v.closure.new_modules.includes(v.closure.accepted_bound_not_selected));
 check("existing engine strict scope",v.scope.new_module_count===2&&v.scope.new_endpoint_count===4&&v.scope.new_native_stage_count===6&&v.scope.old_module_count===9);
 check("whole current source manifest targets equal scope",eq(v.manifest.targets,v.scope.targets));
 return {checks_passed:checks.length,checks_failed:0,checks,source:H(v.newSource),audit:H(v.newAudit),review:H(v.reviewText),old_source:H(v.oldSource)};
}

function verifyControlInputs(v,U,D){
 const checks=[];const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw new Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const H=s=>{const x=U.utf8encode(s),g=D.gitCreate(x.length);D.update(g,x);return {bytes:x.length,sha256:U.sha256(x),git_blob:D.finish(g)};};
 ck("one controller literal occurrence",v.oldController.split(v.patch.before).length===2&&v.controller.split(v.patch.after).length===2);
 ck("complete controller forward exact",v.oldController.replace(v.patch.before,v.patch.after)===v.controller);
 ck("complete controller inverse exact",v.controller.replace(v.patch.after,v.patch.before)===v.oldController);
 ck("controller unchanged byte length",H(v.controller).bytes===H(v.oldController).bytes);
 ck("no workflow changes",v.workflow===v.oldWorkflow);
 ck("42 current original callable spans",v.functions.bindings.length===42&&v.functions.changed_callables.length===0);
 for(const f of v.functions.bindings)ck("complete callable unchanged: "+f.name,f.unchanged&&eq(f.before,f.after));
 ck("whole NativeGate class unchanged",v.functions.complete_native_gate_identical);
 ck("scope targets match actual source manifest",eq(v.scope.targets,v.manifest.targets));
 ck("exact scope 2/4/6/9",v.scope.new_module_count===2&&v.scope.new_endpoint_count===4&&v.scope.new_native_stage_count===6&&v.scope.old_module_count===9);
 ck("activation branch unchanged",v.scope.activation_branch===v.oldScope.activation_branch);
 ck("scope UNFROZEN",v.scope.status==="UNFROZEN");
 ck("current activation base null",v.scope.activation_base===null);
 ck("current root approval null",v.scope.root_control_review===null);
 ck("current peer approval null",v.scope.peer_control_review===null);
 ck("actual fixed source snapshot",/^[0-9a-f]{40}$/.test(v.snapshot)&&v.scope.source_commit===v.snapshot&&v.scope.source_snapshot_commit===v.snapshot);
 ck("actual controller fixed source literal",v.controller.includes('SOURCE_PACKET_COMMIT="'+v.snapshot+'"'));
 ck("source review complete authentic",v.scope.source_api_reviews_complete===true&&v.scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("whole Q9 target unchanged",eq(v.scope.targets[1],v.oldScope.targets[1]));
 ck("whole Q9 manifest target unchanged",eq(v.manifest.targets[1],v.oldManifest.targets[1]));
 const t=v.scope.targets[0],prior=v.oldScope.targets[0];
 for(const k of ["module","endpoints","source_path","audit_path","source_imports","imports","source_axiom_commands","audit_bytes","audit_sha256","audit_git_blob","public_source_types","expanded_audit_types"])ck("unchanged Forward API field "+k,eq(t[k],prior[k]));
 ck("actual source/audit/review common transport",t.source_transport_commit===v.transport&&t.audit_transport_commit===v.transport&&t.review.commit===v.transport);
 ck("genuine original source origin",t.source_origin_commit===v.newReview.reviewed_commit&&t.source_origin_path===v.newReview.source.path);
 ck("genuine original audit origin",t.audit_origin_commit===v.newReview.reviewed_commit&&t.audit_origin_path===v.newReview.audit.path);
 ck("exact source transport path",t.source_transport_path===t.source_path);
 ck("exact audit transport path",t.audit_transport_path===t.audit_path);
 ck("exact review original identity",t.original_source_review.commit===v.newReviewCommit&&t.original_source_review.path===v.newReviewPath);
 const rh=H(v.newReviewText);
 for(const k of ["bytes","sha256","git_blob"]){ck("review copy genuine "+k,t.review[k]===rh[k]);ck("review original genuine "+k,t.original_source_review[k]===rh[k]);}
 for(const k of ["selected_old_modules","alignment_intake_sha256","additional_intakes_sha256","original_two_intake_sha256","full_closure_sha256","raw_original_alignment_acceptance_ready","raw_additional_acceptance_ready","q9_descriptor_sha256","boundary_intake_sha256","raw_boundary_acceptance_ready","boundary_original_custody_status","pending_original_custody_modules","boundary_descriptor_binding","boundary_archive_storage_schema","original_preflight_failure_retirement","checkout_depth2_independent_review"])ck("unchanged original scope binding "+k,eq(v.scope[k],v.oldScope[k]));
 for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])ck("zero old proof/output operation "+k,v.scope[k]===0);
 ck("canonical verifier disabled",v.scope.canonical_verifier_invoked===false);
 for(const k of ["boundary_input","original_additional_intakes","accepted_q9_descriptor","original_nine_context_bindings_unchanged","accepted_bound_not_selected"])ck("unchanged manifest original provenance "+k,eq(v.manifest[k],v.oldManifest[k]));
 ck("unchanged full closure digest",H(v.closureText).sha256===v.scope.full_closure_sha256);
 ck("project graph preserves nine old order",eq(v.closure.old_modules,v.scope.selected_old_modules));
 ck("project graph preserves selected target order",eq(v.closure.new_modules,v.scope.targets.map(x=>x.module)));
 ck("project graph full order exact",eq(v.closure.project_order,[...v.scope.selected_old_modules,...v.scope.targets.map(x=>x.module)]));
 for(const t of v.scope.targets)ck("direct imports unchanged "+t.module,eq(v.closure.edges[t.module],t.source_imports));
 ck("accepted Bound excluded from targets",!v.scope.targets.some(t=>t.module===v.closure.accepted_bound_not_selected));
 ck("existing checkout depth two",/fetch-depth:\s*2/.test(v.workflow));
 ck("immutable supplier depth one fetch retained",v.controller.includes('["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit]'));
 ck("exact original branch environment retained",v.controller.includes('assert os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH'));
 ck("exact parent ancestry guard retained",v.controller.includes('git("merge-base","--is-ancestor",base,"HEAD")'));
 ck("two-file activation comparison retained",v.controller.includes('assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}'));
 ck("native limits retained",v.controller.includes("CAP=8*1024**3")&&v.controller.includes("BUDGET=1200"));
 ck("strict compiler flags retained",v.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 ck("historical engine peer original blob exact",H(v.oldPeerText).git_blob===v.oldScope.peer_control_review.git_blob);
 ck("historical root control original blob exact",H(v.oldRootText).git_blob===v.oldScope.root_control_review.git_blob);
 ck("no historical approval relabeled as current",v.scope.root_control_review===null&&v.scope.peer_control_review===null);
 ck("original failure immutable locator retained",v.failure.original_record_commit===v.base&&v.failure.original_record_path.endsWith("/evidence/run-51863427642-1/ORIGINAL_FAILURE.json"));
 ck("current author source delta exactly one patch",v.authorDelta.patch_count===1&&v.authorDelta.native_acceptance===false);
 ck("new target objects remain unaccepted",v.newReview.native_acceptance===false);
 ck("scope changes exactly 24 leaf entries",v.scopeDiffs.length===24);
 ck("manifest changes exactly 25 leaf entries",v.manifestDiffs.length===25);
 ck("no active native workflow inherited",eq(v.activeWorkflows,["research-serotine95-metadata.yml"]));
 return {checks_passed:checks.length,checks_failed:0,checks};
}

function applyFieldDelta(value,patches,reverse=false){
 const x=JSON.parse(JSON.stringify(value));for(const p of reverse?patches.slice().reverse():patches){
 const ks=p.pointer.slice(1).split("/").map(s=>s.replace(/~1/g,"/").replace(/~0/g,"~"));let obj=x;
 for(const k of ks.slice(0,-1))obj=obj[k];
 const key=ks[ks.length-1],from=reverse?p.after:p.before,to=reverse?p.before:p.after,fromExists=reverse?p.after_present:p.before_present,toExists=reverse?p.before_present:p.after_present;
 if(Object.prototype.hasOwnProperty.call(obj,key)!==fromExists)throw new Error("presence "+p.pointer);
 if(fromExists&&JSON.stringify(obj[key])!==JSON.stringify(from))throw new Error("before "+p.pointer);
 if(toExists)obj[key]=JSON.parse(JSON.stringify(to));else delete obj[key];
 }return x;
}
