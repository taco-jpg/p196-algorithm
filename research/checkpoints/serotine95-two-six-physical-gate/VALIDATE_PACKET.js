function validateTwoSixGate(x) {
  const checks=[];const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
  const digest=s=>x.sha256(x.utf8(s));
  const apply=(base,patches,back=false)=>{
    let s=base;for(const p of back?[...patches].reverse():patches){
      const a=back?p.after:p.before,b=back?p.before:p.after;
      if(s.split(a).length-1!==p.occurrences)throw Error("literal count "+p.id);
      s=s.split(a).join(b);
    }return s;
  };
  add("complete_controller_forward",apply(x.baseline,x.delta.controller_literal_replacements)===x.controller,"Every literal patch is counted.");
  add("complete_controller_inverse",apply(x.controller,x.delta.controller_literal_replacements,true)===x.baseline,"Complete original74773B source reconstructed.");
  add("complete_workflow_forward",apply(x.base_workflow,x.delta.workflow_literal_replacements)===x.workflow,"Exact original workflow substitutions.");
  add("complete_workflow_inverse",apply(x.workflow,x.delta.workflow_literal_replacements,true)===x.base_workflow,"Complete original2992B workflow reconstructed.");
  const s=x.scope,t=x.target,r=x.review,c=x.closure;
  add("unfrozen_no_root_approval_invented",s.status==="UNFROZEN"&&s.activation_base===null&&s.source_commit===null&&s.source_snapshot_commit===null&&s.root_control_review===null&&x.controller.includes("SOURCE_PACKET_COMMIT=None"),"Root-only freeze fields remain null.");
  add("one_new_target_three_stages",s.targets.length===1&&s.new_module_count===1&&s.new_endpoint_count===1&&s.new_native_stage_count===3&&t.endpoints.length===1,"No pending NineNine target is scheduled.");
  add("six_old_modules_zero_old_native",s.old_module_count===6&&s.selected_old_modules.length===6&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0),s.selected_old_modules);
  add("exact_target_source",x.utf8(x.source).length===t.source_bytes&&digest(x.source)===t.source_sha256&&t.source_sha256==="88405a79263885d1f4609169f9062374c17eda14abb7163f27f2e5bb6d8c2714","Unchanged correctedb0f5 source.");
  add("exact_target_audit",x.utf8(x.audit).length===t.audit_bytes&&digest(x.audit)===t.audit_sha256&&t.audit_sha256==="4975e025ca9152f313b9c2ab124cd92d5ee0e94eb5cc8882e0721ce361952d1d","Unchanged full imported audit.");
  add("authentic_review_bytes",x.utf8(x.review_raw).length===t.review.bytes&&digest(x.review_raw)===t.review.sha256,"Original1f83 review bytes reused.");
  add("existing_review_schema_compatible",r.schema==="p196-independent-source-api-review-v1"&&r.status===t.review.status&&r.module===t.module&&r.reviewed_commit===t.source_origin_commit&&JSON.stringify(r.endpoints)===JSON.stringify(t.endpoints)&&r.checks_failed===0&&r.blockers.length===0&&t.review.format==="expanded-reviewed-commit","No review-schema adapter.");
  for(const role of ["source","audit"])add("review_"+role+"_pins",r[role].bytes===t[role+"_bytes"]&&r[role].sha256===t[role+"_sha256"]&&r[role].git_blob_sha1===t[role+"_git_blob"]&&r[role].path===t[role+"_origin_path"],r[role]);
  const begin=x.source.indexOf("theorem "+t.endpoints[0].split(".").pop()+"\n")+"theorem ".length+t.endpoints[0].split(".").pop().length+1;
  const full=x.source.slice(begin,x.source.indexOf(" := by",begin)).trim();
  const ab=x.audit.indexOf("example\n")+8,expanded=x.audit.slice(ab,x.audit.indexOf(" :=",ab)).trim();
  add("full_expanded_type_matches_existing_preflight",full===expanded&&full===r.full_public_type.trim()&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,"Exact baseline preflight extraction.");
  add("qualified_source_audit_queries",JSON.stringify([...x.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(t.source_axiom_commands)&&JSON.stringify([...x.audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(t.endpoints)&&[...x.audit.matchAll(/^example\b/gm)].length===1,"One source axiom query 和 one full imported example.");
  add("source_manifest_target_exact",JSON.stringify(x.source_manifest.targets)===JSON.stringify(s.targets),"Scope 和 source manifest are identical.");
  add("scope_descriptor_hashes",digest(x.files["ADDITIONAL_INTAKES.json"])===s.additional_intakes_sha256&&digest(x.files["DEPENDENCY_CLOSURE.json"])===s.full_closure_sha256&&digest(x.alignment_raw)===s.alignment_intake_sha256&&digest(x.original_two_raw)===s.original_two_intake_sha256,"Actual prepared serialized bytes.");
  add("closure_counts_and_order",JSON.stringify(c.old_modules)===JSON.stringify(s.selected_old_modules)&&JSON.stringify(c.new_modules)==JSON.stringify([t.module])&&JSON.stringify(c.new_endpoints)===JSON.stringify(t.endpoints)&&JSON.stringify(c.project_order)===JSON.stringify([...s.selected_old_modules,t.module]),c.project_order);
  const seen=new Set(["Std"]);let topo=true;for(const m of c.project_order){if(!(c.edges[m]||[]).every(d=>seen.has(d)))topo=false;seen.add(m);}
  add("closure_topological",topo&&Object.keys(c.edges).length===7,"Each import precedes its consumer.");
  const reached=new Set();function visit(m){if(reached.has(m)||m==="Std")return;reached.add(m);for(const d of c.edges[m]||[])visit(d);}visit(t.module);
  add("closure_has_no_unused_project_provider",reached.size===7&&c.project_order.every(m=>reached.has(m)),"Exactly six project imports are reachable.");
  add("unready_or_unrelated_modules_absent",c.project_order.every(m=>!/(NineNine|FifthColumnArithmetic|TemporalResidues|HundredControls|FourthColumnClassifier)/.test(m)),"No NineNine, FifthArithmetic, Temporal, Control4, or old finite classifier dependency.");
  add("target_direct_imports",JSON.stringify([...x.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(t.source_imports)&&JSON.stringify(c.edges[t.module])===JSON.stringify(t.source_imports)&&JSON.stringify(t.imports)===JSON.stringify(t.source_imports),"Four actual target imports.");
  add("three_original_additional_descriptors",x.additional.schema==="p196-r95-three-additional-original-standalone-inputs-v1"&&x.additional.modules.length===3&&JSON.stringify(x.additional.modules.map(d=>d.expected.module))===JSON.stringify(c.old_modules.slice(3)),"FifthPhysical, SixSupport, TwoSixArithmetic.");
  for(let i=0;i<x.additional.modules.length;i++){
    const d=x.additional.modules[i],e=d.expected,name=e.module.split(".").pop();
    add(name+"_original_descriptor_unchanged",JSON.stringify(d)===JSON.stringify(x.original_descriptors[i]),"Embedded descriptor preserves every original field.");
    add(name+"_original_status_and_identity",d.status==="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED"&&e.run_attempt===1&&e.run_id>0&&/^[a-f0-9]{40}$/.test(e.source_commit)&&/^[a-f0-9]{40}$/.test(e.original_source_packet_commit)&&e.target_index>0,d.original_artifact_metadata);
    add(name+"_imports_exact",JSON.stringify(e.source_imports)===JSON.stringify(c.edges[e.module])&&JSON.stringify(e.imports)===JSON.stringify(c.edges[e.module]),e.imports);
    const ar=d.archive,m=d.original_artifact_metadata;
    add(name+"_authentic_archive_binding",ar.format==="zip"&&ar.bytes===m.bytes&&ar.sha256===m.sha256&&m.raw_payload_status==="VERIFIED_ORIGINAL_BYTES"&&m.run_id===e.run_id&&m.source_commit===e.source_commit&&ar.bytes<=64*1024**2,ar);
    add(name+"_three_original_stage_positions",["compile","replay","audit"].every((kind,k)=>d.stage_receipts[k].member==="stages/"+String(e.target_index).padStart(2,"0")+"-"+kind+".json"&&d.stage_logs[k].member==="logs/"+String(e.target_index).padStart(2,"0")+"-"+kind+".log"&&d.stage_started[k].member==="stages/"+String(e.target_index).padStart(2,"0")+"-"+kind+".started.json"),"Original target index retained; no stage renumbering.");
    add(name+"_genuine_null_keys_and_no_old_native",d.trace===null&&d.canonical_replay_key===null&&d.old_builds===0&&d.old_replays===0&&d.unused_historical_modules_not_restored===true,"Standalone trace/key null.");
    add(name+"_failed_cohort_retained",i===0?d.original_cohort_status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&d.cohort_receipt!==null:d.original_cohort_status==="FAILED"&&d.cohort_receipt===null,"Individual acceptance does not rewrite the original cohort.");
    add(name+"_archive_review_grafted_exact",["archive","intake_review"].every(k=>{const b=d[k],g=x.grafts.find(g=>g.path===b.local_file);return g&&g.git_blob===b.git_blob&&g.bytes===b.bytes&&g.origin.commit===b.commit&&g.origin.path===b.path;}),"Existing original Git blobs; no payload read.");
  }
  const rest=s=>s.slice(s.indexOf("def restore_additional_module("),s.indexOf("\ndef prepare()",s.indexOf("def restore_additional_module(")));
  add("reviewed_partial_cohort_restorer_byte_identical",rest(x.baseline)===rest(x.controller)&&x.utf8(rest(x.controller)).length===11786&&digest(rest(x.controller))==="5fdd2ac2186d7298eeedefbd0754811f642ed155f116adf3d0e2bebb889794a8","Actual1f7b contract exact framing.");
  const st=s=>s.slice(s.indexOf("    def stage("),s.indexOf("    def execute("));
  add("native_stage_only_marker_delta",st(x.controller).replaceAll("R95_TWO_SIX_PHYSICAL","R95_HEAD117")===st(x.baseline),"Compile/replay/audit subprocess, integrity, limits, warnings, receipts unchanged.");
  add("strict_resource_constants_unchanged",['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',"CAP=8*1024**3","BUDGET=1200",'ALLOWED={"propext","Classical.choice","Quot.sound"}'].every(v=>x.controller.includes(v)&&x.baseline.includes(v)),"One CPU,8GiB,1200 aggregate native seconds, strict warnings.");
  add("workflow_limits_permissions_unchanged",["contents: read","actions: read","ulimit -v 8388608","ulimit -s 65536","ulimit -t 1200",'taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200',"fetch-depth: 0"].every(v=>x.workflow.includes(v)&&x.base_workflow.includes(v))&&!/continue-on-error|contents: write/.test(x.workflow),"Same read-only workflow permissions 和 exact limits.");
  add("sole_owned_branch",x.workflow.includes("branches: [research/serotine95-mixed-prefix-20261224]")&&s.activation_branch==="research/serotine95-mixed-prefix-20261224","No alternate ref or dispatch route.");
  const inventory=x.controller.slice(x.controller.indexOf("CONTROL_FILES=("),x.controller.indexOf("\n)\n",x.controller.indexOf("CONTROL_FILES=(")));
  const controlFiles=[...inventory.matchAll(/^ "([^"]+)",$/gm)].map(m=>m[1]);
  add("all_control_files_materialized",controlFiles.every(p=>Object.hasOwn(x.files,p)||x.grafts.some(g=>g.path===p)),controlFiles);
  add("unique_materialized_paths",new Set([...Object.keys(x.files),...x.grafts.map(g=>g.path)]).size===Object.keys(x.files).length+x.grafts.length,"No original blob is silently overwritten.");
  add("genuine_lean_and_review_grafts",x.grafts.some(g=>g.path==="sources/OuterElevenNineSixthColumnTwoSixPhysical.lean.txt"&&g.git_blob===t.source_git_blob)&&x.grafts.some(g=>g.path==="sources/ImportedAudit.lean.txt"&&g.git_blob===t.audit_git_blob)&&x.grafts.some(g=>g.path===t.review.local_file&&g.git_blob===t.review.git_blob),"Original source, full audit, 和 root review copied by Git object identity.");
  add("no_active_workflow_path",Object.keys(x.files).every(p=>!p.startsWith(".github/"))&&x.grafts.every(g=>!g.path.startsWith(".github/")),"Workflow remains excluded .yml.txt only.");
  return {checks,failed:checks.filter(c=>!c.pass)};
}
