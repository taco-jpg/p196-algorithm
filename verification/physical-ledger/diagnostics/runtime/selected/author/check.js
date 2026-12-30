return function check(H,SOURCEraw,baselineRaw) {
 const checks=[],models=[],need=(label,v)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const S=JSON.parse(SOURCEraw),B=JSON.parse(baselineRaw),F={},before={},selected={};
 need("exact-whole-runtime-predecessor",H.pin(baselineRaw).git_blob==="65ffce76a0ee6ab625bb279d09a3dc51b1ddf25c");
 need("compatible-source-schema",S.schema==="p196.post14d.runtime-integration.SOURCE.v1");
 for(const r of B.records)if(typeof r.complete_utf8==="string")before[r.role]=r.complete_utf8;
 for(const r of S.records){
   need("unique-record:"+r.role,!Object.hasOwn(selected,r.role));selected[r.role]=r;
   if(r.delivery==="inline"){need("whole-current-record:"+r.role,typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity));F[r.role]=r.complete_utf8;}
   else {
     need("retained-complete-external-selector:"+r.role,r.delivery==="whole_git_blob"&&r.required===true&&r.identity&&r.identity.bytes>0&&/^[0-9a-f]{40}$/.test(r.identity.git_blob)&&/^[0-9a-f]{64}$/.test(r.identity.sha256));
     const old=B.records.find(x=>x.role===r.role);
     need("prior-whole-reviewed-external-or-exact-before:"+r.role,old?same(r.identity,old.identity):r.role==="history/accepted-runtime-SOURCE.json"&&same(r.identity,H.pin(baselineRaw))||
       r.role==="history/post14d-SOURCE.before.json"&&same(r.identity,B.post14d_source));
   }
 }
 need("exact-record-count",S.record_count===S.records.length&&S.inline_count===Object.keys(F).length&&S.external_count===S.records.length-Object.keys(F).length);
 const diagnostic=JSON.parse(F["context/post14d-SOURCE.json"]);
 const D=Object.fromEntries(diagnostic.records.map(x=>[x.role,x.raw]));
 const adoption=JSON.parse(F["context/post14d-source-adoption.json"]);
 need("diagnostic-whole-source",H.pin(F["context/post14d-SOURCE.json"]).git_blob==="46cbf5f277c75457f97efc4cdeaf338fb4fd5471");
 need("genuine-root-diagnostic-review",H.pin(F["context/post14d-source-adoption.json"]).git_blob==="c5b02969d6f298f3c85b0dba27b021f2f398fa1f"&&adoption.status==="ACCEPTED_DIAGNOSTIC_ONLY_SOURCE");
 need("independent-root-review-selected-literally",F["context/post14d-independent-review.json"]===F["context/post14d-source-adoption.json"]);
 need("helper-exact-current-root-selection",F["bundle/integrate_post14d.py"]===D["current/integrate_post14d.py"]&&H.pin(F["bundle/integrate_post14d.py"]).git_blob===adoption.current_operative.helper);
 need("tests-exact-current-root-selection",F["bundle/test_integrate_post14d.py"]===D["current/test_integrate_post14d.py"]&&H.pin(F["bundle/test_integrate_post14d.py"]).git_blob===adoption.current_operative.tests);
 need("original-helper-whole-join",before["bundle/integrate_post14d.py"]===D["before/integrate_post14d.py"]);
 need("original-tests-whole-join",before["bundle/test_integrate_post14d.py"]===D["before/test_integrate_post14d.py"]);
 const build=new Function(F["author/build.js"])()(H,baselineRaw,F["context/post14d-SOURCE.json"],F["context/post14d-source-adoption.json"]);
 need("six-exact-operative-pairs",build.pairs.length===6&&Object.keys(build.afterimages).length===6);
 for(const [role,raw]of Object.entries(build.afterimages))need("exact-builder-afterimage:"+role,F[role]===raw);
 const correspondence=JSON.parse(F["evidence/diagnostic-runtime-correspondence.json"]);
 need("whole-pair-records-reproduced",equal(correspondence.pairs,build.pairs));
 function splice(a,n,old,b){const out=new Uint8Array(a.length-old+b.length);out.set(a.slice(0,n));out.set(b,n);out.set(a.slice(n+old),n+b.length);return out;}
 for(const p of correspondence.pairs){
   need("pair-before-whole:"+p.role,same(H.pin(p.before.complete_utf8),p.before.identity)&&p.before.complete_utf8===before[p.role]);
   need("pair-after-whole:"+p.role,same(H.pin(p.after.complete_utf8),p.after.identity)&&p.after.complete_utf8===F[p.role]);
   let v=H.utf8(p.before.complete_utf8);
   for(const [i,s]of p.spans.entries()){
     const a=H.utf8(s.before_utf8),b=H.utf8(s.after_utf8);
     need("span-preimage:"+p.role+":"+i,Number.isInteger(s.offset_utf8)&&s.offset_utf8>=0&&H.sha256(v.slice(s.offset_utf8,s.offset_utf8+a.length))===H.sha256(a));
     v=splice(v,s.offset_utf8,a.length,b);
   }
   need("whole-forward:"+p.role,same(H.identity(v),p.after.identity));
   for(const [j,s]of [...p.spans].reverse().entries()){
     const a=H.utf8(s.before_utf8),b=H.utf8(s.after_utf8);
     need("span-inverse-preimage:"+p.role+":"+j,H.sha256(v.slice(s.offset_utf8,s.offset_utf8+b.length))===H.sha256(b));
     v=splice(v,s.offset_utf8,b.length,a);
   }
   need("whole-inverse:"+p.role,same(H.identity(v),p.before.identity));
 }
 const spec=JSON.parse(F["bundle/runtime-spec.json"]),oldSpec=JSON.parse(before["bundle/runtime-spec.json"]);
 const control=JSON.parse(F["controller/Root-controls.template.json"]);
 const code=F["bundle/integration_controller.py"];
 need("thirteen-current-helper-cases",spec.post14d_case_count===13&&adoption.current_operative.required_python_cases===13);
 need("twelve-current-controller-cases",spec.wrapper_case_count===12&&equal(spec.wrapper_cases,oldSpec.wrapper_cases));
 need("collection-uses-current-spec-count",code.includes('expected = SPEC["post14d_case_count"] if a.suite == "post14d" else SPEC["wrapper_case_count"]'));
 need("outer-result-uses-current-spec-count",code.includes('result.get("count") == (SPEC["post14d_case_count"] if name == "post14d" else SPEC["wrapper_case_count"])')&&!code.includes('result.get("count") == 12'));
 need("all-three-outcome-counters-required",code.includes('result.get("failures") == result.get("errors") == result.get("skips") == 0'));
 need("truthful-current-case-label",code.includes('"EXACT_SELECTED_ACTUAL_OWNED_CASES"')&&!code.includes('"TWELVE_ACTUAL_OWNED_CASES"'));
 const specExpected=JSON.parse(JSON.stringify(oldSpec));
 specExpected.post14d_source=H.pin(F["context/post14d-SOURCE.json"]);
 specExpected.bundle_files["integrate_post14d.py"]=H.pin(F["bundle/integrate_post14d.py"]);
 specExpected.bundle_files["test_integrate_post14d.py"]=H.pin(F["bundle/test_integrate_post14d.py"]);
 specExpected.post14d_case_count=13;
 specExpected.accepted_inputs.post14d_source_adoption=H.pin(F["context/post14d-source-adoption.json"]);
 specExpected.post14d_independent_review=H.pin(F["context/post14d-source-adoption.json"]);
 specExpected.post14d_predicate_baseline=build.afterimages["bundle/runtime-spec.json"]&&spec.post14d_predicate_baseline;
 need("spec-only-declared-seven-fields",equal(spec,specExpected));
 need("all-resource-and-representation-caps-literal",equal(spec.limits,oldSpec.limits)&&equal(S.execution.limits,B.execution.limits));
 need("all-original-export-identities-literal",equal(spec.export_outputs,oldSpec.export_outputs));
 need("all-failed-original-report-identities-literal",equal(spec.historical_reports,oldSpec.historical_reports));
 need("baseline-and-target-literal",equal(spec.target,oldSpec.target)&&equal(spec.baseline,oldSpec.baseline)&&equal(spec.source_base,oldSpec.source_base));
 for(const name of build.unchanged_bundle_files)need("unchanged-bundle:"+name,same(S.bundle_files[name],B.bundle_files[name])&&equal(control.bundle_files[name],B.bundle_files[name]));
 for(const role of build.unchanged_controller_support)need("unchanged-mechanism:"+role,F[role]===before[role]);
 for(const [name,p] of Object.entries(S.bundle_files)){
   need("whole-bundle-selector:"+name,same(p,selected["bundle/"+name].identity)&&same(p,control.bundle_files[name]));
   if(typeof F["bundle/"+name]==="string")need("whole-current-bundle:"+name,same(H.pin(F["bundle/"+name]),p));
 }
 need("current-root-diagnostic-input",same(control.post14d_source_adoption,H.pin(F["context/post14d-source-adoption.json"]))&&equal(spec.accepted_inputs,S.accepted_inputs));
 need("current-specification-pin",same(control.specification,H.pin(F["bundle/runtime-spec.json"])));
 need("inert-control-remains-inert",control.status==="INERT_SOURCE_ONLY"&&control.authority===null&&control.controller_source===null&&control.root_source_review===null&&control.independent_source_review===null&&control.root_input_review===null);
 need("all-current-actual-fields-null",["actual_controller","authority","current_Python","current_integration","current_canonical_gates","current_inventory","current_custody_publication","current_native_acceptance","current_final_generation","current_upload_admission"].every(k=>S[k]===null));
 need("no-native-or-original-expansion",equal(S.original_scope,B.original_scope)&&S.execution.native_commands===0&&equal(S.execution.unchanged_gates,B.execution.unchanged_gates)&&equal(S.publication,B.publication)&&equal(S.artifact_publication,B.artifact_publication));
 need("same-independent-upload-guard",F["controller/upload_guard.py"]===before["controller/upload_guard.py"]&&H.pin(F["controller/upload_guard.py"]).git_blob==="358dcd7930edc0196f9355bdac47ca17f790ac1f");
 const rendered=new Function(F["controller/render.js"])()(H,F["controller/bootstrap.py"],F["controller/Root-controls.template.json"],F["controller/upload_guard.py"]);
 need("whole-inert-workflow-exact",rendered.workflow===F["controller/workflow.yml"]&&same(rendered.identity,S.workflow.inert));
 need("every-current-run-body-under-provider-cap",rendered.run_lengths.every(n=>n<=21000)&&equal(rendered.run_lengths,S.workflow.run_lengths));
 need("workflow-complete-upload-still-admitted-only",rendered.workflow.includes("steps.evidence_admission.outputs.complete == 'true'")&&rendered.workflow.includes("steps.evidence_admission.outputs.diagnostic == 'true'"));
 need("literal-workflow-step-domain",equal(rendered.workflow.split("\n").filter(x=>/^      - name:|^        uses:|^          ref:|^    timeout-minutes:|^  contents:/.test(x)),before["controller/workflow.yml"].split("\n").filter(x=>/^      - name:|^        uses:|^          ref:|^    timeout-minutes:|^  contents:/.test(x))));
 need("bounded-bootstrap-input-count",Object.keys(control.bundle_files).length+6<=32&&Object.keys(control.bundle_files).length<=20);
 const methods=r=>[...r.matchAll(/^    def (test[^(]+)\(/gm)].map(x=>x[1]);
 need("current-helper-thirteen-methods",methods(F["bundle/test_integrate_post14d.py"]).length===13);
 need("current-controller-twelve-methods",methods(F["bundle/test_integration_controller.py"]).length===12);
 need("literal-controller-method-bodies",F["bundle/test_integration_controller.py"]===before["bundle/test_integration_controller.py"]);
 const failure=JSON.parse(F["evidence/original-failed-integration-critical-DATA.json"]);
 need("whole-authenticated-critical-data",H.pin(F["evidence/original-failed-integration-critical-DATA.json"]).git_blob==="f5d72d836e4c873a8900885c096e56573c4a7ed3");
 need("whole-original-admission",same(H.pin(failure.original_admission.raw),failure.original_admission.identity));
 const admission=JSON.parse(failure.original_admission.raw);
 need("exact-original-upload-admission",admission.status==="BOUNDED_COMPLETE_SELECTED_SET"&&admission.selection.complete_existing_selected_set===true);
 for(const r of failure.records){
   need("whole-original-critical-record:"+r.path,same(H.pin(r.raw),r.identity));
   const rows=admission.selection.files.filter(x=>x.path===r.path);
   need("original-admission-member-join:"+r.path,rows.length===1&&same(rows[0].identity,r.identity));
 }
 const f=failure.records.find(r=>r.path.endsWith("/integration/failure.json")),fr=JSON.parse(f.raw);
 need("original-refusal-preserved",fr.status==="FAILED"&&fr.stage==="exact-later-composition"&&fr.exception_type==="Refusal"&&!Object.hasOwn(fr,"diagnostic")&&!Object.hasOwn(fr,"message"));
 need("original-fixed-export-only",fr.actual_export_authenticated===true&&equal(Object.keys(fr.outputs_completed),["fixed14d.manifest.json"])&&same(fr.outputs_completed["fixed14d.manifest.json"],spec.export_outputs["manifest.after.json"]));
 need("no-original-mutation-or-native",fr.repository_mutated===false&&fr.refs_changed===false&&fr.native_commands===0&&fr.current_acceptance===null);
 need("original-case-credit-qualified",failure.observations.wrapper_cases_passed===12&&failure.observations.post14d_cases_passed===12&&S.diagnostic_continuation.current_case_execution===null);
 need("no-inferred-cause",S.diagnostic_continuation.actual_refused_invariant===null);
 const model=(label,value)=>{models.push({label,pass:!!value,scope:"Owned pure-JavaScript scalar or deterministic renderer model; not Python execution."});if(!value)throw Error(label);};
 const admit=(name,r)=>r.complete===true&&r.successful===true&&r.count===(name==="post14d"?spec.post14d_case_count:spec.wrapper_case_count)&&r.failures===0&&r.errors===0&&r.skips===0;
 const good={complete:true,successful:true,count:13,failures:0,errors:0,skips:0};
 model("post14d-thirteen-success",admit("post14d",good));
 model("wrapper-twelve-success",admit("wrapper",{...good,count:12}));
 model("old-twelve-cannot-credit-thirteen",!admit("post14d",{...good,count:12}));
 model("wrapper-thirteen-is-not-twelve",!admit("wrapper",good));
 model("partial-suite-refuses",!admit("post14d",{...good,complete:false}));
 model("unsuccessful-suite-refuses",!admit("post14d",{...good,successful:false}));
 model("error-refuses",!admit("post14d",{...good,errors:1}));
 model("failure-refuses",!admit("post14d",{...good,failures:1}));
 model("skip-refuses",!admit("post14d",{...good,skips:1}));
 model("overcount-refuses",!admit("post14d",{...good,count:14}));
 let synthetic=JSON.parse(JSON.stringify(control));
 synthetic.status="GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW";
 for(const k of ["controller_source","root_source_review","independent_source_review","root_input_review"])synthetic[k]=H.pin("owned synthetic renderer fixture; no actual authority\n");
 synthetic.authority={enabled:true,activation_limit:1,target:synthetic.target};
 const late=new Function(F["controller/render.js"])()(H,F["controller/bootstrap.py"],JSON.stringify(synthetic)+"\n",F["controller/upload_guard.py"]);
 model("owned-current-controls-render-under-cap",late.run_lengths.every(n=>n<=21000));
 model("owned-render-keeps-exact-upload-guard",same(late.upload_guard,H.pin(F["controller/upload_guard.py"])));
 let refused=false;synthetic.root_source_review=null;
 try{new Function(F["controller/render.js"])()(H,F["controller/bootstrap.py"],JSON.stringify(synthetic)+"\n",F["controller/upload_guard.py"]);}catch(e){refused=true;}
 model("missing-current-review-refuses",refused);
 return {schema:"p196.post14d.runtime-diagnostic-successor.check.v1",status:"PASS_FINITE_SOURCE_CORRESPONDENCE_ONLY",
  source:H.pin(SOURCEraw),predecessor:H.pin(baselineRaw),conditions:checks.length,checks,qualified_JS_models:models,
  pairs:build.pairs.length,spans:build.pairs.reduce((n,p)=>n+p.spans.length,0),whole_current_inline_records:Object.keys(F).length,
  inherited_external_records:S.external_count,external_scope:"Exact selected identities and prior complete review retained; unchanged external bodies are not freshly fetched or re-executed by this finite check.",
  current_case_requirements:{post14d:13,controller:12,upload_guard:6},
  actual_Python:null,actual_integration:null,actual_refused_invariant:null,authority:null,
  original_requests:0,native_commands:0,ref_mutations:0};
};