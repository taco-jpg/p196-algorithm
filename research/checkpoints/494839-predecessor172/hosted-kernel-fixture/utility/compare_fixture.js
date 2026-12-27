function compareKernelFixture(before, after, regions, controller, manifest, contract, pin) {
  "use strict";
  const checks=[];
  function ck(key,value){checks.push({key,pass:!!value});if(!value)throw Error(key);}
  function methods(s){
    const m=Array.from(s.matchAll(/^    def (\w+)\(/gm));
    const end=s.indexOf("\ndef main(");
    return m.map((x,i)=>({name:x[1],full:s.slice(x.index,i+1<m.length?m[i+1].index:end)}));
  }
  const old=methods(before),now=methods(after),testId=n=>n.match(/^test_(\d+)_/)?.[1];
  const oldTests=old.filter(x=>testId(x.name)),newTests=now.filter(x=>testId(x.name));
  ck("exact35cases",oldTests.length===35&&newTests.length===35);
  ck("same35numberedcases",JSON.stringify(oldTests.map(x=>testId(x.name)))===JSON.stringify(newTests.map(x=>testId(x.name))));
  ck("mandatory35",after.includes("EXPECTED_TESTS = 35"));
  ck("whole_main_exact",before.slice(before.indexOf("\ndef main("))===after.slice(after.indexOf("\ndef main(")));
  let forward=before;
  for(const r of regions){ck("unique_old."+r.method,forward.split(r.old).length===2);forward=forward.replace(r.old,r.new);}
  ck("whole_forward",forward===after);
  let inverse=after;
  for(const r of [...regions].reverse()){ck("unique_new."+r.method,inverse.split(r.new).length===2);inverse=inverse.replace(r.new,r.old);}
  ck("whole_inverse",inverse===before);
  const comparisons=[];
  for(const o of old){
    const id=testId(o.name),n=id?now.find(x=>testId(x.name)===id):now.find(x=>x.name===o.name);
    ck("method_exists."+o.name,!!n);
    const changed=o.full!==n.full;
    ck("method_allowed_change."+o.name,changed===regions.some(r=>r.method===o.name));
    comparisons.push({original_name:o.name,current_name:n.name,changed,old_pin:pin(o.full),new_pin:pin(n.full),...(changed?{old_full:o.full,new_full:n.full}:{unchanged_full:o.full})});
  }
  const helpers=comparisons.filter(x=>!testId(x.original_name));
  ck("seven_old_helpers_exact",helpers.length===7&&helpers.every(x=>!x.changed));
  ck("twenty_eight_old_cases_exact",comparisons.filter(x=>testId(x.original_name)&&!x.changed).length===28);
  ck("audit_failure_AST_regression_exact",!comparisons.find(x=>x.original_name.startsWith("test_18_")).changed);
  ck("qualified_axiom_negative_cases_exact",!comparisons.find(x=>x.original_name.startsWith("test_22_")).changed);
  ck("no_stale_current_family",!/(P196_TERMINAL5365|p196-terminal53-65|C\.PRIOR_NATIVE103_UNKNOWN|Terminal53PersistentThreeColumnLateActual|test_32_only_65)/.test(after));
  const scope={subjects:1,original_dependencies:24,accepted191_dependencies:23,other_original_dependencies:1,total_modules:25,new_source_axiom_commands:2,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
  ck("contract_scope",JSON.stringify(scope)===JSON.stringify(contract.scope));
  ck("manifest_scope",JSON.stringify(scope)===JSON.stringify(manifest.scope));
  ck("manifest_schema",manifest.schema===contract.restoration_schema&&controller.includes('"'+manifest.schema+'"'));
  ck("manifest_status",manifest.status===contract.restoration_status&&controller.includes('"'+manifest.status+'"'));
  ck("one_subject",manifest.subjects.length===1&&manifest.subjects[0].module===contract.subject.module&&manifest.subjects[0].source.git_blob===contract.subject.source.git_blob);
  ck("two_commands",JSON.stringify(manifest.subjects[0].axiom_commands)===JSON.stringify(contract.subject.axiom_commands));
  ck("original_partition",manifest.foundation_bundle.selected.length===23&&manifest.original_objects.length===1);
  ck("empty_official_selector",manifest.selected_official_modules.length===0&&controller.includes("SELECTED_OFFICIAL_MODULES = ()"));
  ck("no_current_unknown",!("prior_native103_unknown" in manifest)&&manifest.subjects[0].prior_status==="NOT_INVOKED");
  ck("qualified_binding",JSON.stringify(manifest.qualified_forward_original)===JSON.stringify(contract.qualified_forward_original));
  const names=Array.from(controller.matchAll(/^(def|class) (\w+)/gm));
  const cb=names.map((x,i)=>({kind:x[1],name:x[2],full:controller.slice(x.index,i+1<names.length?names[i+1].index:controller.indexOf("\nif __name__",x.index))}));
  const callNames=[...new Set(Array.from(after.matchAll(/\bC\.(\w+)\s*\(/g),m=>m[1]))].sort();
  const called=callNames.map(name=>{
    const c=cb.find(x=>x.name===name);ck("called_api."+name,!!c);
    return {...c,full_pin:pin(c.full)};
  });
  const auth=called.find(x=>x.name==="authenticate_qualified_forward");
  ck("qualified_helper_five_arguments",auth.full.startsWith("def authenticate_qualified_forward(manifest, row, envelope_raw, output, token):"));
  const case6=now.find(x=>x.name.startsWith("test_06_")).full,old6=old.find(x=>x.name.startsWith("test_06_")).full;
  ck("old_seven_envelopes_preserved",case6.startsWith(old6.replace(/\n\n$/,"\n")));
  const mutations=Array.from(case6.matchAll(/^            \("([^"]+)", "(row|binding|raw|object_size|envelope|process)",/gm),m=>({name:m[1],target:m[2]}));
  ck("thirty_two_new_negative_subcases",mutations.length===32&&new Set(mutations.map(x=>x.name)).size===32);
  for(const fragment of [
    'synthetic_payload = b"Z" * 106968',
    'mock.patch.object(C, "git_blob", side_effect=metadata_fetch)',
    'mock.patch.object(C, "api_json", side_effect=AssertionError("no network"))',
    'mock.patch.object(C, "run_process", side_effect=AssertionError("no process"))',
    'mock.patch.object(C, "decode_object", side_effect=AssertionError("raw decode stays pending"))',
    'mock.patch.object(C, "copy_original", side_effect=AssertionError("no installation"))',
    'self.assertEqual(receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")',
    'self.assertEqual(receipt["original_process"], C.strict_json(execution_raw))',
    'self.assertEqual((retained / "ORIGINAL_ENVELOPE.json").read_bytes(), envelope_raw)',
    'self.assertEqual((retained / "ORIGINAL_EXECUTION.json").read_bytes(), execution_raw)'
  ])ck("qualified_coverage."+fragment,case6.includes(fragment));
  ck("current_retained_protocol",after.includes("P196_SAVED_PATH_KERNEL_RETAINED_BEGIN_BASE64=")&&after.includes("P196_SAVED_PATH_KERNEL_RETAINED_PART_BASE64=")&&after.includes("P196_SAVED_PATH_KERNEL_RETAINED_END_BASE64=")&&after.includes("p196-saved-path-kernel-retained-text-parts-v1"));
  ck("empty_receipt_schema",after.includes("p196-saved-path-kernel-empty-selected-official-originals-v1"));
  ck("current35_case_names_unique",new Set(newTests.map(x=>x.name)).size===35);
  return {schema:"p196-saved-path-kernel-fixture-static-comparison-v1",checks,case_count:35,unchanged_cases:28,changed_cases:7,unchanged_helpers:7,main_unchanged:true,complete_method_comparisons:comparisons,complete_called_apis:called,qualified_forward_negatives:mutations,fixture_invocations:0,controller_invocations:0,host_parse:"NOT_RUN_HOST_OFFLINE"};
}
