function deriveNative36Controls(d,H){
 const must=(v,m)=>{if(!v)throw Error(m)},eq=(a,b)=>H.equal(a,b);
 for(const [k,w]of Object.entries(d))if(w&&typeof w==="object"&&typeof w.raw==="string"&&w.pin)must(eq(H.textPin(w.raw),w.pin),"Whole input "+k);
 const make=(old,mutate,schema)=>{let s=old;const edits=[];
  const one=(before,after,label)=>{const at=s.indexOf(before);must(at>=0&&s.indexOf(before,at+before.length)<0,"Unique "+label);edits.push({label,at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);};
  const all=(before,after,label)=>{let cur=0,n=0;for(;;){const at=s.indexOf(before,cur);if(at<0)break;if(/^(?:native|NATIVE|Native)\d+$/.test(before)&&/\d/.test(s[at+before.length]||"")){cur=at+before.length;continue;}edits.push({label:label+" #"+(++n),at_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);cur=at+after.length;}must(n>0,"Present "+label);};
  mutate({one,all,get:()=>s});let f=old;for(const e of edits){must(f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before,"Forward region");f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
  let r=s;for(const e of [...edits].reverse()){must(r.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"Inverse region");r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
  must(f===s&&r===old,"Complete text inverse");return{source:s,inverse:{schema,before:H.textPin(old),after:H.textPin(s),before_utf8:old,after_utf8:s,ordered_edits:edits,forward_exact:true,inverse_exact:true}};
 };
 const old=d.prior_manifest35.data,z=d.zero35.data,f=d.failure35.data,rb=d.zero35_readback.data;
 must(old.counts.copied_providers===195&&old.counts.copied_object_bytes===105690600&&old.counts.new_sources===9&&old.counts.source_bytes===173535&&old.counts.driver_bytes===17402&&old.counts.public_types===28&&old.counts.ordered_audits===28,"Exact unchanged nine-source cohort");
 must(z.schema==="P196_NATIVE35_ROOT_ZERO_ENTRY_CLOSURE_V1"&&z.status==="ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY"&&eq(z.findings,[]),"Actual closed parse-only failure");
 must(eq(z.controller,d.prior_controller35.pin)&&eq(z.manifest,d.prior_manifest35.pin)&&eq(z.workflow,d.prior_workflow35.pin)&&eq(z.failure,d.failure35.pin),"Original failed controls");
 must(f.status==="ORIGINAL_CONTROLLER_SYNTAX_ERROR_BEFORE_ANY_EXECUTION"&&f.diagnostic.line===3849&&eq(f.controller,d.prior_controller35.pin),"Measured original Python parse failure");
 must(f.original_output_directory_created===false&&f.original_result_present===false&&f.original_inventory_present===false&&f.original_artifact_present===false,"No invented original member partition");
 must(z.counts.selected_sources===9&&z.counts.proven_unentered_sources===9&&Object.entries(z.counts).filter(([k])=>!["selected_sources","proven_unentered_sources"].includes(k)).every(([,v])=>v===0),"Zero source/type/provider/runtime entries");
 must(eq(z.unchanged_authority,{providers:d.actual195.pin,current:d.current1130.pin,ratification:d.ratification34.pin})&&eq(old.baseline.native34_adoption,d.adoption34.pin),"Unchanged actual195/current1130 authority");
 must(eq(z.source_dispositions,old.build_order.map(t=>({index:t.index,module:t.module,source:t.source,driver:t.public_type_audit.source,status:"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE",consumed:false}))),"All nine exact untouched source and driver identities");
 must(z.source_dispositions.every(t=>!d.current1130.data.excluded_source_ids.includes(t.source.git_blob)),"All same nine remain outside current1130");
 must(rb.status==="ALL_PATHS_MATCH"&&rb.commit===d.zero35_checkpoint&&rb.paths===24&&rb.mismatches===0&&rb.checks.every(x=>x.matched===true),"Physical complete original35 closure checkpoint");
 const m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE36_MANIFEST_V1";m.checkpoint_root="research/checkpoints/494839-finite196-native36";
 m.workflow_path=".github/workflows/research-494839-finite196-native36-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 const bp={native35_zero_entry_closure:"zero35",native35_zero_entry_failure:"failure35",native35_zero_entry_checkpoint_readback:"zero35_readback",native35_original_controller:"prior_controller35",native35_original_manifest:"prior_manifest35",native35_original_workflow:"prior_workflow35"};
 for(const[k,v]of Object.entries(bp))m.baseline[k]=d[v].pin;
 m.baseline.native35_zero_entry_checkpoint=d.zero35_checkpoint;
 m.native35_zero_entry_history={closure:d.zero35.pin,history:z,new_adoption_created:false,normal_observer_invoked:false,old_original_route:"CLOSED_NO_REENTRY"};
 m.controller_syntax_preflight={required:true,engine:"CPython ast.parse and compile without module execution",complete_controller_bytes:true,after_exact_hash_verification:true,before_module_execution:true,before_runtime_provider_source_type_entry:true,independent_Root_syntax_result_required_before_release:true};
 m.qualification=old.qualification+" Native35 stopped at Python parsing before any module statement; its nine sources and drivers remain wholly unentered and unconsumed. Native36 retains the same nine identities and unchanged actual195/current1130 authority. The measured three generated JSON primitive-string expressions use escaped ordinary Python string literals. Full CPython syntax-only validation is required for the complete controller before Root release, and the workflow repeats ast.parse plus compile before executing the pinned module. Native35 has no observer, adopter, adoption, original result or inventory; its exact closed failure is retained separately.";
 const mp=H.textPin(JSON.stringify(m,null,2)+"\n");
 const py=x=>"json.loads("+JSON.stringify(JSON.stringify(x))+")";
 const block=`    zero35 = json.loads(get_blob(m["baseline"]["native35_zero_entry_closure"]))
    failure35 = json.loads(get_blob(m["baseline"]["native35_zero_entry_failure"]))
    manifest35 = json.loads(get_blob(m["baseline"]["native35_original_manifest"]))
    readback35 = json.loads(get_blob(m["baseline"]["native35_zero_entry_checkpoint_readback"]))
    require(zero35 == ${py(z)} and
        failure35 == ${py(f)} and
        zero35["schema"] == "P196_NATIVE35_ROOT_ZERO_ENTRY_CLOSURE_V1" and
        zero35["status"] == "ROOT_CLOSED_ORIGINAL_PARSE_FAILURE_ZERO_SOURCE_ENTRY" and
        zero35["findings"] == [] and
        zero35["controller"] == failure35["controller"] == m["baseline"]["native35_original_controller"] and
        zero35["manifest"] == m["baseline"]["native35_original_manifest"] and
        zero35["workflow"] == m["baseline"]["native35_original_workflow"] and
        zero35["failure"] == m["baseline"]["native35_zero_entry_failure"] and
        failure35["status"] == "ORIGINAL_CONTROLLER_SYNTAX_ERROR_BEFORE_ANY_EXECUTION" and
        failure35["original_output_directory_created"] is False and
        failure35["original_result_present"] is False and failure35["original_inventory_present"] is False and
        failure35["original_artifact_present"] is False,
        "Exact closed original35 parse-only failure; no invented member evidence or admission")
    require(zero35["unchanged_authority"] ==
        {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],
         "ratification":m["baseline"]["native34_ratification"]} and
        zero35["counts"] == ${py(z.counts)} and
        zero35["execution"] == ${py(z.execution)} and
        zero35["execution"]["original_job_log_requests"] == 1 and
        zero35["execution"]["observer_invocations"] == zero35["execution"]["adopter_invocations"] == 0 and
        zero35["execution"]["controller_successful_execution"] == 0 and
        manifest35["build_order"] == m["build_order"] and
        manifest35["public_type_audits_by_module"] == m["public_type_audits_by_module"] and
        manifest35["counts"] == m["counts"] and
        manifest35["runtime"] == m["runtime"] and manifest35["limits"] == m["limits"] and
        manifest35["current_consumption"] == m["current_consumption"] and
        zero35["source_dispositions"] ==
            [{"index":t["index"],"module":t["module"],"source":t["source"],
              "driver":t["public_type_audit"]["source"],"status":"NO_SOURCE_ENTRY_CONTROLLER_PARSE_FAILURE",
              "consumed":False} for t in m["build_order"]] and
        all(t["source"]["git_blob"] not in current34["excluded_source_ids"] for t in m["build_order"]) and
        m["native35_zero_entry_history"] ==
            {"closure":m["baseline"]["native35_zero_entry_closure"],"history":zero35,
             "new_adoption_created":False,"normal_observer_invoked":False,"old_original_route":"CLOSED_NO_REENTRY"},
        "Same exact nine untouched source/type pairs; actual195/current1130 remains literal")
    require(readback35["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        readback35["status"] == "ALL_PATHS_MATCH" and
        readback35["commit"] == m["baseline"]["native35_zero_entry_checkpoint"] and
        readback35["paths"] == 24 and readback35["mismatches"] == 0 and
        all(row["matched"] is True for row in readback35["checks"]) and
        any(row["path"] == "research/checkpoints/494839-finite196-native35/ZERO_ENTRY_CLOSURE.json" and
            row["sha"] == m["baseline"]["native35_zero_entry_closure"]["git_blob"] for row in readback35["checks"]) and
        any(row["path"] == "research/checkpoints/494839-finite196-native35/PARSE_FAILURE.json" and
            row["sha"] == m["baseline"]["native35_zero_entry_failure"]["git_blob"] for row in readback35["checks"]),
        "Complete physical original35 failure history remains separate from the unchanged adopted authority")
`;
 const controller=make(d.prior_controller35.raw,({one,all,get})=>{
  one(d.failed_authority_block.raw,d.corrected_authority_block.raw,"exact three JSON primitive-string syntax repairs");
  all("native35","native36","fresh route excluding subsequent digits");all("NATIVE35","NATIVE36","fresh schema excluding subsequent digits");
  one(get().match(/^MANIFEST_PIN=.+$/m)[0],"MANIFEST_PIN="+JSON.stringify(mp),"exact same-source fresh36 manifest");
  one('    available = {p["module"] for p in providers}',block+'\n    available = {p["module"] for p in providers}',"append exact original35 zero-entry history");
 },"P196_NATIVE36_WHOLE_CONTROLLER_INVERSE_V1");
 const cp=H.textPin(controller.source);
 const workflow=make(d.prior_workflow35.raw,({one,all,get})=>{
  all("native35","native36","fresh workflow route");
  one(get().match(/^          pin=.+$/m)[0],"          pin="+JSON.stringify(cp),"exact whole controller bootstrap pin");
  one("          import base64, hashlib, json, os, pathlib, urllib.request","          import ast, base64, hashlib, json, os, pathlib, urllib.request","standard-library Python AST parser");
  one("          assert actual==pin\n","          assert actual==pin\n"+
      "          source_text=raw.decode(\"utf-8\")\n"+
      "          parsed=ast.parse(source_text, filename=\"CONTROLLER.py\", mode=\"exec\")\n"+
      "          compile(parsed, \"CONTROLLER.py\", \"exec\", dont_inherit=True)\n"+
      "          print(\"P196_NATIVE36_CONTROLLER_SYNTAX_ONLY_PASS \"+json.dumps({\"controller\":actual,\"ast_parse\":True,\"compile_without_execution\":True,\"module_executed\":False},sort_keys=True))\n",
      "complete actual CPython syntax-only gate before writing or executing module");
 },"P196_NATIVE36_WHOLE_WORKFLOW_INVERSE_V1");
 const publisher=make(d.prior_publisher35.raw,({all})=>{
  all("Native35","Native36","fresh publisher entry name");all("native35","native36","fresh activation route");all("NATIVE35","NATIVE36","fresh activation schema");
 },"P196_NATIVE36_WHOLE_PUBLISHER_INVERSE_V1");
 const runtime=s=>s.split("\n").filter(x=>x.includes('OUT.parent/("native'));
 must(eq(runtime(controller.source),runtime(d.prior_controller35.raw))&&runtime(controller.source).length===2&&runtime(controller.source).every(x=>x.includes("native311-runtime-")),"Literal native311 numeric runtime protocol");
 must(!/json\.loads\(r""""/.test(controller.source),"All invalid primitive JSON delimiter sites removed");
 must(eq(m.build_order,old.build_order)&&eq(m.public_type_audits_by_module,old.public_type_audits_by_module)&&eq(m.counts,old.counts),"Literal same sources/types/audits/counts");
 return{manifest:m,manifest_raw:JSON.stringify(m,null,2)+"\n",controller,workflow,publisher,zero_entry_block:block,scope:"Only three JSON primitive-string syntax repairs, fresh routing, exact closed35 zero-entry history and a CPython syntax-only workflow preflight. Same nine source/type pairs and all prior authority/runtime/object/axiom/partial gates remain literal.",actual_calls:0};
}
