function checkNative34Packet(d,H){
 const checks=[],must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native34 static: "+label);},eq=(a,b,label)=>must(H.equal(a,b),label);
 for(const[key,w]of Object.entries(d)){if(w&&w.pin&&typeof w.raw==="string"){eq(H.textPin(w.raw),w.pin,"Whole immutable document "+key);if(w.data!==undefined)eq(JSON.parse(w.raw),w.data,"Whole JSON document "+key);}}
 const zero=Function(d.zero_entry_validator.raw+";return validateNative33ZeroEntry;")()(d,H);
 for(const c of zero.checks)must(c.matched,"Zero-entry history: "+c.label);
 const prior=d.prior_manifest.data,m=d.manifest.data,counts=d.expected_counts;
 eq(m.counts,counts,"Exact unchanged complete counts");
 eq(counts,{copied_providers:192,copied_object_bytes:103566304,new_sources:5,source_bytes:74469,drivers:5,driver_bytes:9305,public_types:14,ordered_audits:14},"Current192 and same-five complete counts");
 eq(m.build_order,prior.build_order,"Every complete source/API/peer/type/driver/import row literal");
 eq(m.public_type_audits_by_module,prior.public_type_audits_by_module,"All complete imported public type/audit contracts literal");
 eq(m.current_consumption,prior.current_consumption,"Whole current1125 consumption authority literal");
 eq(m.current_parent_qualification,prior.current_parent_qualification,"Whole exact reviewed five-source current192 supplier join literal");
 eq(d.current_parent_qualification.pin,m.current_parent_qualification,"Current supplier-qualification immutable pin");
 const baselineAdded={
  native33_zero_entry_closure:d.zero33.pin,native33_zero_entry_failure:d.failure33.pin,native33_zero_entry_result:d.result33.pin,native33_zero_entry_inventory:d.inventory33.pin,
  native33_zero_entry_original_manifest:d.prior_manifest.pin,native33_zero_entry_original_controller:d.prior_controller.pin,native33_zero_entry_original_log_receipt:d.log_receipt33.pin
 };
 for(const[key,value]of Object.entries(prior.baseline))eq(m.baseline[key],value,"Complete prior baseline remains literal "+key);
 eq(Object.keys(m.baseline).filter(k=>!Object.prototype.hasOwnProperty.call(prior.baseline,k)),Object.keys(baselineAdded),"Only seven explicit zero-entry baseline additions");
 for(const[key,pin]of Object.entries(baselineAdded))eq(m.baseline[key],pin,"Exact separate zero-entry locator "+key);
 must(!Object.keys(m.baseline).some(k=>/^native33_(?:adoption|ratification|observation)$/.test(k)),"No fabricated Native33 adoption, ratification or observation");
 const changed=new Set(["schema","status","checkpoint_root","workflow_path","activation_path","baseline","qualification"]);
 for(const[key,value]of Object.entries(prior))if(!changed.has(key))eq(m[key],value,"Whole unchanged manifest field "+key);
 eq(Object.keys(m).filter(k=>!Object.prototype.hasOwnProperty.call(prior,k)),["native33_zero_entry_history"],"Only separate Native33 history added");
 const clone=Function(d.zero_entry_validator.raw+"\n"+d.manifest_builder.raw+";return buildNative34Manifest;")()(d,H);
 eq(clone,m,"Deterministic complete fresh manifest");
 const block=Function(d.zero_entry_validator.raw+"\n"+d.zero_entry_builder.raw+";return buildNative34ZeroEntryBlock;")()(d,H);
 eq(block,d.zero_entry_block.raw,"Deterministic exact complete zero-entry controller block");
 const derived=Function(d.control_builder.raw+";return deriveNative34Controls;")()({manifest:d.manifest,controller:d.prior_controller.raw,workflow:d.prior_workflow.raw,publisher:d.prior_publisher.raw,zero_entry_block:block,expected_counts:counts},H);
 const inverse=(inv,before,after,label)=>{
  eq(inv.before_utf8,before.raw,label+" whole before bytes");eq(inv.after_utf8,after.raw,label+" whole after bytes");eq(inv.before,before.pin,label+" whole before pin");eq(inv.after,after.pin,label+" whole after pin");
  let f=before.raw;for(const[eIndex,e]of inv.ordered_edits.entries()){eq(f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before,label+" forward slice "+eIndex);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(f,after.raw,label+" whole forward");
  let r=after.raw;for(const[eIndex,e]of [...inv.ordered_edits].reverse().entries()){eq(r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after,label+" reverse slice "+eIndex);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(r,before.raw,label+" whole reverse");
 };
 for(const key of ["controller","workflow","publisher"]){eq(derived[key].source,d[key].raw,"Whole exact derivative "+key);eq(derived[key].inverse,d[key+"_inverse"].data,"Exact complete inverse "+key);inverse(d[key+"_inverse"].data,d["prior_"+key],d[key],key);}
 inverse(d.manifest_inverse.data,d.prior_manifest,d.manifest,"manifest");
 eq(derived.controller.inverse.ordered_edits.length,17,"Seventeen explicit controller regions");
 eq(derived.workflow.inverse.ordered_edits.length,9,"Nine exact workflow regions");
 eq(derived.publisher.inverse.ordered_edits.length,41,"Forty-one publisher identity regions");
 eq(derived.functions.length,29,"Complete original function inventory");
 eq(derived.functions.filter(x=>x.literal).length,24,"Twenty-four complete literal original functions");
 eq(derived.functions.filter(x=>!x.literal).map(x=>x.name),["write_api","activation_guard","validate_inputs","main","preserve_current_evidence"],"Only five explicitly routed/validation functions differ");
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","restore_qualified","audits","get_blob"])must(derived.functions.find(x=>x.name===name)?.literal===true,"Literal source/type/object/runtime/restore gate "+name);
 const tail=s=>{const a=s.indexOf('    available = {p["module"] for p in providers}'),b=s.indexOf("\ndef ",a);return s.slice(a,b);};
 eq(tail(d.controller.raw),tail(d.prior_controller.raw),"Whole fresh source/API/peer/type/axiom intake tail literal");
 const zero25=s=>{const a=s.indexOf("    zero25 = json.loads("),b=s.indexOf('    require(m["counts"]',a);return s.slice(a,b);};
 eq(zero25(d.controller.raw),zero25(d.prior_controller.raw),"Earlier Native25 zero-entry history whole block literal");
 const runtimeLines=s=>s.split("\n").filter(x=>x.includes('OUT.parent/("native'));
 eq(runtimeLines(d.controller.raw),runtimeLines(d.prior_controller.raw),"Both executable runtime paths literal");
 must(runtimeLines(d.controller.raw).length===2&&runtimeLines(d.controller.raw).every(x=>x.includes("native311-runtime-")),"Numeric native311 runtime protocol stays exact");
 must(d.publisher.raw.includes('"/CONTROLLER.py"')&&d.controller.raw.includes('"/CONTROLLER.py"')&&d.publisher.raw.includes('"/MANIFEST.json"'),"Canonical uppercase controller/manifest paths");
 must(d.publisher.raw.includes('release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"')&&d.publisher.raw.includes("Object.prototype.hasOwnProperty.call(release,k)")&&d.publisher.raw.includes("force:false")&&d.publisher.raw.includes("expected_sha:head"),"Exact flat Root release and non-forced current-parent publication guards");
 must(d.workflow.raw.includes("if: github.run_attempt == 1 && github.run_number == 1")&&d.workflow.raw.includes("cancel-in-progress: false")&&d.workflow.raw.includes("Copy192 exact existing objects"),"Exact first-run workflow and qualified-copy label");
 must(d.workflow.raw.includes("pin="+JSON.stringify(d.controller.pin))&&d.controller.raw.includes("MANIFEST_PIN="+JSON.stringify(d.manifest.pin)),"Exact source bootstrap and manifest binding");
 must(d.controller.raw.includes(block),"Whole actual zero-entry guard inserted");
 const anchor=d.controller.raw.indexOf('    available = {p["module"] for p in providers}');
 must(d.controller.raw.indexOf('    zero33 = json.loads(')<anchor,"Closed history checked before unchanged source intake");
 for(const match of block.matchAll(/m\["baseline"\]\["([^"]+)"\]/g))must(Object.prototype.hasOwnProperty.call(m.baseline,match[1]),"Every new Python guard locator exists "+match[1]);
 const declaration='    require(providers33["schema"]';
 const label='"First189 complete provider rows literal plus three exact source/type-qualified object rows")';
 const branch=s=>{const a=s.indexOf(declaration),b=s.indexOf(label,a);if(a<0||b<0)throw Error("Measured branch");return s.slice(a,b+label.length);};
 eq(branch(d.controller.raw),branch(d.measured_repair.raw),"Actual fresh-controller branch equals the exact one-key semantic-test successor");
 const branchInputs={controller:d.prior_controller,repaired_controller:d.measured_repair,controller_inverse:d.measured_inverse,manifest:d.prior_manifest,actual189:d.actual189,actual192:d.actual192,adoption32:d.native32_adoption,failure:d.failure33,inventory:d.inventory33,checker:d.measured_checker};
 const proof=Function(d.measured_checker.raw+";return checkNative33MeasuredProviderBranch;")()(branchInputs,H);
 eq(proof,d.measured_checks.data,"Whole measured branch semantic test exactly reproduced");
 must(proof.findings.length===0&&proof.original.value===false&&proof.successor.value===true&&H.equal(proof.original.false_conjuncts,[10])&&proof.successor.false_conjuncts.length===0,"Actual old=false/new=true; only measured custody-key conjunct repaired");
 eq(d.actual192.data.binary_full_readback.prior189,d.actual189.data.binary_full_readback,"Whole historical nested custody preserved");
 eq(Object.keys(d.actual189.data.binary_full_readback),["prior185","native31"],"Historical prior185 is retained at its original depth");
 const ids=d.current1125.data.excluded_source_ids,modules=new Set(d.actual192.data.providers.map(p=>p.module));
 eq(d.actual192.data.providers.length,192,"Complete unchanged provider count");eq(d.actual192.data.providers.reduce((n,p)=>n+p.object.bytes,0),103566304,"Complete unchanged object-byte sum");
 eq(ids.length,1125,"Complete unchanged consumption count");eq(new Set(ids).size,1125,"Unique unchanged consumption identities");
 for(const[i,t]of m.build_order.entries()){must(!ids.includes(t.source.git_blob)&&!modules.has(t.module),"Fresh still-unconsumed same target "+i);eq(t,prior.build_order[i],"Full original source/type scope "+i);}
 eq(d.native32_ratification.data.execution.actual_observer_invocations,2,"Native32 actual observer count2");eq(d.native32_ratification.data.execution.complete_observer_results,2,"Native32 completed observer count2");eq(d.native32_ratification.data.execution.valid_observer_results,1,"Native32 valid observer count1");
 eq(d.prior_static_checks.data.status,"CLOSED_PREPARATION_ONLY","Retained complete prior static result");eq(d.prior_static_checks.data.findings,[],"Retained prior static findings");eq(d.prior_static_checks.data.comparisons,1589,"Retained prior complete comparisons");
 eq(d.prior_static_checks.data.subject,{manifest:d.prior_manifest.pin,controller:d.prior_controller.pin,workflow:d.prior_workflow.pin,publisher:d.prior_publisher.pin},"Retained exact prior static subjects");
 eq(d.prior_root_peer.data.status,"CLOSED_COMPACT_FINITE196_NATIVE33_CONTROL","Retained prior Root control peer");eq(d.prior_root_peer.data.findings,[],"Retained prior Root findings");eq(d.prior_root_peer.data.comparisons,1608,"Retained prior Root total");eq(d.prior_root_peer.data.complete_static_checks,d.prior_static_checks.pin,"Retained prior independently reproduced complete static result");
 for(const w of [d.control_builder,d.manifest_builder,d.zero_entry_builder,d.zero_entry_validator,d.publisher,d.measured_checker]){new Function(w.raw);must(true,"Syntax only without entry "+w.pin.git_blob);}
 return{schema:"P196_NATIVE34_CONTROL_STATIC_CHECKS_V1",status:"CLOSED_PREPARATION_ONLY",subject:{manifest:d.manifest.pin,controller:d.controller.pin,workflow:d.workflow.pin,publisher:d.publisher.pin},counts,comparisons:checks.length,checks,findings:[],function_comparisons:derived.functions,controller_regions:17,workflow_regions:9,publisher_regions:41,retained_prior_static:{checks:d.prior_static_checks.pin,comparisons:1589,root_peer:d.prior_root_peer.pin,root_total:1608,qualification:"Retained exact prior checks; current comparisons are separately counted."},measured_branch:{checker:d.measured_checker.pin,checks:d.measured_checks.pin,comparisons:proof.comparisons,old:false,new:true,failed_original_conjunct:10},zero_entry:{closure:d.zero33.pin,comparisons:zero.comparisons,source_or_type_entries:0,admission_created:false},authority_checkpoint:d.authority_checkpoint,execution:{pure_metadata_checks_only:true,native_invocations:0,source_invocations:0,type_invocations:0,provider_invocations:0,original_endpoint_requests:0,actual_observer_invocations:0,actual_adopter_invocations:0,publisher_invocations:0,ref_mutations:0}};
}
