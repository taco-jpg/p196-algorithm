function checkNative35Packet(d,H){
 const checks=[],must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native35 static: "+label);},eq=(a,b,label)=>must(H.equal(a,b),label),at=(o,p)=>p.reduce((v,k)=>v[k],o);
 for(const [key,w]of Object.entries(d))if(w&&w.pin&&typeof w.raw==="string"){eq(H.textPin(w.raw),w.pin,"Whole immutable document "+key);if(w.data!==undefined)eq(JSON.parse(w.raw),w.data,"Whole JSON document "+key);}
 for(const t of d.targets)for(const key of ["source","driver","API","peer"]){const w=t[key];eq(H.textPin(w.raw),w.pin,"Whole target "+t.key+" "+key);if(w.data!==undefined)eq(JSON.parse(w.raw),w.data,"Whole target JSON "+t.key+" "+key);}
 for(const [key,w]of Object.entries(d.closures)){eq(H.textPin(w.raw),w.pin,"Whole original closure "+key);eq(JSON.parse(w.raw),w.data,"Whole original closure JSON "+key);}
 for(const w of d.metadata_adjuncts||[]){eq(H.textPin(w.raw),w.pin,"Whole retained metadata adjunct "+w.pin.git_blob);eq(JSON.parse(w.raw),w.data,"Whole retained metadata adjunct JSON "+w.pin.git_blob);}
 const authority=Function(d.authority_validator.raw+";return validateNative34Authority;")()(d,H);
 eq(authority,d.authority_checks.data,"Exact reproduced actual195 authority checks");
 for(const c of authority.checks)must(c.pass,"Actual195 authority: "+c.name);
 const block=Function(d.authority_validator.raw+"\n"+d.authority_block_builder.raw+";return buildNative35AuthorityBlock;")()(d,H);
 eq(block,d.authority_block.raw,"Exact actual34 Python authority block");
 const parents=Function(d.parent_builder.raw+";return buildNative35CurrentParentQualification;")()(d,H);
 eq(parents,d.current_parent_qualification.data,"Exact current195 supplier-owner join");
 for(const c of parents.checks)must(c.pass,"Current supplier join: "+c.name);
 const fresh=Function(d.authority_validator.raw+"\n"+d.manifest_builder.raw+";return buildNative35Manifest;")()(d,H),m=d.manifest.data,old=d.prior_manifest.data;
 eq(fresh,m,"Whole exact fresh manifest rebuilt");
 eq(m.counts,{copied_providers:195,copied_object_bytes:105690600,new_sources:9,source_bytes:173535,drivers:9,driver_bytes:17402,public_types:28,ordered_audits:28},"Exact Root fixed9 complete counts");
 eq(m.counts,d.expected_counts,"Declared counts exact");
 const changed=new Set(["schema","status","checkpoint_root","workflow_path","activation_path","baseline","current_consumption","build_order","public_type_audits_by_module","counts","qualification","current_parent_qualification","source_packet_checkpoint"]);
 for(const [k,v]of Object.entries(old))if(!changed.has(k))eq(m[k],v,"Complete unchanged manifest field "+k);
 for(const [k,v]of Object.entries(old.baseline))eq(m.baseline[k],v,"Complete historical baseline "+k);
 eq(Object.keys(m).filter(k=>!Object.prototype.hasOwnProperty.call(old,k)),["historical_native34_current_parent_qualification","current_source_metadata_adjuncts"],"Only explicit current history/metadata adjunct fields");
 eq(m.historical_native34_current_parent_qualification,old.current_parent_qualification,"Prior current-parent scope retained");
 eq(m.current_parent_qualification,d.current_parent_qualification.pin,"Exact current parent join pin");
 eq(m.current_consumption,{authority:d.current1130.pin,count:1130,excluded_source_ids:d.current1130.data.excluded_source_ids},"Full current1130 exclusion authority");
 must(!Object.keys(m.baseline).some(k=>/^native33_(?:adoption|ratification|observation)$/.test(k)),"No invented zero-entry33 adoption/observer");
 const derived=Function(d.control_builder.raw+";return deriveNative35Controls;")()({manifest:d.manifest,controller:d.prior_controller.raw,workflow:d.prior_workflow.raw,publisher:d.prior_publisher.raw,authority_block:block,expected_counts:d.expected_counts},H);
 const inverse=(inv,before,after,label)=>{
  eq(inv.before_utf8,before.raw,label+" whole before");eq(inv.after_utf8,after.raw,label+" whole after");eq(inv.before,before.pin,label+" before pin");eq(inv.after,after.pin,label+" after pin");
  let f=before.raw;for(const[i,e]of inv.ordered_edits.entries()){eq(f.slice(e.at_utf16,e.at_utf16+e.before.length),e.before,label+" forward slice "+i);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(f,after.raw,label+" whole forward");
  let r=after.raw;for(const[i,e]of [...inv.ordered_edits].reverse().entries()){eq(r.slice(e.at_utf16,e.at_utf16+e.after.length),e.after,label+" reverse slice "+i);r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}eq(r,before.raw,label+" whole reverse");
 };
 for(const key of ["controller","workflow","publisher"]){eq(derived[key].source,d[key].raw,"Whole bounded "+key+" derivative");eq(derived[key].inverse,d[key+"_inverse"].data,"Exact "+key+" inverse");inverse(d[key+"_inverse"].data,d["prior_"+key],d[key],key);}
 inverse(d.manifest_inverse.data,d.prior_manifest,d.manifest,"manifest");
 eq(derived.functions.length,29,"Complete original controller function inventory");
 eq(derived.functions.filter(f=>!f.literal).map(f=>f.name),["write_api","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"],"Only route, current label and exact authority functions changed");
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])must(derived.functions.find(f=>f.name===name)?.literal===true,"Whole literal gate "+name);
 const restore=s=>s.slice(s.indexOf("def restore_qualified("),s.indexOf("\ndef main("));
 eq(restore(d.controller.raw),restore(d.prior_controller.raw).replace("COPIED_ACTUAL192_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL195_EXISTING_SCOPE_NO_REEXECUTION"),"Whole object restore gate differs only by current copied-status label");
 const tail=s=>{const a=s.indexOf('    available = {p["module"] for p in providers}'),b=s.indexOf("\ndef ",a);return s.slice(a,b);};
 eq(tail(d.controller.raw),tail(d.prior_controller.raw),"Whole source/API/peer/type/axiom intake tail literal");
 const early=s=>s.slice(s.indexOf("def validate_inputs("),s.indexOf("    prior_manifest34 = ")<0?s.indexOf("    adoption32 = "):s.indexOf("    prior_manifest34 = "));
 const route=s=>s.replace(/native34(?!\d)/g,"native35").replace(/NATIVE34(?!\d)/g,"NATIVE35");
 eq(early(d.controller.raw),route(early(d.prior_controller.raw)),"All authority blocks before Native32 literal except fresh manifest schema");
 const runtime=s=>s.split("\n").filter(x=>x.includes('OUT.parent/("native'));
 eq(runtime(d.controller.raw),runtime(d.prior_controller.raw),"Both numeric runtime path lines literal");
 must(runtime(d.controller.raw).length===2&&runtime(d.controller.raw).every(x=>x.includes("native311-runtime-")),"Literal native311-runtime protocol");
 must(d.controller.raw.includes('"/CONTROLLER.py"')&&d.publisher.raw.includes('"/CONTROLLER.py"')&&d.publisher.raw.includes('"/MANIFEST.json"'),"Uppercase canonical publication paths");
 must(d.publisher.raw.includes('release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"')&&d.publisher.raw.includes("Object.prototype.hasOwnProperty.call(release,k)")&&d.publisher.raw.includes("force:false")&&d.publisher.raw.includes("expected_sha:head"),"Literal flat release and current-parent publication guards");
 must(d.workflow.raw.includes("if: github.run_attempt == 1 && github.run_number == 1")&&d.workflow.raw.includes("cancel-in-progress: false")&&d.workflow.raw.includes("Copy195 exact existing objects"),"First-run workflow and actual195 object-copy label");
 must(d.workflow.raw.includes("pin="+JSON.stringify(d.controller.pin))&&d.controller.raw.includes("MANIFEST_PIN="+JSON.stringify(d.manifest.pin)),"Exact bootstrap and manifest pins");
 const index32=d.controller.raw.indexOf("    adoption32 = "),index33=d.controller.raw.indexOf("    zero33 = "),index34=d.controller.raw.indexOf("    adoption34 = "),intake=d.controller.raw.indexOf('    available = {p["module"] for p in providers}');
 must(index32<index33&&index33<index34&&index34<intake,"Retained32/zero33 and current34 checks precede fresh intake");
 must(d.controller.raw.includes('prior_manifest34 = json.loads(get_blob(m["baseline"]["native34_original_manifest"]))'),"Historical manifest is authenticated by exact original34 pin");
 must(d.controller.raw.includes('original_manifest33["build_order"] == prior_manifest34["build_order"]')&&d.controller.raw.includes('original_manifest33["counts"] == prior_manifest34["counts"]'),"Zero-entry33 same-five comparisons retain exact historical34 context");
 const originalZero=d.prior_controller.raw.slice(d.prior_controller.raw.indexOf("    zero33 = "),d.prior_controller.raw.indexOf('    available = {p["module"] for p in providers}'));
 const currentZero=d.controller.raw.slice(index33,index34).trimEnd();
 const projectedZero=originalZero.replace('"object_bytes":EXPECTED_COUNTS["copied_object_bytes"]','"object_bytes":103566304').replace('"provider_count":EXPECTED_COUNTS["copied_providers"],"source_identity_count":CURRENT_CONSUMED_COUNT','"provider_count":192,"source_identity_count":1125').replaceAll('m["build_order"]','prior_manifest34["build_order"]').replaceAll('m["public_type_audits_by_module"]','prior_manifest34["public_type_audits_by_module"]').replaceAll('m["counts"]','prior_manifest34["counts"]').trimEnd();
 eq(currentZero,projectedZero,"Complete zero33 history retained with only explicit historical context selectors");
 must(d.controller.raw.includes(block),"Complete current195 block literal");
 for(const x of block.matchAll(/m\["baseline"\]\["([^"]+)"\]/g))must(Object.prototype.hasOwnProperty.call(m.baseline,x[1]),"Current Python locator exists "+x[1]);
 const branch=Function(d.provider_assertion_checker.raw+";return checkNative35ProviderAuthorityBranch;")()(d,H);
 eq(branch,d.provider_assertion_checks.data,"Exact emitted provider assertion semantics");
 must(branch.findings.length===0,"No exact provider-assertion mismatch");
 const available=new Set(d.actual195.data.providers.map(r=>r.module)),ids=d.current1130.data.excluded_source_ids;
 eq(d.actual195.data.providers.slice(0,192),d.actual192.data.providers,"First192 complete rows literal");
 eq(new Set(ids).size,1130,"Unique whole current1130 identities");
 for(const [i,t]of d.targets.entries()){
  const row=m.build_order[i],a=t.API.data,p=t.peer.data,ps=t.peer_identity_layout==="TOP_LEVEL"?p:p.subject,module=a.subject.module;
  eq(row.index,i,"Fresh index "+i);eq(row.module,module,"Fresh module "+i);eq(row.source,t.source.pin,"Fresh full source "+i);eq(row.public_type_audit.source,t.driver.pin,"Fresh full type driver "+i);eq(row.api,t.API.pin,"Fresh full API "+i);eq(row.peer,t.peer.pin,"Fresh distinct peer "+i);
  must(!ids.includes(t.source.pin.git_blob)&&!available.has(module),"Fresh not consumed/qualified "+i);
  const imports=[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  eq(imports,row.imports,"Exact import owner list "+i);must(imports.every(n=>available.has(n)||m.official_sdk_modules.includes(n)),"Exact topological imports "+i);
  eq(a.subject.source,t.source.pin,"API source owner "+i);eq(a.subject.driver,t.driver.pin,"API driver owner "+i);eq(at(a,row.api_source_text_path),t.source.raw,"Whole source bytes in API "+i);eq(at(a,row.api_driver_text_path),t.driver.raw,"Whole driver bytes in API "+i);
  eq(ps.source,t.source.pin,"Peer source owner "+i);eq(ps.driver,t.driver.pin,"Peer driver owner "+i);eq(ps.API,t.API.pin,"Peer API owner "+i);eq(at(p,row.peer_findings_check.path),row.peer_findings_check.expected,"Closed peer findings "+i);eq(p.status,row.peer_status,"Closed peer status "+i);
  const forbidden=/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m;
  must(!forbidden.test(t.source.raw),"Literal raw source token gate "+i);must(!forbidden.test(t.driver.raw),"Literal raw driver token gate "+i);
  const sourceAudits=[...t.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(x=>x[1].includes(".")?x[1]:row.namespace+"."+x[1]),driverAudits=[...t.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(x=>x[1]);
  eq(sourceAudits,row.audits,"Source ordered qualified audits "+i);eq(driverAudits,row.audits,"Driver ordered qualified audits "+i);eq(at(a,row.api_ordered_audits_path),row.audits,"API ordered qualified audits "+i);
  eq(a.public_types.length,row.public_type_audit.public_type_count,"All public type examples counted "+i);eq([...t.driver.raw.matchAll(/^example\b/gm)].length,a.public_types.length,"No omitted complete driver example "+i);
  for(const [j,type]of a.public_types.entries()){
   const example=type.complete_imported_example;
   must(typeof example==="string"&&example.startsWith("example"),"Complete imported example "+i+"/"+j);
   eq(t.driver.raw.slice(type.driver_start_utf16,type.driver_end_utf16),example,"Exact complete driver example extent "+i+"/"+j);
   if(type.example_identity)eq(H.textPin(example),type.example_identity,"Whole example identity "+i+"/"+j);
   must(typeof type.complete_source_type==="string"&&type.complete_source_type.length>0&&typeof type.complete_imported_type==="string"&&type.complete_imported_type.length>0,"Whole source/imported public type "+i+"/"+j);
  }
  available.add(module);
 }
 eq(m.build_order.map(t=>t.public_type_audit.public_type_count),[1,1,6,7,1,3,2,3,4],"Fixed nine complete type counts");
 eq(m.build_order.map(t=>t.audits.length),[1,1,6,7,1,3,2,3,4],"Fixed nine complete audit counts");
 eq(d.prior_static_checks.data.status,"CLOSED_PREPARATION_ONLY","Retained Native34 complete static status");
 eq(d.prior_static_checks.data.findings,[],"Retained Native34 complete static findings");
 eq(d.prior_static_checks.data.comparisons,672,"Retained Native34 672 separate comparisons");
 eq(d.prior_static_checks.data.subject,{manifest:d.prior_manifest.pin,controller:d.prior_controller.pin,workflow:d.prior_workflow.pin,publisher:d.prior_publisher.pin},"Retained Native34 static exact subjects");
 eq(d.prior_control_peer.data.findings,[],"Retained Native34 Root peer findings");
 for(const w of [d.authority_validator,d.authority_block_builder,d.provider_assertion_checker,d.parent_builder,d.manifest_builder,d.control_builder,d.publisher]){new Function(w.raw);must(true,"Parse only without entry "+w.pin.git_blob);}
 return{schema:"P196_NATIVE35_CONTROL_STATIC_CHECKS_V1",status:"CLOSED_PREPARATION_ONLY",subject:{manifest:d.manifest.pin,controller:d.controller.pin,workflow:d.workflow.pin,publisher:d.publisher.pin},counts:m.counts,comparisons:checks.length,checks,findings:[],function_comparisons:derived.functions,inverse_regions:{controller:derived.controller.inverse.ordered_edits.length,workflow:derived.workflow.inverse.ordered_edits.length,publisher:derived.publisher.inverse.ordered_edits.length},authority_component:{checks:d.authority_checks.pin,comparisons:authority.comparisons,provider_assertion:d.provider_assertion_checks.pin,assertion_comparisons:branch.comparisons},current_parent_qualification:d.current_parent_qualification.pin,parent_join_comparisons:parents.comparisons,retained_prior_static:{checks:d.prior_static_checks.pin,comparisons:672,Root_peer:d.prior_control_peer.pin,counts_retained_separately:true},authority_checkpoint:d.authority_checkpoint,zero33:d.zero33.pin,execution:{pure_static_checks_only:true,native:0,source:0,type:0,provider:0,observer:0,adopter:0,original_endpoints:0,publisher:0,refs:0}};
}
