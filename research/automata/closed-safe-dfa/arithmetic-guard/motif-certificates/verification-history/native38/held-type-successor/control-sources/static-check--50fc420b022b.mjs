function checkHeldNative38Type1Packet(input,H){
 const checks=[],findings=[];const D=input.documents;
 const ok=(v,label)=>{const row={id:checks.length+1,ok:!!v,label};checks.push(row);if(!v)findings.push(row);};
 const eq=(a,b,label)=>ok(H.equal(a,b),label);
 const read=(key)=>{const w=D[key];ok(!!w&&typeof w.raw==="string","whole wrapper "+key);if(!w)return{};eq(H.textPin(w.raw),w.pin,"all raw identities "+key);return w.kind==="source"?w.raw:JSON.parse(w.raw);};
 const obj={};for(const key of Object.keys(D))obj[key]=read(key);
 const c=obj.controller,m=obj.manifest,contract=obj.contract,dep=obj.dependencies,
  prior=obj.historical_controller,inverse=obj.inverse,pool=obj.providers,ad=obj.adoption,rat=obj.ratification;
 eq(inverse.before.pin,D.historical_controller.pin,"whole inverse original");
 eq(inverse.after.pin,D.controller.pin,"whole inverse current");
 eq(inverse.before.full_utf8,prior,"whole original inverse bytes");
 eq(inverse.after.full_utf8,c,"whole corrected inverse bytes");
 let forward=prior;
 for(const [i,r] of inverse.regions.entries()){
  eq(forward.slice(r.start_utf16,r.start_utf16+r.before.length),r.before,"region before "+i);
  forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);
 }
 eq(forward,c,"all regions reconstruct complete controller");
 let reverse=c;
 for(const [i,r] of [...inverse.regions].reverse().entries()){
  eq(reverse.slice(r.start_utf16,r.start_utf16+r.after.length),r.after,"region after "+i);
  reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);
 }
 eq(reverse,prior,"all inverse regions restore complete historical controller");
 function fn(raw,name){const s=raw.indexOf("def "+name+"("),n=raw.indexOf("\ndef ",s+1);ok(s>=0,"function exists "+name);return raw.slice(s,n<0?raw.length:n).trimEnd();}
 for(const name of ["import_type_audit","install_runtime","audits","get_blob","request","download","identity","encode_json","select_path","check","imports_of"])
  eq(fn(c,name),fn(prior,name),"literal native/type/object/axiom helper "+name);
 eq(fn(c,"restore_qualified"),fn(prior,"restore_qualified").replace("COPIED_ACTUAL121_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL203_EXISTING_SCOPE_NO_REEXECUTION"),"literal provider restoration except authority label");
 ok(!/^def (?:compile_source|compile_target|compile_provider|source_compile)\(/m.test(c),"no source compiler definition");
 eq((c.match(/native311-runtime-/g)||[]).length,2,"both runtime paths remain literal311");
 ok(!/native(?:321|331|341|351|361|371|381)-runtime-/.test(c),"no numeric namespace corruption");
 ok(c.includes("MANIFEST_PIN="+JSON.stringify(D.manifest.pin)),"frozen manifest identity in controller");
 ok(c.includes("EXPECTED_COUNTS="+JSON.stringify(m.counts)),"frozen complete counts");
 ok(c.includes("CURRENT_CONSUMED_COUNT=1146"),"actual existing consumption literal1146");
 eq(m.schema,"P196_HELD_NATIVE38_TYPE1_MANIFEST_V1","manifest schema");
 eq(m.repository,"taco-jpg/p196-algorithm","repository");
 eq(m.checkpoint_root,"research/checkpoints/494839-held-native38-type1","separate type-only root");
 eq(m.activation_path,m.checkpoint_root+"/ACTIVATE.json","activation path");
 eq(m.workflow_path,".github/workflows/research-494839-held-native38-type1-once.yml","fresh type-only workflow");
 eq(m.contract,D.contract.pin,"manifest contract pin");eq(m.dependencies,D.dependencies.pin,"manifest dependency pin");
 eq(m.subjects,contract.subjects,"complete selected subjects");eq(m.current_authority,contract.current_authority,"whole current authority");
 eq(m.original_authority,contract.original_authority,"whole original source authority");
 eq(m.baseline,m.current_authority,"baseline alias");
 const expected={copied_providers:42,copied_object_bytes:38886464,held_subjects:2,held_object_bytes:2528296,new_sources:0,drivers:2,driver_bytes:2768,public_types:2,structure_fields:0,ordered_audits:2,source_consumption_delta:0};
 eq(m.counts,expected,"exact two-object type-only scope");
 eq(m.runtime,obj.historical_manifest.runtime,"exact official runtime");
 eq(m.limits,obj.historical_manifest.limits,"literal resource limits");
 eq(m.official_sdk_modules,obj.historical_manifest.official_sdk_modules,"literal allowed SDK");
 eq(m.preservation,obj.historical_manifest.preservation,"literal current evidence preservation contract");
 eq(m.proof_gate,{...obj.historical_manifest.proof_gate,type_compiler_invocations_upper_bound:2},"literal type gate except two reviewed entries");
 ok(!("build_order" in m),"no fresh-source build order");
 for(const [key,pin]of Object.entries(m.current_authority)){if(D["authority_"+key])eq(D["authority_"+key].pin,pin,"exact authority role "+key);}
 eq(m.current_authority.providers,D.providers.pin,"actual203 providers");
 eq(m.current_authority.consumption,D.consumption.pin,"actual1146 consumption");
 eq(m.current_authority.adoption,D.adoption.pin,"actual38 adoption");
 eq(m.current_authority.ratification,D.ratification.pin,"actual38 Root ratification");
 eq(pool.providers.slice(0,198),obj.prior_providers.providers,"all first198 rows literal");
 eq(pool.providers.slice(198),ad.source_and_type_admissions,"five exact Native38 qualified rows");
 eq(pool.providers.length,203,"actual provider count");
 eq(pool.providers.reduce((n,p)=>n+p.object.bytes,0),113548136,"actual object bytes");
 eq(pool.binary_full_readback,{prior198:obj.prior_providers.binary_full_readback,native38:D.member_readback.pin},"exact actual outer binary custody");
 eq(rat.actual_authority,{adoption:D.adoption.pin,current:D.consumption.pin,providers:D.providers.pin},"exact actual authority selectors");
 eq(obj.consumption.count,1146,"current consumption count");
 eq(obj.consumption.entered_native38,ad.consumed,"actual nine entered originals");
 eq(ad.held_source_objects.map(r=>r.index),[0,1],"two original held objects remain outside adoption");
 eq(ad.source_and_type_admissions.map(r=>r.index),[2,3,5,6,7],"five actual38 admissions");
 eq(ad.uninvoked.map(r=>r.index),[4,10,11],"three original uninvoked sources remain distinct");
 eq(dep.baseline,D.providers.pin,"dependency actual authority");
 eq(dep.providers.length,42,"closed dependency rows");
 const modules=new Set(dep.providers.map(r=>r.module));
 for(const row of dep.providers){
  eq(row.original_qualification,pool.providers[row.provider_index],"whole provider row "+row.module);
  eq([row.module,row.source,row.object,row.imports],[row.original_qualification.module,row.original_qualification.source,row.original_qualification.object,row.original_qualification.imports],"literal source/object/import scope "+row.module);
  ok(row.imports.every(n=>modules.has(n)||m.official_sdk_modules.includes(n)),"closed supplier imports "+row.module);
 }
 eq(dep.providers.reduce((n,r)=>n+r.object.bytes,0),38886464,"copied dependency bytes");
 const repair=obj.driver_repair_peer,di=obj.driver_inverse;
 eq(repair.status,"CLOSED_HELD_TYPE_ONLY_DRIVER_REPAIR_PENDING_NATIVE","distinct held-driver peer");
 eq(repair.findings,[],"driver peer findings");
 eq(repair.whole_inverse,D.driver_inverse.pin,"driver inverse peer binding");
 eq(di.source_recompilation,false,"driver inverse prohibits source replay");
 for(const s of m.subjects){
  const i=s.index,a=obj["API_"+i],old=obj["old_driver_"+i],fresh=obj["driver_"+i],source=obj["source_"+i],sp=obj["source_peer_"+i];
  eq(s.source,D["source_"+i].pin,"whole held source "+i);
  eq(s.original_driver,D["old_driver_"+i].pin,"original rejected driver "+i);
  eq(s.corrected_driver,D["driver_"+i].pin,"corrected driver "+i);
  eq(s.original_source_API,D["API_"+i].pin,"original full API "+i);
  eq(s.original_source_peer,D["source_peer_"+i].pin,"original source peer "+i);
  eq(s.complete_subject_evidence,ad.selected_source_evidence[i],"complete adopted held original evidence "+i);
  eq(s.complete_held_record,ad.held_source_objects[i],"complete held record "+i);
  eq(s.complete_held_record.admitted,false,"held object not admitted "+i);
  eq(s.complete_held_record.source_replay_authorized,false,"source replay forbidden "+i);
  ok(obj.consumption.excluded_source_ids.includes(s.source.git_blob),"held source consumed "+i);
  ok(!pool.providers.some(p=>p.module===s.module),"held source absent qualified pool "+i);
  ok(!modules.has(s.module),"held module absent shared dependency mount "+i);
  eq(a.subject.full_source_utf8,source,"whole original API source bytes "+i);
  eq(a.subject.full_driver_utf8,old,"whole original API old-driver bytes "+i);
  eq(a.subject.driver,s.original_driver,"API original driver preserved "+i);
  eq(a.public_types,[s.complete_public_type],"full public type row "+i);
  eq(a.ordered_axiom_audits,s.corrected_type_descriptor.audits,"ordered current audit "+i);
  eq([sp.status,sp.subject.source,sp.subject.driver,sp.subject.API,sp.findings],
    ["CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",s.source,s.original_driver,s.original_source_API,[]],"original distinct source/type peer "+i);
  eq(di.items[i].full_before,old,"full inverse before driver "+i);
  eq(di.items[i].full_after,fresh,"full inverse after driver "+i);
  const edit={before:"open Agent107.FoldedTransducer\n",after:"open Agent107.FoldedTransducer\nopen P196.OriginalForwardImage\n"};
  eq(di.items[i].edit,edit,"single defining namespace opening "+i);
  eq(old.replace(edit.before,edit.after),fresh,"exact corrected complete driver "+i);
  eq(fresh.replace(edit.after,edit.before),old,"exact inverse restored old driver "+i);
  eq(H.textPin(s.complete_public_type.complete_imported_type),s.complete_public_type.type_identity,"complete imported type identity "+i);
  eq(H.textPin(s.complete_public_type.complete_imported_example),s.complete_public_type.example_identity,"complete imported example identity "+i);
  ok(old.includes(s.complete_public_type.complete_imported_example)&&fresh.includes(s.complete_public_type.complete_imported_example),"complete imported example literal "+i);
  eq(repair.subject.items[i],{module:s.module,source:s.source,old_driver:s.original_driver,driver:s.corrected_driver,retained_source_object:s.held_object},"exact held repair peer subject "+i);
  eq(repair.full_types[i].source_header,s.complete_public_type.complete_source_type,"full source header peer "+i);
  eq(repair.full_types[i].complete_type,s.complete_public_type.complete_imported_type,"full imported type peer "+i);
  eq(s.corrected_type_descriptor.public_type_count,1,"one full imported public type "+i);
  eq(s.corrected_type_descriptor.structure_field_count,0,"zero extra structure fields "+i);
 }
 const main=fn(c,"main"),handler=c.slice(c.indexOf('if __name__ == "__main__":'));
 ok(main.includes('for i,s in enumerate(m["subjects"]):'),"separate corrected type iteration");
 ok(main.includes('all(not (imports/(other["module"].replace(".","/")+".olean")).exists()'),"no unrelated held object exposed");
 ok(main.includes('dest.unlink()'),"held object unmounted between independent drivers");
 eq((main.match(/import_type_audit\(/g)||[]).length,1,"single generic type entry in bounded two-item loop");
 ok(main.includes('"admitted_by_runner":False')&&main.includes('"source_consumption_delta":0'),"runner never adopts or consumes source");
 ok(handler.includes('"TYPE_EXPLICIT_UNINVOKED"')&&handler.includes('"TYPE_ENTRY_WITHOUT_COMPLETE_RECEIPT"'),"partial type-entry evidence remains explicit");
 ok(handler.includes('for i,s in enumerate(CURRENT_MANIFEST["subjects"]):'),"partial handler covers both selected drivers");
 const wf=obj.workflow,pub=obj.publisher;
 ok(wf.includes(JSON.stringify(D.controller.pin)),"workflow exact controller pin");
 ok(wf.includes(m.activation_path)&&wf.includes("github.run_attempt == 1 && github.run_number == 1"),"single fresh activation-only workflow");
 ok(pub.includes(m.checkpoint_root)&&pub.includes(m.workflow_path),"publisher exact isolated paths");
 ok(pub.includes('root+"/CONTROLLER.py"')&&pub.includes('root+"/MANIFEST.json"'),"canonical uppercase publisher paths");
 ok(pub.includes("ROOT_RELEASED_FIXED_HELD_TYPE_ONLY_BATCH")&&pub.includes("ROOT_ACTIVATED_HELD_SOURCE_FULL_TYPE_ONLY"),"literal flat held-type release status");
 ok(pub.includes("expected_sha:head")&&pub.includes("force:false"),"sole-parent non-forcing activation publication");
 eq(obj.workflow_publisher_derivation.workflow.full_after,wf,"whole workflow derivation");
 eq(obj.workflow_publisher_derivation.publisher.full_after,pub,"whole publisher derivation");
 eq(obj.python_gate_input.controller,D.controller.pin,"complete Python gate exact controller");
 eq(obj.python_gate_input.manifest,D.manifest.pin,"complete Python gate exact manifest");
 eq(obj.python_gate_input.catalog_count,61,"complete gate catalog count");
 eq(obj.python_gate_input.catalog_bytes,6935853,"complete gate catalog bytes");
 eq(obj.python_gate_interface.source,D.python_gate_source.pin,"Python gate source interface");
 eq(obj.python_gate_interface.input,D.python_gate_input.pin,"Python gate input interface");
 ok(obj.python_gate_source.includes('env["validate_inputs"]()'),"complete exact validation is evaluated by real gate");
 ok(obj.python_gate_source.includes('demand(not (set(sites)-visited)'),"every extracted require site must execute");
 ok(!obj.python_gate_source.includes('env["main"](')&&!obj.python_gate_source.includes('env["import_type_audit"]('),"gate does not invoke subject or controller main");
 eq(obj.python_gate_interface.boundary,{controller_main:0,source:0,type:0,provider_restore:0,runtime_install:0,observer:0,adopter:0,original_run_job_log_endpoints:0,git_writes:0,ref_mutations:0},"explicit data-only execution boundary");
 return{schema:"P196_HELD_NATIVE38_TYPE1_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS",comparisons:checks.length,findings,checks,controller:D.controller.pin,manifest:D.manifest.pin,workflow:D.workflow.pin,publisher:D.publisher.pin,source_compiler_invocations:0,type_compiler_invocations:0,actual_python_gate_invocations:0,qualification:"Pure structural/source/API/current-authority checks only. Complete real Python validation and Root release remain separate required gates; this checker does not invoke controller, source, type, runtime, observer, adopter or publisher."};
}
