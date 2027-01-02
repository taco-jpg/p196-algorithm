function checkNative29Packet(d,H){
 const checks=[],equal=H.equal,must=(v,label)=>{checks.push({label,matched:!!v});if(!v)throw Error("Native29 static: "+label);};
 const wrappers={prior_manifest:d.prior_manifest,prior_controller:d.prior_controller,prior_workflow:d.prior_workflow,prior_publisher:d.prior_publisher,
  actual173:d.actual173,current1099:d.current1099,native28_adoption:d.native28_adoption,native28_ratification:d.native28_ratification,
  actual171:d.actual171,current1093:d.current1093,native27_adoption:d.native27_adoption,native27_ratification:d.native27_ratification,
  native28_adopter_receipt:d.native28_adopter_receipt,native28_observer_receipt:d.native28_observer_receipt,
  prior_observer:d.prior_observer,prior_observer_plan:d.prior_observer_plan,prior_observation:d.prior_observation,
  prior_member_readback:d.prior_member_readback,prior_custody:d.prior_custody,prior_physical_readback:d.prior_physical_readback,
  flatdebt_parent_join:d.flatdebt_parent_join,peer_status_adapter:d.peer_status_adapter,source_checkpoint_readback:d.source_checkpoint_readback,authority_checkpoint_readback:d.authority_checkpoint_readback,
  current_parent_qualification:d.current_parent_qualification,manifest:d.manifest,controller:d.controller,workflow:d.workflow,publisher:d.publisher,
  authority_validator:d.authority_validator,authority_block_builder:d.authority_block_builder,authority_block:d.authority_block,
  manifest_builder_core:d.manifest_builder_core,parent_builder:d.parent_builder,control_builder:d.control_builder,
  controller_inverse:d.controller_inverse,workflow_inverse:d.workflow_inverse,publisher_inverse:d.publisher_inverse,manifest_inverse:d.manifest_inverse};
 for(const [key,w] of Object.entries(wrappers))must(w&&typeof w.raw==="string"&&equal(H.textPin(w.raw),w.pin),"Whole immutable document "+key);
 const authority=Function(d.authority_validator.raw+";return validateNative28Authority;")()(d,H);
 for(const c of authority.checks)must(c.matched,"Authority: "+c.label);
 must(equal(d.targets.map(t=>t.key),["predecessor","longcap","rightpadding","normalized","growthdebt","flatdebt","ffg","rightcore","growthcore","corebirth"]),"Exact fixed topological ten-source order");
 const counts={"copied_providers":173,"copied_object_bytes":90506944,"new_sources":10,"source_bytes":146674,"drivers":10,"driver_bytes":24466,"public_types":32,"ordered_audits":32};
 const byModule=new Map(d.actual173.data.providers.map((r,i)=>[r.module,{r,i}]));
 const selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t]));
 for(const [i,t] of d.targets.entries()){
  for(const key of ["source","driver","API","peer"])must(equal(H.textPin(t[key].raw),t[key].pin),"Whole target "+i+" "+key);
  const c=d.closures[t.key];must(equal(H.textPin(c.raw),c.pin),"Whole closure "+i);
  const a=t.API.data,p=t.peer.data,subject=t.peer_identity_layout==="TOP_LEVEL"?p:p.subject;
  must(equal([a.subject.source,a.subject.driver,subject.source,subject.driver,subject.API],[t.source.pin,t.driver.pin,t.source.pin,t.driver.pin,t.API.pin]),"Exact closed source/driver/API identity "+i);
  must(["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(p.status)&&equal(p.findings,[]),"Closed zero-finding peer "+i);
  must(!d.current1099.data.excluded_source_ids.includes(t.source.pin.git_blob)&&!byModule.has(a.subject.module),"Fresh unconsumed target "+i);
  const src=t.api_source_text_path.reduce((v,k)=>v[k],a),drv=t.api_driver_text_path.reduce((v,k)=>v[k],a);
  must(src===t.source.raw&&drv===t.driver.raw,"Complete exact API source and driver "+i);
  const audits=t.api_ordered_audits_path.reduce((v,k)=>v[k],a),namespace=a.subject.namespace||a.subject.module;
  must(equal([...t.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:namespace+"."+m[1]),audits),"Exact source audit sequence "+i);
  must(equal([...t.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]),audits),"Exact imported-type audit sequence "+i);
  must(a.public_types.length===[2,4,6,3,2,3,1,6,3,2][i]&&audits.length===[2,4,6,3,2,3,1,6,3,2][i],"Complete public type and audit count "+i);
  must(a.public_types.filter(x=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(x.kind)).length===0,"Exact zero structure projection count "+i);
  const cone=t.closure_nodes_path.reduce((v,k)=>v[k],c.data);
  for(const n of cone){
   const own=selected.get(n.module),prior=byModule.get(n.module);must(!!own||!!prior,"Current dependency exists "+i+" "+n.module);
   const expectedSource=own?own.source.pin:prior.r.source;
   const override=d.current_parent_qualification.data.historical_owner_overrides.find(v=>v.consumer===a.subject.module&&equal(v.closure,c.pin)&&equal(v.old_owner,n.source)&&equal(v.current_owner,expectedSource));
   must(equal(n.source,expectedSource)||(t.key==="flatdebt"&&n.module==="P196.OriginalMotifScalarGrowthDebt"&&override&&equal(override.parent_qualification,d.flatdebt_parent_join.pin)&&equal(override.peer_status_qualification,d.peer_status_adapter.pin)),"Exact current source owner or sole qualified historical FlatDebt owner "+i+" "+n.module);
   const imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):prior.r.imports;
   must(equal(n.imports,imports),"Exact current imported module set "+i+" "+n.module);
   if(!own&&n.object)must(equal(n.object,prior.r.object),"Literal qualified object owner "+i+" "+n.module);
  }
 }
 for(const row of d.peer_status_adapter.data.rows){
  const old=d.old_status_peers[row.name],now=d.targets.find(t=>equal(t.peer.pin,row.successor)).peer;
  must(equal(H.textPin(old.raw),old.pin)&&equal(old.pin,row.original),"Exact retained original status-only peer "+row.name);
  const expected=JSON.parse(JSON.stringify(old.data));expected.status=d.peer_status_adapter.data.required_status;
  must(equal(expected,now.data)&&old.raw.replace(JSON.stringify(d.peer_status_adapter.data.old_status),JSON.stringify(d.peer_status_adapter.data.required_status))===now.raw,"Only literal status value changes; all subjects/checks/history unchanged "+row.name);
 }
 for(const [i,t] of d.targets.entries()){
  must(equal([...t.driver.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),[t.API.data.subject.module]),"Complete driver imports only exact own source "+i);
  must(!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(t.source.raw)&&!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(t.driver.raw),"Exact inherited forbidden-proof token gate preflight "+i);
 }
 const parent=Function(d.parent_builder.raw+";return buildNative29CurrentParentQualification;")()(d,H);
 must(equal(parent,d.current_parent_qualification.data),"Rebuilt exact additive current173 parent qualification");
 must(equal(parent.counts,{project_modules:51,qualified:41,selected_fresh:10})&&parent.historical_owner_overrides.length===1,"Complete current173 plus selected closure with one exact Root-qualified parent successor");
 const m=Function(d.authority_validator.raw+"\n"+d.manifest_builder_core.raw+";return buildNative29Manifest;")()(d,H);
 must(equal(m,d.manifest.data)&&equal(m.counts,counts),"Exact source-list-driven frozen manifest");
 must(m.current_consumption.count===1099&&equal(m.current_consumption.authority,d.current1099.pin)&&equal(m.current_consumption.excluded_source_ids,d.current1099.data.excluded_source_ids),"Complete current1099 exclusion gate");
 for(const [key,value] of Object.entries(d.prior_manifest.data.baseline))must(equal(m.baseline[key],value),"Retained historical baseline literal "+key);
 must(!Object.keys(m.baseline).some(k=>/^native25_(adoption|ratification)$/.test(k)),"No fabricated Native25 adoption or ratification");
 for(const key of ["runtime","official_sdk_modules","sdk_provenance","limits","source_checkpoints","preservation"])must(equal(m[key],d.prior_manifest.data[key]),"Inherited runtime/SDK/limit/preservation contract "+key);
 for(const [i,t] of m.build_order.entries()){
  must(t.index===i&&equal([t.source,t.api,t.peer,t.public_type_audit.source],[d.targets[i].source.pin,d.targets[i].API.pin,d.targets[i].peer.pin,d.targets[i].driver.pin]),"Frozen selected row "+i);
  must(t.public_type_audit.structure_field_count===0&&equal(t.public_type_audit,m.public_type_audits_by_module[t.module]),"Complete selected imported-type projection "+i);
 }
 const block=Function(d.authority_block_builder.raw+";return buildNative29AuthorityBlock;")()(d,H);
 must(block===d.authority_block.raw,"Complete current adopted authority block reproduced");
 const derived=Function(d.control_builder.raw+";return deriveNative29Controls;")()({manifest:d.manifest,controller:d.prior_controller.raw,workflow:d.prior_workflow.raw,publisher:d.prior_publisher.raw,authority_block:block},H);
 for(const key of ["controller","workflow","publisher"]){
  must(derived[key].source===d[key].raw,"Complete exact control derivative "+key);
  const inv=d[key+"_inverse"].data;
  must(equal(inv,derived[key].inverse),"Exact complete reversible control inverse "+key);
  must(inv.before_utf8===d["prior_"+key].raw&&inv.after_utf8===d[key].raw&&equal(inv.before,d["prior_"+key].pin)&&equal(inv.after,d[key].pin),"Whole inverse endpoint pins "+key);
  let fw=inv.before_utf8;
  for(const [i,e] of inv.ordered_edits.entries()){must(fw.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before,"Forward exact "+key+" region "+i);fw=fw.slice(0,e.at_utf16)+e.after+fw.slice(e.at_utf16+e.before.length);}
  let rv=inv.after_utf8;
  for(const [i,e] of [...inv.ordered_edits].reverse().entries()){must(rv.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"Reverse exact "+key+" region "+i);rv=rv.slice(0,e.at_utf16)+e.before+rv.slice(e.at_utf16+e.after.length);}
  must(fw===inv.after_utf8&&rv===inv.before_utf8,"Whole forward and reverse text "+key);
 }
 const mi=d.manifest_inverse.data;
 must(mi.before_utf8===d.prior_manifest.raw&&mi.after_utf8===d.manifest.raw&&equal(mi.before,d.prior_manifest.pin)&&equal(mi.after,d.manifest.pin),"Whole manifest inverse endpoints");
 let fw=mi.before_utf8,rv=mi.after_utf8;
 for(const [i,e] of mi.ordered_edits.entries()){must(fw.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before,"Manifest forward region "+i);fw=fw.slice(0,e.at_utf16)+e.after+fw.slice(e.at_utf16+e.before.length);}
 for(const [i,e] of [...mi.ordered_edits].reverse().entries()){must(rv.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after,"Manifest reverse region "+i);rv=rv.slice(0,e.at_utf16)+e.before+rv.slice(e.at_utf16+e.after.length);}
 must(fw===mi.after_utf8&&rv===mi.before_utf8,"Whole manifest exact roundtrip");
 for(const x of derived.functions)must(x.literal||["write_api","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"].includes(x.name),"Explicit bounded function delta "+x.name);
 must(derived.functions.length===29&&derived.functions.filter(x=>x.literal).length===23,"Twenty-three literal function bodies of twenty-nine");
 for(const name of ["invoke_original_guard","import_type_audit","install_fresh_object","install_runtime","audits","get_blob"])must(derived.functions.find(x=>x.name===name)?.literal===true,"Literal inherited executable gate "+name);
 const tail=s=>{const a=s.indexOf('    available = {p["module"] for p in providers}'),b=s.indexOf("\ndef ",a);return s.slice(a,b);};
 must(tail(d.prior_controller.raw)===tail(d.controller.raw),"Entire fresh source/API/peer/imported-type intake tail literal");
 must(d.controller.raw.includes(block),"Complete current authority block inserted exactly");
 for(const match of block.matchAll(/m\["baseline"\]\["([^"]+)"\]/g))must(Object.prototype.hasOwnProperty.call(d.manifest.data.baseline,match[1]),"Every actual authority selector exists in frozen baseline "+match[1]);
 must(d.manifest.data.source_packet_checkpoint.commit===d.source_checkpoint&&equal(d.manifest.data.source_packet_checkpoint.readback,d.source_checkpoint_readback.pin)&&d.source_checkpoint_readback.data.commit===d.source_checkpoint&&d.source_checkpoint_readback.data.mismatches===0,"CP732 exact source packet publication checkpoint");

 const z=s=>{const a=s.indexOf('    zero25 = json.loads('),b=s.indexOf('    require(m["counts"]',a);return s.slice(a,b);};
 must(z(d.prior_controller.raw)===z(d.controller.raw),"Complete separate Native25 zero-entry block literal");
 must(d.publisher.raw.replaceAll("Native29","Native28").replaceAll("native29","native28").replaceAll("NATIVE29","NATIVE28")===d.prior_publisher.raw,"Publisher solely current namespace derivative");
 must(d.publisher.raw.includes('release.status!=="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"')&&d.publisher.raw.includes("Object.prototype.hasOwnProperty.call(release,k)")&&d.publisher.raw.includes("force:false")&&d.publisher.raw.includes("expected_sha:head"),"Exact flat release consumer and nonforced sole-parent CAS retained");
 must(d.workflow.raw.includes("if: github.run_attempt == 1 && github.run_number == 1")&&d.workflow.raw.includes("cancel-in-progress: false")&&d.workflow.raw.includes("Copy173 exact existing objects"),"Exact first-run workflow guard and current copied baseline label");
 must(d.workflow.raw.includes("pin="+JSON.stringify(d.controller.pin))&&d.controller.raw.includes("MANIFEST_PIN="+JSON.stringify(d.manifest.pin)),"Exact workflow/controller/manifest binding");
 for(const w of [d.publisher,d.authority_validator,d.manifest_builder_core,d.parent_builder,d.control_builder,d.authority_block_builder]){new Function(w.raw);must(true,"Syntax-only JS declaration "+w.pin.git_blob);}
 return{schema:"P196_NATIVE29_CONTROL_STATIC_CHECKS_V1",status:"CLOSED_PREPARATION_ONLY",subject:{manifest:d.manifest.pin,controller:d.controller.pin,workflow:d.workflow.pin,publisher:d.publisher.pin},counts,authority_checkpoint:d.authority_checkpoint,authority_comparisons:authority.comparisons,comparisons:checks.length,checks,findings:[],function_comparisons:derived.functions,controller_regions:derived.controller.inverse.ordered_edits.length,workflow_regions:derived.workflow.inverse.ordered_edits.length,publisher_regions:derived.publisher.inverse.ordered_edits.length,execution:{pure_metadata_checks_only:true,native_invocations:0,original_endpoint_requests:0,actual_observer_invocations:0,actual_adopter_invocations:0,publisher_invocations:0,ref_mutations:0}};
}
