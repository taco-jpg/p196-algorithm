function buildNative41Controls(d,H) {
  const parse=k=>{if(!d[k])throw new Error("Missing whole input "+k);if(!H.equal(H.textPin(d[k].raw),d[k].pin))throw new Error("Whole identity "+k);return JSON.parse(d[k].raw);};
  const read=k=>{if(!d[k]||!H.equal(H.textPin(d[k].raw),d[k].pin))throw new Error("Whole identity "+k);return d[k].raw;};
  const clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>H.equal(a,b),assert=(x,n)=>{if(!x)throw new Error(n);};
  const old=parse("prior_manifest"),current=parse("current"),pool=parse("providers"),fixed=parse("fixed_six"),adjunct=parse("qualification"),baseline=parse("authority_baseline");
  const oldController=read("prior_controller"),oldWorkflow=read("prior_workflow"),oldPublisher=read("prior_publisher");
  const block=read("authority_block"),physical=read("physical_block"),selection=read("selection_block");
  const cp=parse("checkpoint_readback");
  assert(pool.providers.length===211 && pool.counts.total_object_bytes===120604416,"Actual211 provider count");
  assert(current.count===1158 && current.excluded_source_ids.length===1158,"Actual1158 exclusions");
  assert(fixed.subjects.length===6 && fixed.totals.public_types===19 && fixed.totals.ordered_audits===19,"Fixed six full-type totals");
  assert(fixed.subjects.reduce((n,t)=>n+t.source.bytes,0)===fixed.totals.source_bytes && fixed.subjects.reduce((n,t)=>n+t.driver.bytes,0)===fixed.totals.driver_bytes,"Exact frozen source and driver byte totals");
  assert(Array.isArray(adjunct.findings) && adjunct.findings.length===0 && Number.isSafeInteger(adjunct.comparisons) && adjunct.comparisons>0,"Current exact supplier qualification");
  const manifest=clone(old);
  manifest.schema="P196_FINITE196_NATIVE41_MANIFEST_V1";
  manifest.status="FROZEN_EXACT_SIX_FRESH_SOURCES_PENDING_ROOT_REVIEW_AND_NATIVE";
  manifest.checkpoint_root="research/checkpoints/494839-finite196-native41";
  manifest.workflow_path=".github/workflows/research-494839-finite196-native41-once.yml";
  manifest.activation_path=manifest.checkpoint_root+"/ACTIVATE.json";
  for(const [k,v]of Object.entries(baseline)){assert(!(k in manifest.baseline)||same(manifest.baseline[k],v),"Unchanged historical baseline role "+k);manifest.baseline[k]=v;}
  const extra={native40_original_manifest:d.prior_manifest.pin,native40_adoption_checkpoint:cp.commit,native40_adoption_checkpoint_readback:d.checkpoint_readback.pin};
  for(const [k,v]of Object.entries(extra)){assert(!(k in manifest.baseline)||same(manifest.baseline[k],v),"Compatible current baseline role "+k);manifest.baseline[k]=v;}
  assert(same(manifest.baseline.current1158,d.current.pin),"Exact current1158 baseline");
  manifest.current_consumption={authority:d.current.pin,count:1158,excluded_source_ids:clone(current.excluded_source_ids)};
  manifest.build_order=fixed.subjects.map(t=>({
    index:t.index,module:t.module,relative_source:t.module.replaceAll(".","/")+".lean",source:t.source,
    role:"new_guard_source",imports:t.imports,audits:t.ordered_audits,namespace:t.module,api:t.API,peer:t.peer,
    public_type_audit:{module:t.module,source:t.driver,relative_source:t.module.replaceAll(".","/")+"ImportedPublicTypes.lean",
      public_type_count:t.public_type_count,structure_field_count:0,audits:t.ordered_audits},
    evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",
    api_source_text_path:["subject","full_source_utf8"],api_driver_text_path:["subject","full_driver_utf8"],
    api_ordered_audits_path:["ordered_axiom_audits"],peer_status:"CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE",
    peer_findings_check:{path:["findings"],expected:[]},peer_identity_layout:"SUBJECT"}));
  manifest.public_type_audits_by_module=Object.fromEntries(manifest.build_order.map(t=>[t.module,t.public_type_audit]));
  manifest.counts={copied_providers:211,copied_object_bytes:120604416,new_sources:6,source_bytes:fixed.totals.source_bytes,drivers:6,driver_bytes:fixed.totals.driver_bytes,public_types:19,ordered_audits:19};
  manifest.historical_native40_current_parent_qualification=clone(old.current_parent_qualification);
  manifest.historical_native40_source_metadata_adjuncts=clone(old.current_source_metadata_adjuncts);
  manifest.historical_native40_authority_component=clone(old.authority_component);
  manifest.historical_native40_qualification=old.qualification;
  manifest.historical_native40_complete_validation_preflight={harness:d.prior_gate_harness.pin,input:d.prior_gate_input.pin,result:d.prior_gate_result.pin,receipt:d.prior_gate_receipt.pin,route:"CLOSED_NO_REENTRY"};
  manifest.historical_native40_source_packet_checkpoint=clone(old.source_packet_checkpoint);
  manifest.current_parent_qualification=d.qualification.pin;
  manifest.historical_native40_generated_SDK_qualification=clone(old.current_generated_SDK_qualification);
  manifest.historical_native40_generated_SDK_owner_audit=clone(old.current_generated_SDK_owner_audit);
  delete manifest.current_generated_SDK_qualification;
  delete manifest.current_generated_SDK_owner_audit;
  manifest.current_source_metadata_adjuncts=[d.qualification.pin,d.fixed_six.pin];
  manifest.source_checkpoints=[...clone(old.source_checkpoints),{commit:cp.commit,readback:d.checkpoint_readback.pin}];
  manifest.source_packet_checkpoint={commit:cp.commit,readback:d.checkpoint_readback.pin,scope:"Actual211/current1158 authority; all six selected source/type/API/peer packets are immutable and current-qualified, with Root-owned staging before activation."};
  manifest.authority_component={builder:d.authority_builder.pin,block:d.authority_block.pin,input_map:d.authority_input_map.pin,baseline:d.authority_baseline.pin,physical_checkpoint_block:d.physical_block.pin,fixed_selection_block:d.selection_block.pin,authority_rows:211,exclusions:1158};
  manifest.qualification="Exactly six fresh source/driver/API/peer tuples under actual211/current1158, in order MiddlePacket, UniformCuts, LeftStock, Strip, Minimal, FlatRegeneration. The literal first208 provider rows and all prior held-type qualification remain unchanged; the original Native40 execution used208. Three actual Native40 source/type admissions and six consumptions are retained. Explicitly-uninvoked Minimal remains eligible without source replay. Every accepted historical qualification, resource, axiom, partial-evidence and whole-byte custody gate remains intact. The selected pending edges are MiddlePacket to UniformCuts and LeftStock plus Strip to Minimal. CoreProjection, ProductiveEscape and SuffixCycle are copied qualified objects. Root alone publishes a fresh activation after complete exact CPython validate_inputs succeeds.";
  manifest.validation_data_preflight={...clone(old.validation_data_preflight),scope:"Complete exact Native41 validate_inputs function and every historical/current require predicate",required_cases:["Complete final Native41 validation"]};
  const manifestRaw=JSON.stringify(manifest,null,2)+"\n",manifestPin=H.textPin(manifestRaw);
  const start=oldController.indexOf("    # Actual Native38 authority: five admissions, two held source objects, two source failures, three uninvoked.\n");
  const end=oldController.indexOf('    available = {p["module"] for p in providers}',start);
  assert(start>=0&&end>start,"Unique prior authority boundary");
  const historical=oldController.slice(start,end);
  const requiredCounts={'m["current_consumption"]':1,'m["build_order"]':1,'m["counts"]':1,'m["current_parent_qualification"]':1,'m["current_source_metadata_adjuncts"]':1,'m["current_generated_SDK_qualification"]':1,'m["current_generated_SDK_owner_audit"]':1,'CURRENT_CONSUMED_COUNT':1,'EXPECTED_COUNTS':1};
  for(const [token,n]of Object.entries(requiredCounts))assert(historical.split(token).length-1===n,"Exact prior dynamic reference count "+token);
  let frozen=historical;
  for(const field of ["current_consumption","build_order","counts","current_parent_qualification","current_source_metadata_adjuncts","current_generated_SDK_qualification","current_generated_SDK_owner_audit"])frozen=frozen.replaceAll('m["'+field+'"]','prior_manifest40["'+field+'"]');
  frozen=frozen.replaceAll("CURRENT_CONSUMED_COUNT",'prior_manifest40["current_consumption"]["count"]').replaceAll("EXPECTED_COUNTS",'prior_manifest40["counts"]');
  const preload='    prior_manifest40 = json.loads(get_blob(m["baseline"]["native40_original_manifest"]))\n';
  const currentRegion=preload+frozen+block+(block.endsWith("\n")?"":"\n")+physical+selection;
  const edits=[];
  const add=(at,before,after,label)=>{assert(oldController.slice(at,at+before.length)===before,"Exact before region "+label);edits.push({start:at,end:at+before.length,before,after,label});};
  add(start,historical,currentRegion,"Preload original40 manifest; freeze its nine current selection/count/SDK references; append exact211 authority, physical checkpoint and six fresh targets");
  const lines=oldController.split("\n");let offset=0;
  for(const line of lines){
    if(offset<start||offset>=end){
      let next=line;
      if(line.startsWith("MANIFEST_PIN="))next="MANIFEST_PIN="+JSON.stringify(manifestPin);
      else if(line.startsWith("EXPECTED_COUNTS="))next="EXPECTED_COUNTS="+JSON.stringify(manifest.counts);
      else if(line.startsWith("CURRENT_CONSUMED_COUNT="))next="CURRENT_CONSUMED_COUNT=1158";
      else next=line.replace(/native40(?![0-9])/g,"native41").replace(/NATIVE40(?![0-9])/g,"NATIVE41").replace("COPIED_ACTUAL208_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL211_EXISTING_SCOPE_NO_REEXECUTION");
      if(next!==line)add(offset,line,next,line.startsWith("MANIFEST_PIN=")?"Exact manifest pin":line.startsWith("EXPECTED_COUNTS=")?"Exact current counts":line.startsWith("CURRENT_CONSUMED_COUNT=")?"Exact current exclusions":"Fresh route/schema or truthful copied-authority label");
    }
    offset+=line.length+1;
  }
  function applyInverse(before,regions){
    const sorted=regions.slice().sort((a,b)=>a.start-b.start);let pos=0,out="",sealed=[];
    for(const r of sorted){assert(r.start>=pos && before.slice(r.start,r.end)===r.before,"Disjoint exact whole inverse "+r.label);out+=before.slice(pos,r.start);const afterStart=out.length;out+=r.after;sealed.push({label:r.label,before_start_utf16:r.start,before_end_utf16:r.end,after_start_utf16:afterStart,after_end_utf16:out.length,before:r.before,after:r.after,before_identity:H.textPin(r.before),after_identity:H.textPin(r.after)});pos=r.end;}
    out+=before.slice(pos);let reverse=out;for(const r of sealed.slice().reverse())reverse=reverse.slice(0,r.after_start_utf16)+r.before+reverse.slice(r.after_end_utf16);assert(reverse===before,"Whole reverse reconstruction");return{raw:out,inverse:{before:H.textPin(before),after:H.textPin(out),regions:sealed,whole_reverse_exact:true}};
  }
  const controller=applyInverse(oldController,edits);
  assert((controller.raw.match(/native311-runtime-/g)||[]).length===(oldController.match(/native311-runtime-/g)||[]).length,"Literal numeric native311 runtime paths");
  assert(!controller.raw.includes("native401-runtime-") && !controller.raw.includes("native411-runtime-"),"No numeric runtime namespace corruption");
  const controllerPin=H.textPin(controller.raw);
  const workflowNew=oldWorkflow.replace(/native40(?![0-9])/g,"native41").replace(/NATIVE40(?![0-9])/g,"NATIVE41").replace(/Native40(?![0-9])/g,"Native41").replace(JSON.stringify(d.prior_controller.pin),JSON.stringify(controllerPin)).replace("Copy208 exact existing objects","Copy211 exact existing objects");
  const publisherNew=oldPublisher.replace(/native40(?![0-9])/g,"native41").replace(/NATIVE40(?![0-9])/g,"NATIVE41").replace(/Native40(?![0-9])/g,"Native41");
  function lineInverse(before,after){
    const bl=before.split("\n"),al=after.split("\n");assert(bl.length===al.length,"Same-line routing derivative");let at=0,rs=[];for(let i=0;i<bl.length;i++){if(bl[i]!==al[i])rs.push({start:at,end:at+bl[i].length,before:bl[i],after:al[i],label:"Exact routing, identity or copied-authority label"});at+=bl[i].length+1;}const v=applyInverse(before,rs);assert(v.raw===after,"Whole line inverse");return v.inverse;
  }
  const inverse={schema:"P196_NATIVE41_COMPLETE_CONTROL_INVERSE_V1",status:"WHOLE_FORWARD_AND_REVERSE_EXACT",controller:controller.inverse,workflow:lineInverse(oldWorkflow,workflowNew),publisher:lineInverse(oldPublisher,publisherNew),manifest:{before:d.prior_manifest.pin,after:manifestPin,before_utf8:d.prior_manifest.raw,after_utf8:manifestRaw},historical_dynamic_references:requiredCounts,current_authority:{providers:d.providers.pin,current:d.current.pin},actual_calls:0};
  return {manifest,manifestRaw,controller:controller.raw,workflow:workflowNew,publisher:publisherNew,inverse,counts:manifest.counts};
}
