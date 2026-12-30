return function build(H, baselineSourceRaw, diagnosticSourceRaw, diagnosticAdoptionRaw) {
  const need=(v,m)=>{if(!v)throw Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const samePin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const encode=x=>JSON.stringify(x,null,2)+"\n";
  const baseline=JSON.parse(baselineSourceRaw), diagnostic=JSON.parse(diagnosticSourceRaw);
  const adoption=JSON.parse(diagnosticAdoptionRaw);
  need(H.pin(baselineSourceRaw).git_blob==="65ffce76a0ee6ab625bb279d09a3dc51b1ddf25c","EXACT_RUNTIME_BASE");
  need(H.pin(diagnosticSourceRaw).git_blob==="46cbf5f277c75457f97efc4cdeaf338fb4fd5471","EXACT_DIAGNOSTIC_SOURCE");
  need(H.pin(diagnosticAdoptionRaw).git_blob==="c5b02969d6f298f3c85b0dba27b021f2f398fa1f","GENUINE_DIAGNOSTIC_ADOPTION");
  const B={}, D={};
  for(const r of baseline.records)if(typeof r.complete_utf8==="string"){need(samePin(H.pin(r.complete_utf8),r.identity),"BASE_RECORD:"+r.role);B[r.role]=r.complete_utf8;}
  for(const r of diagnostic.records){need(typeof r.raw==="string"&&samePin(H.pin(r.raw),r.identity),"DIAGNOSTIC_RECORD:"+r.role);D[r.role]=r.raw;}
  need(D["before/integrate_post14d.py"]===B["bundle/integrate_post14d.py"]&&
       D["before/test_integrate_post14d.py"]===B["bundle/test_integrate_post14d.py"],"DIAGNOSTIC_BASE_JOIN");
  const helper=D["current/integrate_post14d.py"],tests=D["current/test_integrate_post14d.py"];
  need(adoption.status==="ACCEPTED_DIAGNOSTIC_ONLY_SOURCE"&&samePin(adoption.source,H.pin(diagnosticSourceRaw))&&
       adoption.current_operative.helper===H.pin(helper).git_blob&&adoption.current_operative.tests===H.pin(tests).git_blob&&
       adoption.current_operative.required_python_cases===13&&adoption.authority===null&&
       adoption.current_Python===null&&adoption.current_integration===null&&adoption.native_acceptance===null,"ROOT_DIAGNOSTIC_JOIN");
  const after={},pairs=[];
  function wholePair(role,before,value) {
    need(typeof before==="string"&&typeof value==="string"&&before!==value,"REAL_PAIR:"+role);
    let start=0;
    while(start<before.length&&start<value.length&&before[start]===value[start])start++;
    if(start>0&&/[\uDC00-\uDFFF]/.test(before[start]||""))start--;
    let x=before.length,y=value.length;
    while(x>start&&y>start&&before[x-1]===value[y-1]){x--;y--;}
    if(x<before.length&&/[\uDC00-\uDFFF]/.test(before[x]||"")){x--;y--;}
    pairs.push({role,before:{identity:H.pin(before),complete_utf8:before},
      after:{identity:H.pin(value),complete_utf8:value},coordinate_unit:"sequential UTF-8 bytes",
      spans:[{offset_utf8:H.utf8(before.slice(0,start)).length,before_utf8:before.slice(start,x),after_utf8:value.slice(start,y)}]});
    after[role]=value;
  }
  wholePair("bundle/integrate_post14d.py",B["bundle/integrate_post14d.py"],helper);
  wholePair("bundle/test_integrate_post14d.py",B["bundle/test_integrate_post14d.py"],tests);
  const oldSpec=JSON.parse(B["bundle/runtime-spec.json"]),spec=JSON.parse(B["bundle/runtime-spec.json"]);
  const adoptionPin=H.pin(diagnosticAdoptionRaw);
  spec.post14d_source=H.pin(diagnosticSourceRaw);
  spec.bundle_files["integrate_post14d.py"]=H.pin(helper);
  spec.bundle_files["test_integrate_post14d.py"]=H.pin(tests);
  need(spec.post14d_case_count===12&&spec.wrapper_case_count===12,"OLD_SUITE_COUNTS");
  spec.post14d_case_count=13;
  spec.accepted_inputs.post14d_source_adoption=adoptionPin;
  spec.post14d_independent_review=adoptionPin;
  spec.post14d_predicate_baseline={
    source:oldSpec.post14d_source,
    independent_review:oldSpec.post14d_independent_review,
    Root_adoption:oldSpec.accepted_inputs.post14d_source_adoption,
    scope:"All mathematical and composition predicates remain literal. The current Root review admits only the bounded failure observer and thirteenth helper case."
  };
  wholePair("bundle/runtime-spec.json",B["bundle/runtime-spec.json"],encode(spec));
  let controller=B["bundle/integration_controller.py"];
  const controllerSpans=[];
  function replaceOne(before,value,label){
    const pos=controller.indexOf(before);
    need(pos>=0&&controller.indexOf(before,pos+before.length)<0,"UNIQUE_REPLACEMENT:"+label);
    controllerSpans.push({label,offset_utf8:H.utf8(controller.slice(0,pos)).length,before_utf8:before,after_utf8:value});
    controller=controller.slice(0,pos)+value+controller.slice(pos+before.length);
  }
  replaceOne("SPEC_PIN = "+JSON.stringify(H.pin(B["bundle/runtime-spec.json"])),
             "SPEC_PIN = "+JSON.stringify(H.pin(after["bundle/runtime-spec.json"])),"exact runtime specification");
  replaceOne('result.get("count") == 12',
             'result.get("count") == (SPEC["post14d_case_count"] if name == "post14d" else SPEC["wrapper_case_count"])',"selected per-suite actual count");
  replaceOne('"TWELVE_ACTUAL_OWNED_CASES"','"EXACT_SELECTED_ACTUAL_OWNED_CASES"',"truthful suite refusal label");
  wholePair("bundle/integration_controller.py",B["bundle/integration_controller.py"],controller);
  pairs[pairs.length-1].spans=controllerSpans;
  const control=JSON.parse(B["controller/Root-controls.template.json"]);
  control.specification=H.pin(after["bundle/runtime-spec.json"]);
  for(const name of ["integrate_post14d.py","test_integrate_post14d.py","runtime-spec.json","integration_controller.py"])
    control.bundle_files[name]=H.pin(after["bundle/"+name]);
  control.post14d_source_adoption=adoptionPin;
  control.qualification+=" The current helper adds only bounded failure diagnostics. The known original failure remains Refusal at exact-later-composition; its precise refused invariant is unknown. All thirteen current helper cases and twelve controller cases require fresh execution.";
  wholePair("controller/Root-controls.template.json",B["controller/Root-controls.template.json"],encode(control));
  const rendered=new Function(B["controller/render.js"])()(H,B["controller/bootstrap.py"],after["controller/Root-controls.template.json"],B["controller/upload_guard.py"]);
  need(rendered.run_lengths.every(n=>n<=21000)&&rendered.current_authority===null,"INERT_BOUNDED_RENDER");
  wholePair("controller/workflow.yml",B["controller/workflow.yml"],rendered.workflow);
  const unchangedBundle=Object.keys(baseline.bundle_files).filter(name=>!Object.hasOwn(after,"bundle/"+name));
  for(const name of unchangedBundle)need(eq(control.bundle_files[name],baseline.bundle_files[name]),"LITERAL_BUNDLE:"+name);
  const changedKeys=Object.keys(after);
  return {schema:"p196.post14d.runtime-diagnostic-successor.build.v1",
    afterimages:after,identities:Object.fromEntries(changedKeys.map(k=>[k,H.pin(after[k])])),
    pairs,rendered,
    unchanged_bundle_files:unchangedBundle,
    unchanged_controller_support:["controller/bootstrap.py","controller/render.js","controller/upload_guard.py","bundle/test_integration_controller.py"],
    helper_method_count:13,controller_method_count:12,upload_guard_method_count:6,
    actual_Python:null,actual_integration:null,actual_native:null,authority:null};
};