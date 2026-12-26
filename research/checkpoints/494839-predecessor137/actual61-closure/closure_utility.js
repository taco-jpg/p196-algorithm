function constructActual61Closure(inputs, H) {
  const {basis,fixed,combined,old92,extra,extraImports,b31Index,extraApi,namespacePeer,actuals}=inputs;
  const checks=[]; const check=(id,p,e)=>{checks.push({id,pass:!!p,evidence:e});if(!p)throw Error(id);};
  const stable=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(stable):Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]))):v;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const graph={};
  for(const [label,record] of Object.entries({basis,fixed,combined,old92,extra,extraImports,b31Index,extraApi,namespacePeer})){
    check("input_pin:"+label,eq(H.pin(record.text),record.pin),record.pin);
  }
  for(const [label,record] of Object.entries({basis,fixed,combined,extraImports})){
    for(const [m,ds] of Object.entries(record.json.imports)){
      if(graph[m])check("shared_imports:"+label+":"+m,eq([...graph[m]].sort(),[...ds].sort()),m);
      graph[m]=ds;
    }
  }
  const subjects=[];
  for(const r of combined.json.subjects.filter(x=>x.cohort==="B31"&&!x.module.endsWith(".Terminal22N12ThirteenParameters"))){
    const pin=b31Index.json.files.find(x=>x.module===r.module);
    check("b31_exact_index:"+r.module,!!pin&&r.source.git_blob===pin.git_blob&&r.source.bytes===pin.bytes&&r.source.sha256===pin.sha256,r.source);
    subjects.push({family:"B31_finite",module:r.module,source:r.source,imports:r.imports,prior_status:r.prior_status,axiom_commands:r.axiom_commands,stored_source:r.stored_source,unchanged_original_source_record:r,origin:combined.pin});
  }
  for(const r of old92.json.files){
    graph[r.module]=r.imports;
    const commands=r.axiom_commands.map(s=>s.replace(/^#print axioms /,"")).map(s=>s.includes(".")?s:old92.json.namespace+"."+s);
    subjects.push({family:"old92_finite",module:r.module,source:r.pin,imports:r.imports,prior_status:r.prior_status,axiom_commands:commands,stored_source:r.path,unchanged_original_source_record:r,origin:old92.pin});
  }
  for(const r of extra.json.source_modules){
    graph[r.module]=r.imports;
    const commands=extraApi.json.print_inventory.filter(p=>p.module===r.module).map(p=>p.qualified);
    subjects.push({family:"ExtraTwelve_finite",module:r.module,source:{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256},imports:r.imports,prior_status:r.prior_status,axiom_commands:commands,stored_source:r.path,unchanged_original_source_record:r,origin:extra.pin});
  }
  for(const [label,r] of Object.entries(actuals)){
    check("actual_full_pin:"+label,eq(H.pin(r.text),r.pin),r.pin);
    const namespace=r.text.match(/^namespace (.+)$/m)[1],module="P196."+namespace;
    const imports=Array.from(r.text.matchAll(/^import (.+)$/gm),m=>m[1]);
    if(graph[module])check("actual_import_projection:"+module,eq(graph[module],imports),imports);
    graph[module]=imports;
    subjects.push({family:"actual_adapters",module,source:r.pin,imports,prior_status:"NOT_INVOKED",axiom_commands:Array.from(r.text.matchAll(/^#print axioms (.+)$/gm),m=>m[1].includes(".")?m[1]:namespace+"."+m[1]),stored_source:"source/"+module.replaceAll(".","/")+".lean.txt",complete_current_source_readback:true});
  }
  const subjectMap=new Map(subjects.map(s=>[s.module,s]));
  const originalMap=new Map([...basis.json.foundation_bundle.selected,...basis.json.original_objects].map(s=>[s.module,s]));
  const fixedMap=new Map(fixed.json.subjects.map(s=>[s.module,s]));
  const phase27=basis.json.subjects.find(s=>s.module==="P196.W20ScalarT240.Terminal20TwelvePhase27Guard");
  const target="P196.W20ScalarT240.Terminal22ThirteenSixtyOne",seen=new Set(),active=new Set(),order=[],external=new Set();
  function visit(m){
    if(seen.has(m))return;check("acyclic:"+m,!active.has(m),m);active.add(m);
    if(!graph[m]){check("declared_external:"+m,fixed.json.external.includes(m),m);external.add(m);}
    else{for(const p of graph[m])visit(p);order.push(m);}
    active.delete(m);seen.add(m);
  }
  visit(target);
  const newOrder=order.filter(m=>subjectMap.has(m)),usedFixed=order.filter(m=>fixedMap.has(m)),originalNames=order.filter(m=>originalMap.has(m));
  const usedPhase27=order.filter(m=>m===phase27.module);
  const unclassified=order.filter(m=>!subjectMap.has(m)&&!fixedMap.has(m)&&!originalMap.has(m)&&m!==phase27.module);
  const A31=combined.json.subjects.filter(s=>s.cohort==="A31");
  check("all_132_subjects_reachable",subjects.length===132&&newOrder.length===132&&subjectMap.size===132,subjects.length);
  check("all_31_A31_omitted",A31.length===31&&A31.every(s=>!seen.has(s.module)),A31.map(s=>s.module));
  check("exact_374_repository_cone",order.length===374&&unclassified.length===0,{modules:order.length,unclassified});
  check("fixed103_unchanged_and_only102_used",fixed.json.subjects.length===103&&usedFixed.length===102&&fixed.json.subjects.filter(s=>!seen.has(s.module))[0].module==="P196.W20ScalarT240.ActualPrefixLateForward",usedFixed.length);
  check("phase27_external_to_new_scope",usedPhase27.length===1&&!subjectMap.has(phase27.module),phase27.source);
  check("139_existing_originals",originalNames.length===139,originalNames.length);
  check("85_printed_declarations",newOrder.reduce((n,m)=>n+subjectMap.get(m).axiom_commands.length,0)===85,85);
  const prints=newOrder.flatMap(m=>subjectMap.get(m).axiom_commands);
  check("unique_fully_qualified_prints",new Set(prints).size===85&&prints.every(x=>/^W20ScalarT240\.[A-Za-z0-9_.]+$/.test(x)),prints);
  const pendingSourceNames=new Set([...usedFixed,...usedPhase27]);
  for(const s of subjects){
    check("subject_not_invoked:"+s.module,s.prior_status==="NOT_INVOKED",s.prior_status);
    check("source_pin_shape:"+s.module,/^[0-9a-f]{40}$/.test(s.source.git_blob)&&/^[0-9a-f]{64}$/.test(s.source.sha256)&&Number.isSafeInteger(s.source.bytes),s.source);
    check("dependency_order:"+s.module,s.imports.every(d=>!subjectMap.has(d)||newOrder.indexOf(d)<newOrder.indexOf(s.module)),s.imports);
  }
  const qualificationCounts={};for(const m of originalNames){const r=originalMap.get(m);qualificationCounts[r.qualification]=(qualificationCounts[r.qualification]??0)+1;}
  const foundationSelected=basis.json.foundation_bundle.selected.filter(s=>seen.has(s.module));
  const otherOriginals=basis.json.original_objects.filter(s=>seen.has(s.module));
  check("foundation100_other39",foundationSelected.length===100&&otherOriginals.length===39,[foundationSelected.length,otherOriginals.length]);
  const endpoint=actuals.Actual61.text.slice(actuals.Actual61.text.indexOf("theorem caps_phase20_low_twelve_thirteen_sixty_one_parameters"),actuals.Actual61.text.indexOf(" := by",actuals.Actual61.text.indexOf("theorem caps_phase20_low_twelve_thirteen_sixty_one_parameters")));
  check("explicit_h36_and_width12_preserved",endpoint.includes("(hw12 : 12≤width)")&&endpoint.includes("(h36 : (rows.getD (b+36) []).getD 4 0=13)"),H.pin(endpoint));
  const historicalB31=combined.json.subjects.find(s=>s.module==="P196.W20ScalarT240.Terminal22N12ThirteenParameters");
  check("current_b31_namespace_peer",namespacePeer.json.current_sources.some(p=>p.git_blob===actuals.B31.pin.git_blob),namespacePeer.pin);
  const inventory={
    schema:"p196-thirteen-actual61-minimal-remaining-source-import-closure-v1",
    status:"SOURCE_METADATA_ONLY_NOT_INVOKED_NO_CONTROLLER_OR_ACTIVATION",
    target:{module:target,source:actuals.Actual61.pin,public_endpoint:"W20ScalarT240.Terminal22ThirteenSixtyOne.caps_phase20_low_twelve_thirteen_sixty_one_parameters",complete_type:endpoint},
    counts:{remaining_sources:132,remaining_axiom_commands:85,full_repository_closure:374,external_modules:external.size,required_fixed103_sources:102,required_native218_phase27_sources:1,existing_originals:139,foundation_originals:100,other_originals:39},
    groups:{B31_finite:30,old92_finite:48,ExtraTwelve_finite:47,actual_adapters:7},
    subjects:newOrder.map(m=>subjectMap.get(m)),
    build_order:newOrder,
    imports:Object.fromEntries(order.map(m=>[m,graph[m]])),
    full_repository_order:order,external:[...external],
    pending_dependency_cohorts:{
      fixed103:{unchanged_source_inventory:fixed.pin,unchanged_cohort_size:103,required_sources:usedFixed.map(m=>fixedMap.get(m)),unused_for_this_endpoint:["P196.W20ScalarT240.ActualPrefixLateForward"],outcome:"NOT_OBSERVED_BY_THIS_ANALYSIS_NO_OBJECT_OR_SUCCESS_INFERRED",repeat_invocations_requested:false},
      native218_phase27:{basis:basis.pin,unchanged_subject_record:phase27,outcome:"NOT_OBSERVED_BY_THIS_ANALYSIS_NO_OBJECT_OR_SUCCESS_INFERRED",repeat_invocations_requested:false}
    },
    original_restoration_basis:basis.pin,
    original_records:originalNames.map(m=>originalMap.get(m)),
    foundation_projection:{...basis.json.foundation_bundle,selected:foundationSelected},
    other_original_records:otherOriginals,
    original_qualification_counts:qualificationCounts,
    source_origins:{B31_inventory:combined.pin,B31_finite_index:b31Index.pin,old92_index:old92.pin,ExtraTwelve_index:extra.pin,ExtraTwelve_API:extraApi.pin},
    historical_actual_B31_record:historicalB31,
    current_B31_namespace_peer:namespacePeer.pin,
    A31_excluded_source_records:A31,
    mathematical_scope:"The endpoint keeps the original width>=12 and phase36 fifth=13 premises. It imports the B31 parameter restriction directly and does not need the A31 phase31-to36 split. This is the minimal reachable set for the unchanged current module graph; it does not claim global proof-minimality.",
    arithmetic_outside_scope:{module:"P196.W20ScalarT240.Terminal21IncomingTwoColumnArithmetic",source_git_blob:"fc62dd9d1193453f4311249b62f03ebe32123223",status:"NOT_INVOKED",new_actual_bridge_git_blob:"0a3d2235fa56652fe8a2a02fc94c1c1f03c0de51",included:false},
    execution:{Lean:0,model:0,fixture:0,original_payload:0,controller:0,ref_action:0}
  };
  return {inventory,validation:{schema:"p196-actual61-source-closure-static-validation-v1",status:"PASS_METADATA_ONLY",checks,check_count:checks.length,counts:inventory.counts,qualification_counts:qualificationCounts,no_missing_imports:true,all_new_subjects_reachable:true,all_A31_absent:true,execution:inventory.execution}};
}
