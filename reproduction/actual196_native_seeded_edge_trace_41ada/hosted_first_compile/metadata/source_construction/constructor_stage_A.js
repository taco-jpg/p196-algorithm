function(F,H,I,sourceInventory,pendingActual) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const C={repository:"taco-jpg/p196-algorithm",root:"/workspace/scratch/41adaf5a294f",
    module:"P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace",
    name:"NativeSeededEdgeTrace",namespace:"Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace",
    runtime:"native_seeded_edge_trace/first_compile",
    prefix:"reproduction/actual196_native_seeded_edge_trace_41ada/hosted_first_compile",
    branch:"research/41ada-native-seeded-edge-trace-first-compile",
    workflow:".github/workflows/research-41ada-native-seeded-edge-trace-first-compile.yml",
    source_commit:"c34bed072b7ef066408dfd9c076ca58bceb837ec",
    source_prefix:"reproduction/actual196_native_seeded_edge_trace_41ada/source_0002_import_identity",
    Root_API_commit:"8a2d965f5b330105c2efcf50c94119bd28e51676",
    Root_API_tree:"5fa1b54fd1f9d20950969f02ca2155de81d672be",
    peer_commit:"c4ba23bc1a4bf6a23a38262e3d77291e146b80f0",
    union_commit:"0825710d6f88abb702a7d57950a82130c3e104f1",
    constructor_FULL_commit:"cc512e03429ff8115ff923e3128152013d2e9ecf",
    donor_commit:"fd67cd7b0e969c796da191bd3095a8bd0e65d865",
    donor_tree:"e955fc04687a341b811f0528d3ba8448666ffb8f",
    donor_owned_tree:"da92d4138577e424732fe1114910ddd064b7e44f",
    donor_prefix:"reproduction/actual196_native_finite_trace_label_agreement_41ada/hosted_first_compile"};
  C.direct=clone(I.Root_API.data.direct_imports);
  C.endpoints=clone(I.Root_API.data.endpoints);
  const S={schema:"p196-seeded-edge-trace-v8-source-construction-state-v1",constants:C,
    mapping:clone(F.mapping),baseline_mapping:clone(F.mapping),bodies:{},
    known_git_blobs:[...new Set(Object.values(F.mapping).map(x=>x.git_blob))],
    changes:[],derivations:[],checks:[],failures:[],input_pins:{},
    donor_counts:clone(F.counts),source_inputs:clone(sourceInventory.files),
    pending_FiniteTrace_actual:clone(pendingActual),FiniteTrace_FULL:null,
    preparation_complete:false,source_only:true,execution_authorized:false,
    current_source_invocations:0,compiler_calls:0,proof_calls:0,original_calls:0,
    decoder_invocations:0,old_validator_invocations:0,old_checks_replayed:0,
    activation_calls:0,ref_mutations:0,P196:"UNRESOLVED",completed_stages:[]};
  const known=new Set(S.known_git_blobs);
  const need=(v,m)=>{if(!v)throw Error(m);};
  const check=(id,ok,evidence)=>{const r={id,pass:!!ok,evidence};S.checks.push(r);need(ok,id);};
  const archive=(path,newPin)=>{
    const old=S.mapping[path];
    if(old&&old.git_blob!==newPin.git_blob){
      const dst="history/accepted_finite_trace_operations/"+path;
      need(!S.mapping[dst]||S.mapping[dst].git_blob===old.git_blob,"History collision");
      S.mapping[dst]={...old,path:dst};
    }
  };
  const alias=(path,pin)=>{
    const row={path,mode:"100644",bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob};
    archive(path,row);const before=S.mapping[path];S.mapping[path]=row;
    if(!before||before.git_blob!==row.git_blob)S.changes.push({path,before:before||null,after:row});
    known.add(pin.git_blob);return row;
  };
  const put=(path,raw)=>{
    const pin=H.pin(raw);archive(path,pin);
    const before=S.mapping[path];const row={path,mode:"100644",...pin};
    S.mapping[path]=row;S.bodies[pin.git_blob]=raw;
    if(!before||before.git_blob!==row.git_blob)S.changes.push({path,before:before||null,after:row});
    return row;
  };
  const json=(path,value)=>put(path,JSON.stringify(value,null,2)+"\n");
  for(const [name,item] of Object.entries(I)){S.input_pins[name]=clone(item.pin);known.add(item.pin.git_blob);S.bodies[item.pin.git_blob]=item.raw;}
  for(const row of sourceInventory.files)alias("reference/current_source/"+row.path,row);
  alias("compile_source/NativeSeededEdgeTrace.lean.txt",I.source.pin);
  alias("compile_source/independent_source_API_review.json",I.source_API_peer.pin);
  alias("reference/current_Root_source_API_adoption.json",I.Root_API.pin);
  alias("reference/constructor_full_acceptance.json",I.constructor_FULL.pin);
  alias("reference/constructor_official_plan.json",I.constructor_official_plan.pin);
  alias("reference/dependency_union.json",I.dependency_union.pin);
  alias("reference/imports/Seed196Constructor.lean.txt",I.constructor_source.pin);
  const constructorRow=clone(I.dependency_union.data.accepted_modules.find(x=>x.module===C.direct[0]));
  need(constructorRow,"Constructor union row");
  constructorRow.direct_p196_imports=["P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"];
  S.constructor_row=constructorRow;
  alias("reference/imports/Seed196Constructor.olean",{bytes:constructorRow.object_bytes,sha256:constructorRow.object_sha256,git_blob:constructorRow.object_git_blob});
  alias("reference/imports/NativeFiniteTraceLabelAgreement.lean.txt",F.source_pin);
  for(const [path,pin] of Object.entries(I.source_API_peer.data.artifacts))
    alias("reference/current_source_API_peer/"+path,pin);
  S.donor_descriptors={};
  for(const [key,path] of Object.entries({plan:"plan.json",inventory:"compile_source/harness/import_inventory.json",
    requirements:"requirements.json",checkout_index:"checkout_payload_index.json",source_manifest:"source_manifest.json"})){
    const dst="reference/accepted_finite_trace_metadata/"+key+".json";
    S.donor_descriptors[key]=alias(dst,F.mapping[path]);
  }
  const endpointPlan={schema:"p196-native-seeded-edge-trace-endpoint-plan-v1",
    status:"UNCOMPILED_SOURCE_ONLY",module:C.module,namespace:C.namespace,
    endpoint_count:2,endpoints:C.endpoints.map(q=>{
      const name=q.slice(q.lastIndexOf(".")+1);
      const marker="theorem "+name+" ";
      const start=I.source.raw.indexOf(marker),end=I.source.raw.indexOf(" := by",start);
      need(start>=0&&end>start,"Exact endpoint statement");
      return {name,qualified_name:q,full_statement:I.source.raw.slice(start,end),compiled:false,official_audited:false};
    }),expected_axioms_policy:["propext","Classical.choice","Quot.sound"],
    actual_axioms:null,actual_object:null,actual_compile_receipt:null,actual_official_receipt:null,
    source:clone(I.source.pin),execution_authorized:false};
  S.endpoint_pin=json("compile_source/harness/endpoint_plan.json",endpointPlan);
  S.source_pin=clone(I.source.pin);S.api_pin=clone(I.source_API_peer.pin);S.Root_API_pin=clone(I.Root_API.pin);
  S.naming_pairs=[
    ["native_finite_trace_label_agreement","native_seeded_edge_trace"],
    ["native-finite-trace-label-agreement","native-seeded-edge-trace"],
    ["native-finite-trace-label","native-seeded-edge-trace"],
    ["NativeFiniteTraceLabelAgreement","NativeSeededEdgeTrace"],
    ["NATIVE_FINITE_TRACE_LABEL_AGREEMENT","NATIVE_SEEDED_EDGE_TRACE"],
    ["NATIVE_FINITE_TRACE_LABEL","NATIVE_SEEDED_EDGE_TRACE"],
    ["finite_trace_label","seeded_edge_trace"],
    ["finite-trace-label","seeded-edge-trace"],
    ["FINITE_TRACE_LABEL","SEEDED_EDGE_TRACE"],
    ["checked_trace_label_agreement","checked_constructor_labels"],
    ["checked_labeled_cache_trace","checked_seeded_edge_trace"]
  ];
  const derive=(path,pairs)=>{
    const old=F.mapping[path],raw=F.bodies[old.git_blob];need(typeof raw==="string","Retained donor source");
    let out=raw;const ops=[];
    for(const[from,to]of pairs){if(from===to||!out.includes(from))continue;
      const count=out.split(from).length-1,before=H.pin(out);
      out=out.split(from).join(to);ops.push({from,to,count,before,after:H.pin(out)});
    }
    const pin=put(path,out);let reversed=out;
    for(const op of [...ops].reverse()){need(reversed.split(op.to).length-1===op.count,"Exact inverse count");reversed=reversed.split(op.to).join(op.from);}
    check("new_program_inverse_"+path,reversed===raw,{old,new:pin,operations:ops.length});
    const dp="derivations/seeded_edge_trace/"+path.replaceAll("/","__")+".json";
    json(dp,{schema:"p196-exact-forward-inverse-source-text-derivation-v1",path,donor_commit:C.donor_commit,
      before:old,after:pin,operations:ops,forward_exact:true,inverse_exact:true,subject_execution:0});
    S.derivations.push({path,old,new:pin,operations:ops.length,derivation:dp});return pin;
  };
  for(const path of ["print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","workflow.yml.draft"])
    derive(path,S.naming_pairs);
  S.parent_inventory_pin=json("parent_source_inventory.json",{schema:"p196-native-seeded-edge-trace-parent-source-inventory-v1",
    commit:C.source_commit,prefix:C.source_prefix,files:clone(S.source_inputs).sort((a,b)=>a.path.localeCompare(b.path)),
    source_only:true,source_invocations:0});
  check("new_source_contract_and_Root_peer_binding",
    I.Root_API.data.source_commit===C.source_commit&&I.Root_API.data.module===C.module&&
    JSON.stringify(I.Root_API.data.source)===JSON.stringify(I.source.pin)&&
    I.Root_API.data.independent_review_commit===C.peer_commit&&
    I.Root_API.data.independent_review.sha256===I.source_API_peer.pin.sha256&&
    I.source_API_peer.data.status==="PASS_NATIVE_SEEDED_EDGE_TRACE_SOURCE_API_REVIEW"&&
    I.source_API_peer.data.current_passes===172&&I.source_API_peer.data.current_failures===0&&
    I.Root_API.data.Root_consumer_passes===19,
    {source:I.source.pin,Root_API:I.Root_API.pin,peer:I.source_API_peer.pin,adopted_without_replay:172});
  check("new_exact_direct_import_order",
    JSON.stringify(I.source.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()))===JSON.stringify(C.direct),
    {direct_imports:C.direct,prospective_imports:40,prospective_closure:41});
  S.known_git_blobs=[...known];S.completed_stages.push("A_CURRENT_EXACT_SOURCE_AND_STATIC_PROGRAM_DERIVATION");
  return S;
}
