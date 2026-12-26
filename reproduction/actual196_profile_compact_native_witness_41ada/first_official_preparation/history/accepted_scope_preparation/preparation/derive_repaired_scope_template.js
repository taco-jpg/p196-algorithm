function sha256Bytes(input) {
  const bytes=Array.from(input);
  if(bytes.some(n=>!Number.isInteger(n)||n<0||n>255))throw Error('Invalid byte');
  const length=bytes.length;
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(n,b)=>(n>>>b)|(n<<(32-b));
  bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
  const hi=Math.floor(length/536870912),lo=(length*8)>>>0;
  bytes.push((hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,(lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255);
  for(let off=0;off<bytes.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((bytes[off+4*i]<<24)|(bytes[off+4*i+1]<<16)|(bytes[off+4*i+2]<<8)|bytes[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const x=w[i-15],y=w[i-2],s0=ro(x,7)^ro(x,18)^(x>>>3),s1=ro(y,17)^ro(y,19)^(y>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let [a,b,c,d,e,f,g,z]=h;
    for(let i=0;i<64;i++){
      const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0;
      const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      z=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;
  }
  return {sha256:h.map(n=>n.toString(16).padStart(8,"0")).join(""),bytes:length};
}
function utf8Bytes(text){const out=[];for(const ch of text){const c=ch.codePointAt(0);if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function sha256Text(text){return sha256Bytes(utf8Bytes(text));}

function deriveRepairedNativeWitnessOfficial(V) {
  const H=sha256Text,J=x=>JSON.stringify(x,null,2)+"\n";
  const clone=x=>JSON.parse(JSON.stringify(x));
  function positions(s,n){let r=[],p=0;while((p=s.indexOf(n,p))>=0){r.push(p);p+=n.length;}return r;}
  function apply(parent,pairs,label) {
    let current=parent;const operations=[];
    for(const [from,to,count] of pairs){
      const where=positions(current,from);
      if(where.length!==count)throw Error(label+": occurrence mismatch "+from.slice(0,72));
      const prior=current;current=current.split(from).join(to);
      operations.push({from,to,count,positions_in_input:where,positions_in_output:positions(current,to),input_sha256:H(prior).sha256,output_sha256:H(current).sha256});
    }
    let inverse=current;
    for(const op of [...operations].reverse()){
      const ps=op.positions_in_output;
      if(ps.length!==op.count)throw Error(label+": ambiguous inverse");
      for(const p of [...ps].reverse()){
        if(inverse.slice(p,p+op.to.length)!==op.to)throw Error(label+": inverse position");
        inverse=inverse.slice(0,p)+op.from+inverse.slice(p+op.to.length);
      }
    }
    if(inverse!==parent)throw Error(label+": inverse mismatch");
    return {text:current,derivation:{schema:"p196-native-witness-repaired-official-literal-derivation-v1",label,parent_sha256:H(parent).sha256,parent_bytes:H(parent).bytes,target_sha256:H(current).sha256,target_bytes:H(current).bytes,operations,operation_count:operations.length,replacement_count:operations.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,subject_calls:0}};
  }
  const F=V.oldFiles,P=V.compilePlan,oldPrep=JSON.parse(F["source_preparation.json"]);
  const common=[
    [oldPrep.source_boundary_commit,V.compileCommit,1],
    ["reproduction/actual196_profile_compact_native_witness_41ada/hosted_first_compile",V.compilePrefix,1],
    [oldPrep.endpoint_plan_sha256,P.endpoint_plan_sha256,1],
    [oldPrep.source_sha256,P.source_sha256,1],
    [oldPrep.acceptance_contracts_sha256,P.acceptance_contracts_sha256,1],
    [oldPrep.execution_inputs_sha256,P.execution_inputs_sha256,1],
    ["len(original_inputs['protected_files']) == 2807","len(original_inputs['protected_files']) == 2849",1]
  ];
  const s=apply(F["source_scope.py.inc"],common,"repaired_source_scope");
  const wrapperPairs=common.map(x=>[...x]);wrapperPairs[2][2]=2;
  wrapperPairs.push(
    ["D = ROOT / 'profile_compact_native_witness/first_compile'","D = ROOT / 'profile_compact_native_witness/compile_repair_0001'",1],
    [oldPrep.inventory_sha256,P.inventory_sha256,1],
    [oldPrep.compile_harness_sha256,P.harness_sha256,1]
  );
  const w=apply(F["run_first_replay.py.template"],wrapperPairs,"repaired_wrapper_template");
  if(!w.text.includes(s.text))throw Error("scope not embedded");
  function cumulative(path,delta,field){
    const d=clone(JSON.parse(F[path]));
    if(d.target_sha256!==delta.parent_sha256)throw Error("cumulative link");
    d.operations.push(...delta.operations);d.operation_count=d.operations.length;
    d.replacement_count=d.operations.reduce((n,o)=>n+o.count,0);
    d.target_sha256=delta.target_sha256;d.target_bytes=delta.target_bytes;
    d[field]=delta.target_sha256;d.immediate_parent_commit=V.oldCommit;
    d.immediate_parent_sha256=delta.parent_sha256;d.immediate_delta_operations=delta.operation_count;
    d.immediate_delta_substitutions=delta.replacement_count;return d;
  }
  const sd=cumulative("scope_derivation.json",s.derivation,"scope_sha256");
  const wd=cumulative("wrapper_derivation.json",w.derivation,"template_sha256");
  const B=clone(JSON.parse(F["official_binding.unbound.json"]));
  B.status="UNBOUND_ACTUAL_REPAIRED_COMPILE_OBJECT_AND_CLOSURE_REQUIRED";
  B.source_sha256=P.source_sha256;B.source_bytes=P.source_bytes;
  B.source_boundary_commit=V.compileCommit;B.source_boundary_prefix=V.compilePrefix;
  B.mathematical_source_commit=V.mathCommit;
  B.source_API_review={...V.sourceReview,status:"PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API"};
  B.isolated_runtime_destination="profile_compact_native_witness/compile_repair_0001/hosted_official_runtime";
  B.original_runtime_destination="profile_compact_native_witness/compile_repair_0001/hosted_runtime";
  B.original_runtime_READY_path=B.original_runtime_destination+"/NATIVE_RUNTIME_READY.json";
  B.required_frozen_acceptance_contract={path:"profile_compact_native_witness/compile_repair_0001/official_gate/accepted_dependency_contracts.json",sha256:P.acceptance_contracts_sha256,bytes:V.contractBytes};
  B.original_compile_input_boundary={execution_inputs_sha256:P.execution_inputs_sha256,protected_paths:P.protected_paths,distinct_payloads:P.distinct_payloads,original_first_source_input_paths:2807,inherited_original_union:2788,current_additional_protection_paths:42,actual_parent_evidence_copies:18,repaired_source_review_paths:1,preserved_failed_compile_evidence_paths:23,all_must_be_preserved_in_populated_plan:true,scope_checks_every_original_descriptor:true,expected_first_compile_map_with_target_source:2850};
  B.original_first_compile_guard={path:"reference/require_actual_dependencies.py",sha256:P.dependency_guard_sha256,bytes:V.guardBytes,unchanged_from_reviewed_repaired_compile:true};
  B.original_first_compile_requirements={path:"reference/original_compile_requirements.json",sha256:P.requirements_sha256,bytes:V.requirementsBytes,required_paths:P.protected_paths,distinct_payloads:P.distinct_payloads,unchanged_from_reviewed_repaired_compile:true};
  B.first_compile_operations_peer=V.operationsPeer;
  B.prior_failed_compile={...P.original_failed_compile,attempt:1,custody_commit:"58125cb6174eff7989c158a07fda84ec364e9b08",custody_manifest_sha256:"acf47aaddcbdb84964ae7ec17bad5864ec8b12cb87edb483e44f53e4d72f8b47",original_source_bytes:4111,original_log_acquisition_count:1,original_decoder_invocation_count:1,intake_status:"CLOSED",object_created:false,official_replays:0,artifact_id:17879784514,artifact_read:false,canonical_READY:{path:"profile_compact_native_witness/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json",git_blob:"770f800a5a48e4b62b370427a0630ce15f118b8a",sha256:"ec77ca1c6fbf486941046c7fd14cbb1dc70cea4b27619a86c9c5c93e5ca1430c",bytes:4003,preserved_in_current_inputs:true}};
  const future=V.actualFields.concat(["future_full_stdout_producer","future_full_stdout_decoder","actual_full_export_budget","all_required_actual_bodies_available"]);
  for(const k of future)B[k]=null;
  B.P196="UNRESOLVED";
  const Q=clone(oldPrep);
  Q.status="SOURCE_ONLY_REPAIRED_SCOPE_PENDING_ACTUAL_STRICT_SUCCESS_AND_REVIEW";
  Q.scope_sha256=H(s.text).sha256;Q.template_sha256=H(w.text).sha256;Q.source_sha256=P.source_sha256;Q.source_bytes=P.source_bytes;
  Q.endpoint_plan_sha256=P.endpoint_plan_sha256;Q.inventory_sha256=P.inventory_sha256;
  Q.compile_harness_sha256=P.harness_sha256;Q.acceptance_contracts_sha256=P.acceptance_contracts_sha256;
  Q.execution_inputs_sha256=P.execution_inputs_sha256;Q.source_API_review_sha256=P.source_api_review_sha256;
  Q.source_boundary_commit=V.compileCommit;Q.source_boundary_prefix=V.compilePrefix;
  Q.immediate_inert_parent_commit=V.oldCommit;Q.immediate_parent_independent_review_claimed=false;
  Q.scope_edit_operations=sd.operation_count;Q.scope_literal_substitutions=sd.replacement_count;
  Q.template_edit_operations=wd.operation_count;Q.template_literal_substitutions=wd.replacement_count;
  Q.repaired_scope_delta_operations=s.derivation.operation_count;Q.repaired_scope_delta_substitutions=s.derivation.replacement_count;
  Q.repaired_template_delta_operations=w.derivation.operation_count;Q.repaired_template_delta_substitutions=w.derivation.replacement_count;
  Q.original_compile_input_paths=P.protected_paths;Q.original_compile_payloads=P.distinct_payloads;
  Q.retained_cdb9_file_identities=159;Q.retained_repaired_compile_file_identities=V.compileRows.length;
  Q.first_compile_operations_peer=V.operationsPeer;Q.source_API_review=V.sourceReview;
  Q.scope_only_no_freezer_or_workflow=true;Q.evidence_export_contract="evidence_export_contract.json";
  Q.schema_correction_history="history/first_source_scope/history/source_schema_correction_0001/finding.json";
  const C=clone(JSON.parse(F["consumer_JSON_contract.json"]));
  C.first_compile_inputs.sha256=P.execution_inputs_sha256;C.first_compile_inputs.count=P.protected_paths;
  C.future_required_actuals=future;
  C.current_repaired_compile_json_schemas={execution_inputs:P.schema.replace("hosted-first-compile-plan","execution-inputs"),source_review_status:"PASS_PROFILE_COMPACT_NATIVE_WITNESS_REPAIRED_SOURCE_API",operations_review_status:"PASS_PROFILE_COMPACT_NATIVE_WITNESS_HOSTED_COMPILE_REPAIR_PACKET"};
  const R={schema:"p196-native-witness-retained-repaired-compile-packet-v1",commit:V.compileCommit,prefix:V.compilePrefix,manifest_sha256:V.compileManifestSha,files:V.compileRows,source_only:true,subject_calls:0};
  const lineage={schema:"p196-native-witness-repaired-official-scope-lineage-v1",accepted_recipe_commit:Q.parent_scope_commit,accepted_recipe_review_sha256:Q.parent_scope_review_sha256,immediate_inert_scope_commit:V.oldCommit,repaired_source_commit:V.mathCommit,repaired_source_review:V.sourceReview,repaired_compile_commit:V.compileCommit,repaired_compile_review:V.operationsPeer,original_failed_compile:B.prior_failed_compile,actual_repaired_compile_acceptance:null,actual_official_acceptance:null,execution_authorized:false,proof_calls:0};
  const files={
    "source_scope.py.inc":s.text,"run_first_replay.py.template":w.text,
    "scope_derivation.json":J(sd),"wrapper_derivation.json":J(wd),
    "repaired_scope_derivation.json":J(s.derivation),"repaired_wrapper_derivation.json":J(w.derivation),
    "official_binding.unbound.json":J(B),"source_preparation.json":J(Q),
    "consumer_JSON_contract.json":J(C),"retained_compile_packet.json":J(R),
    "reference/current_compile_source_manifest.descriptor.json":J(V.compileManifestDescriptor),
    "preparation/lineage.json":J(lineage)
  };
  return {files,scope:s.text,template:w.text,scope_delta:s.derivation,wrapper_delta:w.derivation,scope_derivation:sd,wrapper_derivation:wd,binding:B,preparation:Q,consumer:C,subject_calls:0};
}
