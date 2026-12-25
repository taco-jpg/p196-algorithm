function verifyBoundSeventhQ9Preparation(input,hash) {
  const checks=[];
  const check=(name,passed,details=null)=>{
    checks.push({name,passed:!!passed,details});
    if(!passed)throw Object.assign(new Error(name),{checks});
  };
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
  const equal=(a,b)=>same(canonical(a),canonical(b));
  function reconstruct(oldText,newText,patches,label) {
    let s=oldText;
    for(const [i,p] of patches.entries()){
      check(label+" forward old segment "+i,s.slice(p.offset,p.offset+p.old.length)===p.old);
      s=s.slice(0,p.offset)+p.new+s.slice(p.offset+p.old.length);
    }
    check(label+" complete forward equality",s===newText);
    for(const [i,p] of [...patches].reverse().entries()){
      check(label+" inverse new segment "+i,s.slice(p.offset,p.offset+p.new.length)===p.new);
      s=s.slice(0,p.offset)+p.old+s.slice(p.offset+p.new.length);
    }
    check(label+" complete inverse equality",s===oldText);
  }
  reconstruct(input.baseline.controller,input.controller,input.controller_patches,"controller");
  reconstruct(input.baseline.workflow,input.workflow,input.workflow_patches,"workflow");
  function blocks(text) {
    const lines=text.split("\n"),out={};
    let owner="";
    for(let i=0;i<lines.length;i++){
      if(/^class /.test(lines[i]))owner=lines[i].match(/^class (\w+)/)[1];
      const match=lines[i].match(/^(\s*)def (\w+)\(/);if(!match)continue;
      const indent=match[1].length;
      if(indent!==0&&indent!==4)continue;
      let end=i+1;
      while(end<lines.length){
        const line=lines[end];
        if(line.trim()&&!line.trimStart().startsWith("#")&&line.length-line.trimStart().length<=indent)break;
        end++;
      }
      while(end>i+1&&!lines[end-1].trim())end--;
      out[(indent?owner+".":"")+match[2]]=lines.slice(i,end).join("\n");
    }
    return out;
  }
  const oldBlocks=blocks(input.baseline.controller),newBlocks=blocks(input.controller);
  const changed=["load_scope","preflight","additional_specs","prepare","NativeGate.__init__","NativeGate.execute"];
  const unchanged=[];
  for(const [name,body] of Object.entries(oldBlocks)){
    check("retained function "+name,typeof newBlocks[name]==="string");
    if(!changed.includes(name)){
      check("byte-identical function "+name,newBlocks[name]===body);
      unchanged.push({name,...hash(body)});
    }
  }
  check("single new boundary reader",same(Object.keys(newBlocks).filter(k=>!(k in oldBlocks)),["boundary_spec"]));
  for(const name of changed)check("documented changed function "+name,newBlocks[name]!==oldBlocks[name]);
  for(const name of ["restore_original_imports","restore_accepted_alignment","restore_additional_module","original_standalone_zip","NativeGate.stage","NativeGate.direct_dependencies","native_limits","child_limits","observed_axioms"])
    check("protected complete body "+name,newBlocks[name]===oldBlocks[name]);
  for(const token of [
    'FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]',
    'CAP=8*1024**3','BUDGET=1200',
    'CLOSURE_SHA="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a"',
    'PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"',
    'VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"',
    'ALLOWED={"propext","Classical.choice","Quot.sound"}'
  ])check("protected constant "+token,input.controller.includes(token)&&input.baseline.controller.includes(token));
  check("unchanged authentic additional input bytes",input.additional_intakes===input.baseline.additional_intakes);
  check("original five additional descriptors retained",JSON.parse(input.additional_intakes).modules.length===5);
  check("fixed new module count",input.scope.targets.length===3&&input.scope.new_module_count===3);
  check("fixed six endpoint count",input.scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===6&&input.scope.new_endpoint_count===6);
  check("ordered endpoint cardinalities",same(input.scope.targets.map(t=>t.endpoints.length),[2,3,1]));
  check("fixed nine stage count",input.scope.new_native_stage_count===9);
  check("old nine with eight genuine existing",input.scope.old_module_count===9&&input.graph.original_imports_with_completed_custody.length===8);
  check("scope module order",same(input.scope.targets.map(t=>t.module),input.graph.new_modules));
  check("scope endpoint order",same(input.scope.targets.flatMap(t=>t.endpoints),input.graph.new_endpoints));
  check("scope full old order",same(input.scope.selected_old_modules,input.graph.old_modules));
  check("source manifest exact targets",equal(input.source_manifest.targets,input.scope.targets));
  check("actual source snapshot",/^[0-9a-f]{40}$/.test(input.scope.source_commit)&&input.scope.source_commit===input.scope.source_snapshot_commit);
  check("literal source snapshot",input.controller.includes('SOURCE_PACKET_COMMIT="'+input.scope.source_commit+'"'));
  check("inactive scope",input.scope.status==="UNFROZEN");
  check("unbound root authorization",input.scope.activation_base===null&&input.scope.root_control_review===null&&input.scope.peer_control_review===null);
  check("boundary original custody remains false",input.scope.raw_boundary_acceptance_ready===false);
  check("boundary accepted observation separate",input.boundary.original_acceptance_observation.native_acceptance===true);
  for(const key of ["descriptor_binding","intake_review_schema","intake_review_status","carrier_commit","archive","intake_review","expected_native_head","expected_original_source_packet_commit"])
    check("pending actual boundary field "+key,input.boundary[key]===null);
  check("boundary accepted object fixed",input.boundary.original_acceptance_observation.object.bytes===364648&&input.boundary.original_acceptance_observation.object.sha256==="402d712d3aad4bda63c12d561de637c77b34454b4a38b80392608b2d4b3d9853");
  check("boundary not a new native target",!input.graph.new_modules.includes(input.boundary.module));
  check("accepted Forward17 and Finite1 absent",!input.graph.new_modules.some(m=>/ForwardSeventeenBound|Survivor1$/.test(m)));
  check("runtime blocks before pending boundary",newBlocks.load_scope.includes('assert scope["raw_boundary_acceptance_ready"] is True')&&newBlocks.boundary_spec.includes('slot["status"]=="BOUND_ORIGINAL_STANDALONE_MODULE_INTAKE"'));
  check("boundary exact original run",newBlocks.boundary_spec.includes('expected["run_id"]==51844442989')&&newBlocks.boundary_spec.includes('["job_id"]==160282493031'));
  check("boundary exact source and object",newBlocks.boundary_spec.includes('expected[field]==value')&&newBlocks.boundary_spec.includes('==BOUNDARY_OBJECT'));
  check("boundary authentic descriptor and intake",newBlocks.boundary_spec.includes('bound_origin(slot["descriptor_binding"])')&&newBlocks.boundary_spec.includes('bound_origin(spec["intake_review"])'));
  check("boundary zero failures required",newBlocks.boundary_spec.includes('review["checks_failed"]==0 and review["blockers"]==[]'));
  check("all original receipt validation inherited",newBlocks.restore_additional_module===oldBlocks.restore_additional_module);
  check("all six exact type maps required",newBlocks.preflight.includes('for endpoint_index,endpoint in enumerate(target["endpoints"])')&&newBlocks.preflight.includes('set(review["full_public_types"])==set(target["endpoints"])'));
  check("obsolete first assignment split removed",!newBlocks.preflight.includes('audit.index(" :=",example_begin)'));
  check("all examples counted",newBlocks.preflight.includes('len(examples)==len(target["endpoints"])'));
  check("endpoint receipt six",newBlocks["NativeGate.execute"].includes('"endpoint_count":6,"explicit_imported_types":6'));
  check("old pair receipt eighteen",newBlocks["NativeGate.execute"].includes('"old_source_object_files_unchanged":18'));
  check("strict three compiles replays audits",newBlocks["NativeGate.execute"].includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
  check("old native calls zero",input.scope.old_builds===0&&input.scope.old_replays===0&&input.graph.old_native_calls===0);
  check("canonical verifier untouched",input.scope.canonical_verifier_invoked===false);
  const seen=new Set(["Std"]);
  for(const m of input.graph.project_order){
    check("topological imports "+m,input.graph.edges[m].every(d=>seen.has(d)));
    seen.add(m);
  }
  for(let i=0;i<input.targets.length;i++){
    const x=input.targets[i],t=input.scope.targets[i],r=JSON.parse(x.review.content);
    check(t.module+" source pin",equal(hash(x.source.content),x.source.pin));
    check(t.module+" audit pin",equal(hash(x.audit.content),x.audit.pin));
    check(t.module+" review pin",equal(hash(x.review.content),x.review.pin));
    check(t.module+" actual source origin",r.reviewed_commit===t.source_origin_commit);
    check(t.module+" genuine PASS",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false);
    check(t.module+" transport same snapshot",t.source_transport_commit===t.audit_transport_commit&&t.source_transport_commit===t.review.commit);
    check(t.module+" original source exact",r.source.path===t.source_origin_path&&r.source.bytes===t.source_bytes&&r.source.sha256===t.source_sha256&&r.source.git_blob_sha1===t.source_git_blob);
    check(t.module+" original audit exact",r.audit.path===t.audit_origin_path&&r.audit.bytes===t.audit_bytes&&r.audit.sha256===t.audit_sha256&&r.audit.git_blob_sha1===t.audit_git_blob);
    check(t.module+" genuine endpoint map",same(r.endpoints,t.endpoints));
    check(t.module+" direct imports",same([...x.source.content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.source_imports));
    check(t.module+" source axiom inventory",same([...x.source.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
    check(t.module+" audit axiom inventory",same([...x.audit.content.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
    const examples=[...x.audit.content.matchAll(/^example(?=\s|\()/gm)];
    check(t.module+" example count",examples.length===t.endpoints.length);
    for(let j=0;j<t.endpoints.length;j++){
      const endpoint=t.endpoints[j],decl="theorem "+endpoint.split(".").pop()+"\n";
      check(endpoint+" single declaration",x.source.content.split(decl).length===2);
      const begin=x.source.content.indexOf(decl)+decl.length,end=x.source.content.indexOf(" := by",begin),raw=x.source.content.slice(begin,end),ty=raw.trim();
      const seg=x.audit.content.slice(examples[j].index+examples[j][0].length,j+1<examples.length?examples[j+1].index:x.audit.content.length),body=seg.match(/ :=[ \t]*(?:by[ \t]*\n|\n)/);
      check(endpoint+" outer body delimiter",!!body);
      const imported=seg.slice(0,body.index).trim();
      check(endpoint+" full source imported equality",ty===imported);
      check(endpoint+" full public review equality",r.full_public_types[endpoint].trim()===ty);
      check(endpoint+" full expanded review equality",r.full_expanded_types[endpoint].trim()===imported);
      check(endpoint+" exact descriptor type",t.public_source_types[endpoint]===decl+raw&&t.expanded_audit_types[endpoint]===imported);
      if(ty.includes("let ")){
        check(endpoint+" inner let assignment preserved",seg.indexOf(" :=")<body.index&&imported.includes(" :="));
        check(endpoint+" old first-assignment parser rejected",seg.slice(0,seg.indexOf(" :=")).trim()!==r.full_expanded_types[endpoint].trim());
      }
    }
  }
  check("exact closure SHA",hash(JSON.stringify(input.graph,null,2)+"\n").sha256===input.scope.full_closure_sha256);
  check("exact boundary slot SHA",hash(JSON.stringify(input.boundary,null,2)+"\n").sha256===input.scope.boundary_intake_sha256);
  return {schema:"p196-r140-bound-seventh-q9-author-static-checks-v1",status:"STATIC_PASS_INACTIVE_BOUNDARY_CUSTODY_PENDING",checks_passed:checks.length,checks_failed:0,checks,unchanged_function_bindings:unchanged,changed_existing_functions:changed,new_functions:["boundary_spec"],native_calls:0,lean_calls:0,official_replays:0,original_log_requests:0,original_artifact_requests:0,original_validator_invocations:0,python_execution_performed:false};
}
