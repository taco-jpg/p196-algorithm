
function metadataDelta(beforeBody,afterBody){
  const before=JSON.parse(beforeBody),after=JSON.parse(afterBody),ops=[],beforeOrders=[],afterOrders=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const isObj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
  function walk(a,b,p){
    if(same(a,b))return;
    if(isObj(a)&&isObj(b)){
      const ak=Object.keys(a),bk=Object.keys(b);
      if(!same(ak,bk)){beforeOrders.push({path:p,keys:ak});afterOrders.push({path:p,keys:bk});}
      for(const k of ak){
        if(!Object.prototype.hasOwnProperty.call(b,k))ops.push({path:p.concat(k),before_exists:true,before:a[k],after_exists:false});
        else walk(a[k],b[k],p.concat(k));
      }
      for(const k of bk)if(!Object.prototype.hasOwnProperty.call(a,k))ops.push({path:p.concat(k),before_exists:false,after_exists:true,after:b[k]});
    }else if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length){
      for(let i=0;i<a.length;i++)walk(a[i],b[i],p.concat(i));
    }else ops.push({path:p,before_exists:true,before:a,after_exists:true,after:b});
  }
  walk(before,after,[]);
  return {operations:ops,before_key_orders:beforeOrders,after_key_orders:afterOrders};
}
function applyMetadataDelta(body,delta,direction){
  let value=JSON.parse(body);
  const inverse=direction==="inverse",from=inverse?"after":"before",to=inverse?"before":"after";
  const ops=inverse?[...delta.operations].reverse():delta.operations;
  for(const op of ops){
    const path=op.path;
    if(path.length===0){
      if(JSON.stringify(value)!==JSON.stringify(op[from]))throw Error("Whole JSON preimage mismatch");
      value=JSON.parse(JSON.stringify(op[to]));continue;
    }
    let parent=value;for(const key of path.slice(0,-1))parent=parent[key];
    const key=path[path.length-1],exists=Object.prototype.hasOwnProperty.call(parent,key);
    if(exists!==op[from+"_exists"]||exists&&JSON.stringify(parent[key])!==JSON.stringify(op[from]))throw Error("Metadata preimage mismatch "+JSON.stringify(path));
    if(op[to+"_exists"])parent[key]=JSON.parse(JSON.stringify(op[to]));else delete parent[key];
  }
  const orders=inverse?delta.before_key_orders:delta.after_key_orders;
  for(const entry of [...orders].sort((a,b)=>b.path.length-a.path.length)){
    let old=value;for(const key of entry.path)old=old[key];
    if(JSON.stringify([...Object.keys(old)].sort())!==JSON.stringify([...entry.keys].sort()))throw Error("Metadata key set mismatch");
    const ordered={};for(const key of entry.keys)ordered[key]=old[key];
    if(entry.path.length===0)value=ordered;else{
      let parent=value;for(const key of entry.path.slice(0,-1))parent=parent[key];parent[entry.path[entry.path.length-1]]=ordered;
    }
  }
  return JSON.stringify(value,null,2)+"\n";
}
function applyTextChanges(body,edits,inverse){
  for(const e of inverse?[...edits].reverse():edits){
    const a=inverse?e.after:e.before,b=inverse?e.before:e.after;
    if(body.split(a).length!==2)throw Error("Nonunique exact span");
    body=body.replace(a,b);
  }
  return body;
}


function checkLower8Controls(I,B,D,H){
  const checks=[];
  function ok(name,value){checks.push({name,pass:!!value});if(!value)throw Error("Current control check: "+name);}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const own=B.own,newRunner=own["HOSTED_RUNNER.py"].body,newWorkflow=own["WORKFLOW.yml"].body,t=B.template,s=B.target;
  ok("Exact repaired source remains829b",H.fingerprint(I.source.body).git_blob_sha1==="829b00c71443496b34d49cfbbabc293350580bf4");
  ok("Actual baseline runner remainsff405",H.fingerprint(I.runner.body).git_blob_sha1==="ff405a57393a609cb97607c668898be80b6db9b3");
  ok("Actual baseline workflow remainsd5d5",H.fingerprint(I.workflow.body).git_blob_sha1==="d5d5a4ac14b9a60f6a3cd9a64ebe54e8b1d0af54");
  ok("One exact runner TARGETS edit",D.runner.edits.length===1);
  ok("Runner whole forward",applyTextChanges(I.runner.body,D.runner.edits,false)===newRunner);
  ok("Runner whole inverse",applyTextChanges(newRunner,D.runner.edits,true)===I.runner.body);
  ok("Four exact contextual workflow edits",D.workflow.edits.length===4);
  ok("Workflow whole forward",applyTextChanges(I.workflow.body,D.workflow.edits,false)===newWorkflow);
  ok("Workflow whole inverse",applyTextChanges(newWorkflow,D.workflow.edits,true)===I.workflow.body);
  for(const [name,rec] of Object.entries(own))ok("Current whole pin "+name,same(H.fingerprint(rec.body),rec.pin));
  for(const name of ["ACTIVATION.TEMPLATE.json","PROVIDER_CLOSURE.json","INSTALLATION.json"]){
    const pre=I.metadataPreimages[name],change=D.metadata[name];
    ok(name+" complete forward",applyMetadataDelta(pre.body,change,"forward")===own[name].body);
    ok(name+" complete inverse",applyMetadataDelta(own[name].body,change,"inverse")===pre.body);
  }
  const unchanged=Object.keys(I.targets[0]).filter(k=>!D.target_changed_fields.includes(k));
  ok("Complete unchanged TARGETS fields",unchanged.every(k=>same(s[k],I.targets[0][k])));
  ok("Complete declared TARGETS changed field set",same(Object.keys(I.targets[0]).filter(k=>!same(s[k],I.targets[0][k])),D.target_changed_fields));
  ok("One target and exact original module",t.target_order.length===1&&t.target_order[0]===s.module&&s.module===I.targets[0].module&&t.maximum_new_targets===1);
  ok("Exact current source bytes/SHA/Git binding",same(s.source_pin,[I.source.pin.bytes,I.source.pin.sha256])&&s.source_git_sha1===I.source.pin.git_blob_sha1);
  ok("Exact9 source commands",same(s.source_commands,I.marker.json.source_commands)&&s.source_commands.length===9);
  ok("Original four source and four audit query expectations",same(s.source_queries,I.targets[0].source_queries)&&same(s.audit_queries,I.targets[0].audit_queries)&&s.source_queries.length===4&&s.audit_queries.length===4);
  ok("Audit pin/imports/commands/literals unchanged",same(s.audit_pin,I.targets[0].audit_pin)&&s.audit_git_sha1===I.targets[0].audit_git_sha1&&same(s.audit_commands,I.targets[0].audit_commands)&&same(s.audit_imports,I.targets[0].audit_imports)&&s.literal_declarations===2);
  ok("Source imports/public/predicate counts unchanged",same(s.source_imports,I.targets[0].source_imports)&&s.public_theorem_declarations===2&&s.predicate_declarations===10);
  ok("Current genuine source peer bound, old peer not operative",s.source_review_blob===I.peer.pin.git_blob_sha1&&s.source_review_blob!==I.targets[0].source_review_blob&&same(t.current_source_authority.source_peer,I.peer.pin));
  ok("Genuine repair peer directly binds source/audit",same(I.peer.json.source,I.source.pin)&&same(I.peer.json.full_literal_audit,t.current_source_authority.audit)&&I.peer.json.status==="PASS_CURRENT_SOURCE_REVIEW_NATIVE_PENDING"&&I.peer.json.reviewer.candidate_authorship===false);
  ok("Current peer and source immutable publication joins",s.source_origin_publication===I.sourcePublication&&s.source_review_publication===I.sourcePublication&&s.source_review_origin.commit===I.sourcePublication&&s.source_origin.commit===I.sourcePublication);
  ok("Source origin and peer paths complete",s.source_origin.path===I.sourceRoot+"/source/"+s.module+".lean.txt"&&s.source_review_path===I.sourceRoot+"/CURRENT_SOURCE_REVIEW.json");
  ok("Original audit immutable origin retained",same(s.audit_origin,I.targets[0].audit_origin)&&same(t.current_source_authority.audit_origin,I.template.json.current_source_authority.audit_origin));
  ok("Disabled enabled/status/current owner",t.enabled===false&&t.status==="DISABLED_GENUINE_CURRENT_CONTROL_REVIEW_REQUIRED"&&t.owner_authorization===null);
  ok("Fresh ACT/preparation/control peer/ledger remain null",["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","operative_ledger","source_consumption_record","authority_delta_review"].every(k=>t[k]===null));
  ok("Fresh scope and old authorization protocol retained",t.scope_id==="lower8-immediate-owner-performance-repair01"&&t.required_activation_status===I.template.json.required_activation_status);
  ok("Exact required fresh source-key claim and activation",t.claim_path==="research/checkpoints/owner-native-verification/claims/"+I.source.pin.sha256+".json"&&t.activation_path===I.packet+"/activations/"+I.source.pin.sha256+".json");
  ok("Workflow only uses new source-key activation",newWorkflow.split(I.source.pin.sha256).length===3&&!newWorkflow.includes(I.targets[0].source_pin[1]));
  ok("Workflow exact new runner hash twice",newWorkflow.split(own["HOSTED_RUNNER.py"].pin.sha256).length===3&&!newWorkflow.includes(I.runner.pin.sha256));
  ok("Workflow current content pin matches template",t.approved_workflow_sha256===own["WORKFLOW.yml"].pin.sha256&&t.approved_runner_sha256===own["HOSTED_RUNNER.py"].pin.sha256);
  ok("Workflow main/authenticated read permission/concurrency unchanged",newWorkflow.includes("permissions:\n  contents: read\n")&&newWorkflow.includes("group: p196-owner-native-verification-v1")&&newWorkflow.includes("cancel-in-progress: false")&&newWorkflow.includes("branches:\n      - main"));
  ok("Limits, wall and overall budgets unchanged",same(t.limits,I.template.json.limits)&&t.runner_budget_seconds===750&&t.limits.wall_seconds===600&&t.limits.memory_bytes===8589934592);
  ok("Strict owner function unchanged",newRunner.slice(newRunner.indexOf("def validate_owner_authorization("),newRunner.indexOf("def emit_leaf_failure_excerpt("))===I.runner.body.slice(I.runner.body.indexOf("def validate_owner_authorization("),I.runner.body.indexOf("def emit_leaf_failure_excerpt(")));
  ok("Parser and stage code unchanged",newRunner.slice(newRunner.indexOf("def parse_queries("),newRunner.indexOf("def validate_owner_authorization("))===I.runner.body.slice(I.runner.body.indexOf("def parse_queries("),I.runner.body.indexOf("def validate_owner_authorization(")));
  ok("Exporter and finalization unchanged",newRunner.slice(newRunner.indexOf("def emit_leaf_failure_excerpt("))===I.runner.body.slice(I.runner.body.indexOf("def emit_leaf_failure_excerpt(")));
  ok("Manifest source-independent raw bytes unchanged",same(t.closed_manifest_pin,[I.manifest.pin.bytes,I.manifest.pin.sha256])&&same(B.closure.manifest,I.manifest.pin));
  ok("All59 actual provider rows retained",I.manifest.json.objects.length===59&&same(B.closure.accepted_imports,I.closure.json.accepted_imports)&&same(B.closure.selected_providers,I.closure.json.selected_providers));
  ok("All63 historical identities retained",I.identities.json.objects.length===63&&t.physical_custody_sha256===I.identities.pin.sha256&&same(B.closure.identities,I.identities.pin));
  ok("Exact244 parts and126626576 bytes retained",I.manifest.json.objects.reduce((n,x)=>n+x.parts.length,0)===244&&I.manifest.json.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===126626576&&same(B.closure.counts,I.closure.json.counts));
  ok("Provider compile/replay prohibited as before",same(t.provider_restoration,I.template.json.provider_restoration)&&t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0);
  const alias=B.installation.operative_files.find(x=>x.path===I.packet+"/STANDARD_LIBRARY_PINS.json");
  ok("Mandatory exact standard-library physical alias",!!alias&&alias.git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6"&&alias.bytes===298950&&alias.sha256===I.standard.pin.sha256);
  ok("Protected standard Lean.PrivateName unchanged",same(t.protected_standard_imports,I.template.json.protected_standard_imports));
  ok("Installation exact source/current peer aliases",B.installation.operative_files.some(x=>x.path.endsWith("/source/"+s.module+".lean.txt")&&x.git_blob_sha1===I.source.pin.git_blob_sha1)&&B.installation.operative_files.some(x=>x.path.endsWith("/CURRENT_SOURCE_REVIEW.json")&&x.git_blob_sha1===I.peer.pin.git_blob_sha1));
  ok("Installation exact audit alias retained",B.installation.operative_files.some(x=>x.path===I.packet+"/"+s.audit_archive_path&&x.git_blob_sha1===s.audit_git_sha1&&x.byte_identical_alias===true));
  ok("All operative alias paths retained",same(B.installation.operative_files.map(x=>x.path),I.installation.json.operative_files.map(x=>x.path)));
  ok("New control approval alias remains Root-owned",B.installation.current_control_review_alias.pin===null&&Object.values(B.installation.fresh_authority).every(x=>x===null));
  ok("Actual original failed attempt bound",t.original_failure_preservation.run_id===52849320457&&t.original_failure_preservation.job_id===163602674238&&t.original_failure_preservation.head==="d40508ff50b3afee8076ae69ed36da625088d476");
  ok("Full original timeout cost retained once",t.original_failure_preservation.whole_charge_seconds==="637.503061235"&&t.original_failure_preservation.compile_seconds_included_in_whole==="600.031117473"&&t.original_failure_preservation.accounting_added_by_this_disabled_preparation==="0");
  ok("Original empty log and consumed source retained",t.original_failure_preservation.complete_compile_log.bytes===0&&t.original_failure_preservation.source_claim_permanently_consumed===true&&t.original_failure_preservation.no_measured_declaration_cause===true);
  ok("Whole original source authority preserved as history",same(t.historical_original_source_authority,I.template.json.current_source_authority));
  ok("Unknown historical remainder preserved",same(t.historical_accounting_observation,I.template.json.historical_accounting_observation)&&t.historical_accounting_observation.all_time_exact===null);
  ok("Source repair and marker-only policy current",same(t.logging_command_policy,B.markerPolicy)&&t.current_source_repair_status==="GENUINE_SOURCE_ONLY_PERFORMANCE_UNMEASURED");
  return {schema:"p196-lower8-performance-repair01-disabled-control-checks-v1",status:"PASS_CURRENT_AUTHOR_STATIC_CHECKS",checks,current_comparisons:checks.length,
    retained_marker_policy_comparisons:20,marker_policy:I.marker.pin,old_source_or_control_suites_repeated:0,
    native_actions:0,provider_actions:0,ref_actions:0,owner_authorization:null};
}
