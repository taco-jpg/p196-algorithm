// Pure text preparation only. Supply the exact INPUT_MANIFEST records and authenticated digest/region helpers. No runtime/native/original/ref operation.
function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function buildCarryRetrySources(I,U,G,declarations){
 const C=I.config,B=I.baseFiles,files={},checks=[],need=(id,v)=>{checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};},auth=(r,id)=>{const x=pin(r.content);need(id+"_git",x.git_blob===r.sha);return{commit:r.commit,path:r.path,...x};};
 const scope=JSON.parse(B["scope.json"]),contract=JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]),baseScope=JSON.parse(B["scope.json"]),sourceApi=JSON.parse(B["SOURCE_API_BINDINGS.json"]),sourceDeltas=[];
 need("base_core",scope.source_commit===C.baseline_core&&contract.reviewed_commit===C.baseline_core);
 need("base_scope_frozen_retired",scope.status==="FROZEN"&&C.inactive_native==="ae50d48d5a908684258dfeb3911b5b8ee235c5c7");
 need("same_branch_counts",scope.activation_branch===C.branch&&scope.new_module_count===6&&scope.new_endpoint_count===12&&scope.new_native_stages===18&&scope.old_module_count===5);
 const peerPin=auth(I.baselinePeer,"prior_control_peer"),peer=JSON.parse(I.baselinePeer.content);
 need("genuine_prior_peer_hash",peerPin.git_blob==="e67cfc576f7591b9def42eaed0c2b74aa898d9ff"&&peerPin.sha256==="9cc43e31c428caf3f711a0819e25d252b7adfedcc0a58eb5c1e26ffaaadb2656");
 need("genuine_prior_peer_contract",peer.reviewed_commit===C.baseline_core&&peer.schema===contract.required_schema&&peer.status===contract.required_status&&peer.checks_failed===0&&eq(peer.blockers,[]));
 const directory=Object.fromEntries(I.baseDirectory.filter(x=>x.type==="file").map(x=>[x.name,x]));
 for(const name of ["prepare_affine_nine_consumers_gate.py","research-serotine95-affine-nine-consumers.yml.txt","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json","PREPARATION_MANIFEST.json","SOURCE_API_BINDINGS.json","READINESS.json"]){const h=pin(B[name]),d=directory[name];need("cached_current_base_"+name,d?.sha===h.git_blob&&d?.size===h.bytes);}
 for(const [name,r] of Object.entries(contract.roles)){const d=directory[r.path.split("/").at(-1)];need("current_base_role_"+name,d?.sha===r.git_blob&&d?.size===r.bytes);need("genuine_prior_role_"+name,peer[name]?.sha256===r.sha256&&peer[name]?.git_blob===r.git_blob&&peer[name]?.bytes===r.bytes);}
 need("accepted_NineTwo_excluded",!scope.targets.some(t=>t.module.endsWith(".NineTwoSevenAffineIncomingProfile")));
 for(const x of I.changed){
  const t=scope.targets[x.index],prior=JSON.parse(JSON.stringify(t)),j=JSON.parse(x.peer.content),s=auth(x.source,x.name+"_source"),a=auth(x.audit,x.name+"_audit"),r=auth(x.peer,x.name+"_peer");
  need(x.name+"_standard_peer",j.schema==="p196-independent-source-api-review-v1"&&j.status==="SOURCE_API_PASS_NATIVE_PENDING"&&j.checks_failed===0&&eq(j.blockers,[])&&j.native_acceptance===false);
  need(x.name+"_paired_origins",j.reviewed_commit===s.commit&&j.source.commit===s.commit&&j.audit.commit===a.commit&&s.commit===a.commit);
  for(const role of ["source","audit"]){const h=role==="source"?s:a;need(x.name+"_"+role+"_review_pin",["commit","path","bytes","sha256"].every(k=>j[role][k]===h[k])&&j[role].git_blob_sha1===h.git_blob);}
  need(x.name+"_endpoints",eq(j.endpoints,t.endpoints));
  const sn=t.source_path.slice(C.gate.length+1),an=t.audit_path.slice(C.gate.length+1),rn=t.original_source_review.local_file,bd=declarations(B[sn]),nd=declarations(x.source.content);
  need(x.name+"_audit_exact",x.audit.content===B[an]);
  need(x.name+"_all_headers",eq(bd.map(z=>[z.name,z.private,z.kind,z.raw_type]),nd.map(z=>[z.name,z.private,z.kind,z.raw_type])));
  const before=bd.find(z=>z.name==="growing_outer_at_most_ten").text,after=nd.find(z=>z.name==="growing_outer_at_most_ten").text;
  need(x.name+"_whole_source_forward",B[sn].split(before).length===2&&B[sn].replace(before,after)===x.source.content);
  need(x.name+"_whole_source_inverse",x.source.content.split(after).length===2&&x.source.content.replace(after,before)===B[sn]);
  need(x.name+"_typed_carry",after.includes("have ht : carry p 1 = p 0 / 10 := by")&&after.includes("simp only [carry, Nat.add_zero]"));
  for(const e of t.endpoints){const n=e.split(".").at(-1),b=bd.find(z=>z.name===n),d=nd.find(z=>z.name===n);need(x.name+"_"+n+"_public_proof",b.text===d.text);need(x.name+"_"+n+"_full_type",j.full_public_types[e]===d.raw_type.trim()&&j.full_expanded_types[e]===d.raw_type.trim());}
  Object.assign(t,{source_origin_commit:s.commit,source_origin_path:s.path,source_bytes:s.bytes,source_sha256:s.sha256,source_git_blob:s.git_blob,audit_origin_commit:a.commit,audit_origin_path:a.path,audit_bytes:a.bytes,audit_sha256:a.sha256,audit_git_blob:a.git_blob,original_source_review:{...r,local_file:rn}});
  const changed=["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","original_source_review"];
  need(x.name+"_only_bindings_changed",eq(Object.fromEntries(Object.entries(t).filter(([k])=>!changed.includes(k))),Object.fromEntries(Object.entries(prior).filter(([k])=>!changed.includes(k)))));
  files[sn]=x.source.content;files[rn]=x.peer.content;
  sourceApi.targets[x.index]={...sourceApi.targets[x.index],source:s,audit:a,genuine_source_review:t.original_source_review,native_status:"PENDING_REPAIRED_CURRENT_ORIGINAL_ATTEMPT"};
  sourceDeltas.push({module:t.module,source_before:{commit:prior.source_origin_commit,path:prior.source_origin_path,bytes:prior.source_bytes,sha256:prior.source_sha256,git_blob:prior.source_git_blob},source_after:s,audit_after:a,genuine_review:r,helper:"growing_outer_at_most_ten",before,after,whole_forward_inverse:true,public_proofs_types_audit_unchanged:true});
 }
 for(const i of [2,3,5])need("unchanged_target_"+i,eq(scope.targets[i],baseScope.targets[i]));
 const descriptor=U.sha256(U.utf8encode(stable(scope.targets)));
 return{config:C,files,checks,scope,baseScope,contract,sourceApi,sourceDeltas,descriptor,peerPin};
}
function buildCarryRetryControls(S,I,U,G,pythonRegions){
 const C=S.config,B=I.baseFiles,need=(id,v)=>{S.checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);},json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const controller=B["prepare_affine_nine_consumers_gate.py"],before='TARGET_DESCRIPTOR_SHA="'+S.contract.target_descriptor_sha256+'"',after='TARGET_DESCRIPTOR_SHA="'+S.descriptor+'"';
 need("one_descriptor_assignment",controller.split(before).length===2);
 const current=controller.replace(before,after);need("whole_controller_inverse",current.replace(after,before)===controller);
 S.files["prepare_affine_nine_consumers_gate.py"]=current;
 const rb=pythonRegions(controller),rc=pythonRegions(current);
 need("exact_35_region_inventory",rb.length===35&&rc.length===35&&JSON.stringify(rb.map(x=>[x.name,x.kind]))===JSON.stringify(rc.map(x=>[x.name,x.kind])));
 S.regionBindings=rb.map((x,i)=>{need("whole_region_exact_"+x.name,x.body===rc[i].body);return{name:x.name,kind:x.kind,baseline:pin(x.body),current:pin(rc[i].body),byte_identical:true};});
 for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])S.scope[k]=null;S.scope.status="UNFROZEN";
 need("five_freeze_fields_reset",S.scope.status==="UNFROZEN"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S.scope[k]===null));
 need("receipt_counts_exact",current.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18')&&current.includes('"endpoint_count":12,"explicit_imported_types":12'));
 need("resource_literals_unchanged",current.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&current.includes("CAP=8*1024**3")&&current.includes("BUDGET=1200"));
 S.files["scope.json"]=json(S.scope);
 S.roles=clone(S.contract.roles);S.roles.controller={...S.roles.controller,...pin(current)};
 Object.assign(S.contract,{reviewed_commit:null,source_snapshot:null,target_descriptor_sha256:S.descriptor,roles:S.roles});
 S.files["CONTROL_REVIEW_CONTRACT.json"]=json(S.contract);S.files["SOURCE_API_BINDINGS.json"]=json(S.sourceApi);
 S.controllerPatch={before,after};S.files["CONTROL_DELTA.json"]=json({schema:"p196-affine-carry-identity-retry-control-delta-v1",baseline_core:C.baseline_core,baseline_complete:C.baseline_final,base_commit:C.base,controller:{path:C.gate+"/prepare_affine_nine_consumers_gate.py",before:pin(controller),after:pin(current),substitutions:[{label:"three repaired source/review target bindings",before,after}],whole_forward_inverse:true},workflow:{path:C.gate+"/research-serotine95-affine-nine-consumers.yml.txt",before:pin(B["research-serotine95-affine-nine-consumers.yml.txt"]),after:pin(B["research-serotine95-affine-nine-consumers.yml.txt"]),substitutions:[],byte_identical:true},no_callable_restoration_resource_changes:true});
 S.files["FUNCTION_BINDINGS.json"]=json({schema:"p196-affine-carry-identity-retry-function-bindings-v1",baseline_commit:C.baseline_core,regions:S.regionBindings,total_regions:35,non_nested_callables:32,unchanged_non_nested_callables:32,exact_nested_closures:2,changed_non_nested_callables:[],change_scope:"Only a descriptor assignment outside every class/callable/closure region."});
 const readiness=JSON.parse(B["READINESS.json"]);readiness.source_snapshot=null;S.files["READINESS.json"]=json(readiness);
 S.files["CARRY_RETRY_SOURCE_DELTA.json"]=json({schema:"p196-three-explicit-carry-source-delta-v1",targets:S.sourceDeltas,public_statements_changed:false,full_type_inventory_unchanged:pin(B["FULL_TYPE_INVENTORY.json"]),audit_files_unchanged:true});
 S.files["BASELINE_BINDINGS.json"]=json({schema:"p196-affine-carry-identity-retry-baseline-v1",base_commit:C.base,base_tree:C.base_tree,reviewed_engine:C.baseline_core,complete_baseline:C.baseline_final,retired_native_evidence:C.inactive_native,genuine_control_baseline:S.peerPin,controller:{commit:C.baseline_core,path:C.gate+"/prepare_affine_nine_consumers_gate.py",...pin(controller)},workflow:{commit:C.baseline_core,path:C.gate+"/research-serotine95-affine-nine-consumers.yml.txt",...pin(B["research-serotine95-affine-nine-consumers.yml.txt"])},baseline_roles:JSON.parse(B["CONTROL_REVIEW_CONTRACT.json"]).roles,prior_runtime_preflight_and_restoration:"SUCCESS_IN_RUN_51939563167",prior_runtime_result:"FIRST_COMPILE_FAILED_ZERO_ACCEPTED",current_original_import_restoration:"BYTE_IDENTICAL",accepted_module_reexecution:0,new_native_actions:0});
 const manifest=JSON.parse(B["PREPARATION_MANIFEST.json"]);
 Object.assign(manifest,{source_snapshot:null,reviewed_commit:null,parent_commit:C.base,parent_tree:C.base_tree,reviewed_engine:C.baseline_core,baseline_control_review:S.peerPin,target_descriptor_sha256:S.descriptor,controller_patches:1,workflow_patches:0,unchanged_callable_regions:32,changed_callable_regions:[],source_api_reviews:S.scope.targets.map(t=>t.original_source_review),roles:S.roles,genuine_current_control_reviews:null});
 S.manifest=manifest;return S;
}
function finishCarryRetryMetadata(S,I,U,G){
 const C=S.config,B=I.baseFiles,json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(id,v)=>{S.checks.push({id,status:v===true?"PASS":"FAIL"});if(v!==true)throw Error(id);};
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 S.files["NATIVE_ATTEMPT_LINEAGE.json"]=json({schema:"p196-affine-carry-identity-retry-lineage-v1",prior:{evidence_commit:C.inactive_native,run_id:51939563167,job_id:160586767528,run_attempt:1,original_terminal_acquisitions:1,original_terminal_status:"CLOSED",log_bytes:36627,log_sha256:"a3595ff53f49eb1a46fc26845c7a3ec708937b415d9ddbef8595a81c402586de",conclusion:"FAILURE",accepted_modules:[],first_failed_module:S.scope.targets[0].module,later_unattempted_modules:S.scope.targets.slice(1).map(t=>t.module),authority:"Root95 saved original evidence and genuine repair peer provenance; no original request by preparer."},earlier_accepted_excluded:{evidence_commit:"450f25141581edfd19ae85f8cf8ecab2d7ba4333",module:"P196.Actual196NongrowthAdjacency.NineTwoSevenAffineIncomingProfile",rerun_selected:false},current:{counts:{modules:6,full_endpoints:12,native_stages:18,old_imports:5},order:S.scope.targets.map(t=>t.module),same_r1_reservation:true,new_native_actions:0,activation_performed:false,original_endpoint_requests:0,source_math_reproved:false}});
 S.files["CHECKPOINT.md"]="# Same-six carry-identity retry: inactive preparation\n\nThe previous r1 attempt failed its first ThirteenEighteen compile. Zero modules were accepted; the other five were unattempted. Root's original terminal is closed after one acquisition. The older accepted NineTwo module remains excluded.\n\nThree selected source files now use the explicit `carry p 1 = p 0 / 10` identity. Every public proof/type and all six audits remain unchanged. The exact paired origins and three genuine R134 source/API reports are bound. Source35, NineFourteenTenTwo and FourEleven remain exact.\n\nThe controller changes one descriptor assignment. All 35 regions, 32 non-nested callables, two closures, full workflow, project closure, full-type inventory, original restoration, strict flags and resource limits remain byte-identical. Scope remains six new modules, twelve endpoints, eighteen stages, five old import-only modules. Old builds and replays remain zero.\n\nParent: "+C.base+". Root retains the same r1 temporary CI reservation. This packet creates no ref or workflow activation. Current independent/root control reviews are pending. Root owns native execution and original collection.\n";
 function diff(a,b,path=[]){
  if(JSON.stringify(a)===JSON.stringify(b))return[];
  if(a!==null&&b!==null&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){
   const ks=[...new Set([...Object.keys(a),...Object.keys(b)])],out=[];
   for(const k of ks){if(!(k in a))out.push({path:[...path,k],operation:"add",after:b[k]});else if(!(k in b))out.push({path:[...path,k],operation:"remove",before:a[k]});else out.push(...diff(a[k],b[k],[...path,k]));}return out;
  }return[{path,operation:"replace",before:a,after:b}];
 }
 function apply(base,changes,inverse=false){let out=clone(base);const list=inverse?[...changes].reverse():changes;for(const c of list){let n=out;for(const k of c.path.slice(0,-1))n=n[k];const k=c.path.at(-1),op=inverse?({add:"remove",remove:"add",replace:"replace"}[c.operation]):c.operation;if(op==="remove")delete n[k];else n[k]=clone(inverse?c.before:c.after);}return out;}
 const frames=[];
 for(const name of ["scope.json","CONTROL_REVIEW_CONTRACT.json","SOURCE_API_BINDINGS.json","READINESS.json"]){
  const before=B[name],after=S.files[name],a=JSON.parse(before),b=JSON.parse(after),changes=diff(a,b);
  need(name+"_semantic_forward",eq(apply(a,changes),b));need(name+"_semantic_inverse",eq(apply(b,changes,true),a));
  frames.push({path:C.gate+"/"+name,before,after,before_pin:pin(before),after_pin:pin(after),changes,whole_raw_frames_preserved:true});
 }
 S.files["METADATA_DELTA.json"]=json({schema:"p196-affine-carry-identity-retry-metadata-delta-v1",base_commit:C.base,frames,complete_forward_inverse:true,other_metadata_reproduced_by:"preparation/build_carry_identity_retry.js"});
 S.metadataFrames=frames;
 S.files["AUTHOR_CHECKS.json"]=json({schema:"p196-affine-carry-identity-retry-author-checks-v1",status:"PASS",checks_passed:S.checks.length,checks_failed:0,checks:S.checks,source_math_reproved:false,accepted_imports_rerun:false,native_acceptance:false,original_requests:0,ref_mutations:0});
 return S;
}
function prepareCarryIdentityRetry(I,U,G,pythonRegions){return finishCarryRetryMetadata(buildCarryRetryControls(buildCarryRetrySources(I,U,G,declarations),I,U,G,pythonRegions),I,U,G);}
