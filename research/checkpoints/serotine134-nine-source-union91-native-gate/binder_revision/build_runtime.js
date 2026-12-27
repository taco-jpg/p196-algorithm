function buildNineBinderRuntime(I,H,R) {
 const clone=x=>JSON.parse(JSON.stringify(x)),need=(id,ok,detail)=>{C.push({id,pass:!!ok,detail:detail??null});if(!ok)throw Error(id);},C=[],F={},frames=[];
 const before=I.baseline_files,scope=JSON.parse(before["scope.json"].text),oldTargets=clone(scope.targets);
 const manifest=JSON.parse(I.data.manifest.text),types=JSON.parse(before["FULL_TYPE_INVENTORY.json"].text);
 const pin=s=>H(s),json=x=>JSON.stringify(x,null,2)+"\n";
 need("actual DATA identity",I.data.metadata.sha===I.data.manifest.commit&&I.data.metadata.tree.sha===I.data.manifest.metadata.tree.sha);
 need("actual DATA is sole genuine final child",I.data.metadata.parents.length===1&&I.data.metadata.parents[0].sha===I.source_review_final.sha);
 need("actual snapshot leaf pin",I.data.manifest.git_blob===pin(I.data.manifest.text).git_blob&&I.data.manifest.binding.entry.sha===I.data.manifest.git_blob);
 need("fixed9 and91",scope.targets.length===9&&scope.new_endpoint_count===9&&scope.old_module_count===91&&scope.new_native_stages===27);
 const changes=new Map(I.repairs.map(r=>[r.index,r]));
 need("four fixed source indexes",R.same([...changes.keys()],[0,1,3,4]));
 for(let j=0;j<scope.targets.length;j++){
  const t=scope.targets[j],name=t.module.split(".").pop(),r=changes.get(j);
  const sourceName=t.source_path.slice(I.prefix.length+1),auditName=t.audit_path.slice(I.prefix.length+1),reviewName=t.original_source_review.local_file;
  let source=before[sourceName].text,review=before[reviewName].text;
  if(r){
   source=r.source.text;review=r.review.text;const p=pin(source),rp=pin(review);
   Object.assign(t,{source_origin_commit:r.source.commit,source_origin_path:r.source.path,source_bytes:p.bytes,source_sha256:p.sha256,source_git_blob:p.git_blob});
   t.original_source_review={commit:r.review.commit,path:r.review.path,bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob,local_file:reviewName};
   F[sourceName]=source;F[reviewName]=review;
   const at=r.repair.change.offset_utf16;
   need("exact whole source one-character inverse "+name,source===before[sourceName].text.slice(0,at)+"_"+before[sourceName].text.slice(at));
  }else need("unchanged descriptor "+name,R.same(t,oldTargets[j]));
  const audit=before[auditName].text,report=JSON.parse(review);
  need("audit byte identity "+name,pin(audit).git_blob===oldTargets[j].audit_git_blob);
  for(const k of Object.keys(oldTargets[j]).filter(k=>k.startsWith("audit_")))need("audit origin field "+name+" "+k,R.same(t[k],oldTargets[j][k]));
  need("source import list "+name,R.same(source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),t.imports));
  need("audit import exact "+name,R.same(audit.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),[t.module]));
  need("report schema "+name,report.schema==="p196-independent-source-api-review-v1");
  need("report status "+name,report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.checks_failed===0&&report.blockers.length===0);
  need("report source origin "+name,report.reviewed_commit===t.source_origin_commit&&report.module===t.module&&R.same(report.endpoints,t.endpoints));
  need("report full public type "+name,R.same(report.full_public_types,types.modules[j].full_public_types));
  need("report full imported type "+name,R.same(report.full_expanded_types,types.modules[j].full_expanded_types)&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"]){const p=report[role];need("exact current report "+name+" "+role,p.commit===t[role+"_origin_commit"]&&p.path===t[role+"_origin_path"]&&p.bytes===t[role+"_bytes"]&&p.sha256===t[role+"_sha256"]&&p.git_blob_sha1===t[role+"_git_blob"]);}
 }
 for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])scope[k]=null;
 scope.status="PREPARED_INACTIVE";F["scope.json"]=json(scope);
 const manifestPin=pin(I.data.manifest.text),oldBinding=JSON.parse(before["ORIGIN_CACHE_BINDING.json"].text);
 const binding={...oldBinding,snapshot_commit:I.data.metadata.sha,snapshot_tree:I.data.metadata.tree.sha,snapshot_cache_tree:I.data.cache_path.entry.sha,snapshot_cache_path_chain:I.data.cache_path.chain,snapshot_actual_metadata:I.data.metadata,manifest_origin:{commit:I.data.metadata.sha,path:I.data.manifest.path,...manifestPin},original_address_count:manifest.entries.length,original_api_commit_count:Object.keys(manifest.original_api_commits).length,qualification:"Actual approved four-source binder revision and current genuine reports are transported by this actual DATA predecessor. All91 provider mappings and all9 audit origins remain exact; fresh runtime controls and Root activation remain pending."};
 F["ORIGIN_CACHE_BINDING.json"]=json(binding);F["GIT_ORIGIN_CACHE_MANIFEST.json"]=I.data.manifest.text;
 const countBefore="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 153, 28, 14";
 const countAfter="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = "+manifest.entries.length+", "+Object.keys(manifest.original_api_commits).length+", 14";
 F["git_origin_cache.py"]=R.once(before["git_origin_cache.py"].text,countBefore,countAfter);
 frames.push({file:"git_origin_cache.py",before:countBefore,after:countAfter,purpose:"Bind the exact current address/API-origin/opaque cardinalities without changing any reader callable."});
 const controller=before["prepare_nine_union91_gate.py"].text;
 const oldDescriptor=controller.match(/^TARGET_DESCRIPTOR_SHA="([0-9a-f]{64})"$/m)?.[1],newDescriptor=pin(R.stable(scope.targets)).sha256;
 need("old descriptor exact",oldDescriptor===pin(R.stable(oldTargets)).sha256);
 let current=R.once(controller,'TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"','TARGET_DESCRIPTOR_SHA="'+newDescriptor+'"');
 frames.push({file:"prepare_nine_union91_gate.py",before:'TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"',after:'TARGET_DESCRIPTOR_SHA="'+newDescriptor+'"',purpose:"Bind four current source/genuine descriptors; exact audit and remaining descriptors retained."});
 const start=controller.indexOf("INPUT_PINS="),end=controller.indexOf("\nCONTROL_PATHS=",start);
 need("whole input pin frame",start>=0&&end>start);
 const oldPinsText=controller.slice(start,end),newPins=JSON.parse(oldPinsText.slice("INPUT_PINS=".length));
 for(const n of ["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json"])newPins[n]=pin(F[n]);
 const newPinsText="INPUT_PINS="+JSON.stringify(newPins,null,1)+"\n";
 const oldHadTrailing=oldPinsText.endsWith("\n");const newFrame=oldHadTrailing?newPinsText:newPinsText.trimEnd();
 current=R.once(current,oldPinsText,newFrame);F["prepare_nine_union91_gate.py"]=current;
 frames.push({file:"prepare_nine_union91_gate.py",before:oldPinsText,after:newFrame,purpose:"Three exact cache input pin rows follow the approved current snapshot and fixed reader count."});
 for(const n of ["prepare_nine_union91_gate.py","git_origin_cache.py"]){
  const a=R.blocks(before[n].text),b=R.blocks(F[n]);need("same complete callable names "+n,R.same(a.list.map(x=>x.name),b.list.map(x=>x.name)));
  for(let j=0;j<a.list.length;j++)need("whole callable unchanged "+n+" "+a.list[j].name,a.list[j].body===b.list[j].body);
  let inverse=F[n];for(const f of frames.filter(f=>f.file===n).slice().reverse())inverse=R.once(inverse,f.after,f.before);
  need("whole file inverse "+n,inverse===before[n].text);
 }
 const oldContract=JSON.parse(before["CONTROL_REVIEW_CONTRACT.json"].text),contract=clone(oldContract);
 contract.reviewed_commit=null;contract.source_identity_binding_pending=true;contract.target_descriptor_sha256=newDescriptor;contract.current_approval=null;
 for(const [role,n] of [["controller","prepare_nine_union91_gate.py"],["origin_cache_adapter","git_origin_cache.py"],["origin_cache_binding","ORIGIN_CACHE_BINDING.json"],["origin_cache_manifest","GIT_ORIGIN_CACHE_MANIFEST.json"]])contract.roles[role]={path:I.prefix+"/"+n,...pin(F[n])};
 contract.historical_transport_revision=clone(contract.transport_revision);delete contract.transport_revision;
 contract.source_binding_revision={schema:"p196-nine-four-unused-binder-runtime-boundary-v1",baseline_source_core:I.baseline_source_core,actual_retirement:I.retirement.sha,actual_source_review_final:I.source_review_final.sha,actual_data_snapshot:I.data.metadata.sha,repaired_indexes:[0,1,3,4],private_binder_underscore_insertions:4,all_public_types_and_proofs_preserved:true,all_audits_and_audit_origins_preserved:true,native_callables_unchanged:true,restoration_callables_unchanged:true,provider_count:91,required_fresh_controls:2,historical_controls_not_current_approvals:true};
 contract.historical_review_requirements=clone(contract.review_requirements);
 contract.review_requirements=[
  "Authenticate the actual four-source repair and four current genuine reports; each complete source is its prior version plus one underscore in the unused private binder.",
  "Authenticate the actual DATA snapshot and all153 exact addresses,26 current API origins and14 opaque member identities;145 mappings and every provider/audit address remain unchanged.",
  "Review the complete three global frames and their exact inverses: descriptor hash, three cache input pin rows, and the fixed API-origin count.",
  "Verify every controller, reader and restoration callable body remains byte-identical, including all acceptance, stage, full-type, dependency, archive, path, hash and resource guards.",
  "Verify the five other source/genuine packets and all nine full audit files remain unchanged, with literal historical audit origin authorities.",
  "The required source_audit_changed=false means no preparation edit to the current approved mathematical source/audit bytes; the four superseded source versions are explicitly qualified by the repair delta.",
  "Authenticate all20 current role files against this actual new runtime core; previous transport controls remain historical.",
  "Preserve91 accepted providers,111 legacy grafts, the workflow, strict flags, official same-object replay and native-stage body exactly.",
  "Require distinct fresh Root and R126 current controls; Root authored the binder revision, R134 reviewed those sources, and Incoming authored this preparation.",
  "Keep source,activation and current-review freeze fields null until actual binding and Root-owned activation. The prior native outcome accepted zero modules."
 ];
 need("current contract20 roles",Object.keys(contract.roles).length===20);
 need("native report schema unchanged",contract.required_report_schema===oldContract.required_report_schema&&contract.required_status===oldContract.required_status);
 need("native required literals unchanged",R.same(contract.required_literals,oldContract.required_literals));
 const changedRoles=new Set(["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest"]);
 for(const [role,v]of Object.entries(contract.roles)){
  const n=v.path.slice(I.prefix.length+1),p=pin(F[n]??before[n].text);
  need("current role pin "+role,v.bytes===p.bytes&&v.sha256===p.sha256&&v.git_blob===p.git_blob);
  if(!changedRoles.has(role))need("protected role unchanged "+role,R.same(v,oldContract.roles[role]));
 }
 F["CONTROL_REVIEW_CONTRACT.json"]=json(contract);
 const protectedNames=Object.keys(before).filter(n=>!Object.hasOwn(F,n)&&n!=="CONTROL_REVIEW_CONTRACT.json");
 for(const n of protectedNames)need("protected baseline pin "+n,pin(before[n].text).git_blob===before[n].git_blob);
 const fn={schema:"p196-nine-four-binder-function-bindings-v1",source_core:null,baseline_source_core:I.baseline_source_core,actual_retirement:I.retirement.sha,actual_data_snapshot:I.data.metadata.sha,changed_global_frames:frames,files:{}};
 for(const n of ["prepare_nine_union91_gate.py","git_origin_cache.py","restore_original_members.py","restore_union91.py"]){
  const old=before[n].text,after=F[n]??old,a=R.blocks(old),b=R.blocks(after);
  fn.files[n]={before:pin(old),after:pin(after),preamble_before:a.preamble,preamble_after:b.preamble,callables:a.list.map((x,j)=>({name:x.name,before:pin(x.body),after:pin(b.list[j].body),unchanged:x.body===b.list[j].body,complete_body:x.body}))};
 }
 F["FUNCTION_BINDINGS.json"]=json(fn);
 F["CONTROL_DELTA.json"]=json({schema:"p196-nine-four-binder-control-delta-v1",baseline_source_core:I.baseline_source_core,actual_retirement:I.retirement.sha,actual_data_snapshot:I.data.metadata.sha,whole_file_frames:frames,scope_leaf_frames:R.leaves(JSON.parse(before["scope.json"].text),scope),contract_leaf_frames:R.leaves(oldContract,contract),source_changes:I.repairs.map(r=>({index:r.index,module:r.repair.module,exact_delta:r.repair.change,before:pin(r.before_source.text),after:pin(r.source.text)})),unaltered_runtime_files:["restore_original_members.py","restore_union91.py","original_provider.py","research-serotine134-nine-source-union91.yml.txt"],all_nine_audits_unchanged:true,current_control_approval:null,original_endpoint_requests:0,payload_reads:0,native:false});
 F["READINESS.json"]=json({schema:"p196-nine-four-binder-runtime-readiness-v1",status:"PREPARED_INACTIVE",source_core:null,source_identity_binding_pending:true,actual_data_snapshot:I.data.metadata.sha,actual_retirement:I.retirement.sha,source_review_final:I.source_review_final.sha,new_module_count:9,new_endpoint_count:9,old_module_count:91,new_native_stages:27,source_api_reviews:"FOUR_CURRENT_DELTA_REPORTS_AND_FIVE_UNCHANGED_REPORTS",source_revisions:4,audit_revisions:0,native_or_restoration_callable_changes:0,current_root_control:null,current_independent_control:null,activation_base:null,native:false,original_requests:0,opaque_payload_reads:0,ref_actions:0});
 F["RESTORATION_CONTRACT.json"]=json({schema:"p196-nine-four-binder-unchanged-restoration-v1",prior_contract:I.prior_restoration_contract,actual_data_snapshot:I.data.metadata.sha,provider_union_pin:pin(before["PROVIDER_UNION.json"].text),old_module_count:91,legacy_module_count:6,legacy_graft_count:111,restorers:Object.fromEntries(["restore_original_members.py","restore_union91.py","original_provider.py"].map(n=>[n,pin(before[n].text)])),whole_restoration_functions_unchanged:true,all_provider_addresses_and_expected_pins_unchanged:true,unchanged_reader_callables:true,new_original_endpoint_requests:0});
 F["RESTORATION_DELTA.json"]=json({schema:"p196-nine-four-binder-restoration-delta-v1",code_changes:[],provider_changes:[],legacy_graft_changes:[],historical_cache_source_review_address_changes:8,all_audit_addresses_preserved:true,actual_data_snapshot:I.data.metadata.sha,source_revision_cache_delta:I.data.delta});
 F["CHECKPOINT.md"]="# Fixed NINE private-binder source revision\n\nInactive preparation for the same nine modules, nine full imported endpoints,91 accepted providers and27 native stages. Four private hypothesis spellings gain one underscore; all public proofs/types and all nine literal audits remain unchanged. The current exact cache binds four new source origins and four current genuine reports, with all145 other read mappings retained. Controller and reader callable bodies, both restorers, original provider, workflow, strict flags, memory and time limits are unchanged. Fixed global descriptor/cache pins and the exact API-origin cardinality follow the actual published snapshot. Previous controls remain historical. Current Root and independent controls, followed by Root-owned activation, are required.\n";
 F["binder_revision/SOURCE_REVIEW_BINDINGS.json"]=json({schema:"p196-nine-four-binder-source-review-bindings-v1",targets:scope.targets,full_public_type_inventory_pin:pin(before["FULL_TYPE_INVENTORY.json"].text),source_review_final:I.source_review_final,source_repair_core:I.source_repair_core,all_audits_unchanged:true});
 const result={schema:"p196-nine-four-binder-author-checks-v1",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,data_checks_attributed_separately:I.data.checks,proof_replay:false,python:false,native:false,original_requests:0,payload_reads:0,ref_actions:0};
 F["AUTHOR_CHECKS.json"]=json(result);
 return {files:F,checks:result,frames,scope,contract,protected_names:protectedNames};
}
