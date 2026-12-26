function finalizeSuffixThreePayload(I, assembled) {
 const P=pinText,J=v=>JSON.stringify(v,null,2)+"\n",b=I.baseline;
 const files={...assembled.files},refs={...assembled.refs},checks=[...assembled.checks];
 const check=(name,pass,evidence)=>{checks.push({name,passed:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name)};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 files["suffix3/ACTUAL_ADMISSION_OWNER_BINDING.json"]=J(I.admission_owner_binding);
 check("Genuine admission primary is retained",I.admission_owner_binding.commit==="ee4dfb234507c43ac1dc2dddc8716d7a3c4ac318"&&I.admission_owner_binding.body_full_readback_exact===true);
 const forced=new Set(["AUTHOR_STATIC_CHECKS.json","CONTROLLER_DELTA.json","payload_manifest.json"]),retention=[];
 for(const [path,raw]of Object.entries(b.payload_files)){
  const changed=files[path]!==raw||forced.has(path),dest=changed?"history/physical4-r2-prefix1/"+path:path;
  if(changed){if(dest in files)throw Error("History collision "+dest);files[dest]=raw}
  check("Exact original body retained: "+path,files[dest]===raw);
  retention.push({path,retained_at:dest,pin:P(raw),unchanged_current:!changed});
 }
 files["suffix3/ORIGINAL_BODY_RETENTION.json"]=J({schema:"p196-physical4-r2-all230-body-retention-v1",baseline_candidate:"884f6d51c1f106dbb0c8ba17a7096813020dd21c",baseline_payload_tree:b.payload_tree.root,count:230,all_preserved:true,files:retention});
 function tracked(beforeRaw,recipe){
  const before=recipe.before,after=recipe.after;
  if(typeof before!=="string"||typeof after!=="string"||before==="")throw Error("Literal recipe malformed");
  const beforeOffsets=[];let at=0;
  while(true){const p=beforeRaw.indexOf(before,at);if(p<0)break;beforeOffsets.push(p);at=p+before.length}
  check("Exact recipe count: "+recipe.label,beforeOffsets.length===recipe.count);
  const raw=beforeRaw.split(before).join(after),afterOffsets=beforeOffsets.map((p,i)=>p+i*(after.length-before.length));
  let inverse=raw;for(let i=afterOffsets.length-1;i>=0;i--){const p=afterOffsets[i];check("Exact inverse span: "+recipe.label+" "+i,inverse.slice(p,p+after.length)===after);inverse=inverse.slice(0,p)+before+inverse.slice(p+after.length)}
  check("Exact full inverse: "+recipe.label,inverse===beforeRaw);
  return{raw,recipe:{...recipe,input:P(beforeRaw),output:P(raw),before_offsets_utf16:beforeOffsets,after_offsets_utf16:afterOffsets}};
 }
 let prefix=I.tenseven_prefix_adapter_raw;const prefixRecipes=[];
 for(const recipe of assembled.prefix.recipes){const r=tracked(prefix,recipe);prefix=r.raw;prefixRecipes.push(r.recipe)}
 check("Complete prefix derivation reproduces emitted source",prefix===files["physical4_prefix_binding.py"]);
 const replayControl={...assembled.sourcePart.files},controlRecipes=[];
 for(const recipe of assembled.current.controlRecipes){const r=tracked(replayControl[recipe.path],recipe);replayControl[recipe.path]=r.raw;controlRecipes.push(r.recipe)}
 for(const path of [...new Set(controlRecipes.map(x=>x.path))])check("Whole control derived exact: "+path,replayControl[path]===files[path]);
 const supportStart={...replayControl},supportRecipes=[];
 for(const recipe of assembled.current.supportRecipes){const r=tracked(supportStart[recipe.path],recipe);supportStart[recipe.path]=r.raw;supportRecipes.push(r.recipe)}
 for(const path of [...new Set(supportRecipes.map(x=>x.path))])check("Whole support derived exact: "+path,supportStart[path]===files[path]);
 const sourceRecipes=[];
 for(const recipe of assembled.sourcePart.recipes){
  if(recipe.path==="input.pending.json")continue;
  if(recipe.path==="source_authority_binding.py"||recipe.path.startsWith("sources/")){
   const a=recipe.before_text,z=recipe.after_text;let start=0;while(start<Math.min(a.length,z.length)&&a[start]===z[start])start++;
   let tail=0;while(tail<Math.min(a.length-start,z.length-start)&&a[a.length-1-tail]===z[z.length-1-tail])tail++;
   const before=a.slice(start,a.length-tail),after=z.slice(start,z.length-tail);
   check("Exact source delta reconstruction: "+recipe.label,a.slice(0,start)+after+a.slice(start+before.length)===z);
   check("Exact source inverse reconstruction: "+recipe.label,z.slice(0,start)+before+z.slice(start+after.length)===a);
   sourceRecipes.push({path:recipe.path,label:recipe.label,kind:"exact_offset_utf16",offset:start,before,after,input:recipe.before,output:recipe.after});
  }else{
   const previous=retention.find(x=>x.path===recipe.path);
   sourceRecipes.push({path:recipe.path,label:recipe.label,kind:"whole_file_by_retained_body",before:recipe.before,after:recipe.after,before_path:previous?previous.retained_at:null,after_path:recipe.path});
   check("Current source authority full body: "+recipe.path,files[recipe.path]===recipe.after_text);
   if(previous)check("Prior source authority full body: "+recipe.path,files[previous.retained_at]===recipe.before_text);
  }
 }
 for(const [name,raw]of Object.entries(I.construction_programs))files["construction/"+name]=raw;
 files["construction/INPUT_MANIFEST.json"]=J(I.construction_input_manifest);
 files["suffix3/PREPARATION_MODEL.json"]=J({control:assembled.prepared.control,staged:assembled.prepared.staged,source_receipt:assembled.prepared.source_receipt,accepted_context_receipt:assembled.prepared.accepted_context_receipt,copy_receipt_projection:assembled.prepared.copy_receipt_projection,prefix_validation:assembled.prepared.prefix_validation,prefix_copy:assembled.prepared.prefix_copy});
 const delta={schema:"p196-physical4-suffix-three-exact-controller-delta-v1",baseline_actual_candidate:"884f6d51c1f106dbb0c8ba17a7096813020dd21c",baseline_payload_tree:b.payload_tree.root,required_primary:"ee4dfb234507c43ac1dc2dddc8716d7a3c4ac318",expected_existing_branch_head:"884f6d51c1f106dbb0c8ba17a7096813020dd21c",original4_full8_context_preserved:true,current_scope:assembled.current.scope,
  source_recipes:sourceRecipes,control_recipes:controlRecipes,support_recipes:supportRecipes,prefix_adapter_recipes:prefixRecipes,
  original_source_adapter: P(b.payload_files["source_authority_binding.py"]),current_source_adapter:P(files["source_authority_binding.py"]),
  original_prefix_adapter:P(I.tenseven_prefix_adapter_raw),current_prefix_adapter:P(files["physical4_prefix_binding.py"]),
  source_admission:assembled.context.spec.root_admission,independent_prefix_review:assembled.context.spec.independent_review,
  current_source_reviews:assembled.current.authority.modules.map(x=>({module:x.module,review:x.reviews[0].pin})),
  old3_adapter_whole_unchanged:true,native_dispatch_bytes:686,native_engine_stage_bytes:2118,
  actual_python_report:P(I.python_report_raw),protected_existing_functions:70,
  no_current_native_or_provider_original_or_ref_action:true,
  root_review_outside_payload:true};
 files["CONTROLLER_DELTA.json"]=J(delta);
 const findings=[
  "Only three remaining modules execute: EightOne R1, FourNineInlet and SevenFiveReturn; all6 complete endpoints remain literal.",
  "MirroredNext is copied from genuine Root-admitted original prefix1, never compiled or replayed by this gate.",
  "Original4/full8/old3 failed context and all46 exact/31 absent exported members remain intact.",
  "Every original53 custody file is retained; the large original log and binary are genuine Git references, with no new acquisition.",
  "The actual Root7a754 admission is distinct from independent peer482+22; both exact bodies are required.",
  "Original UTF-8 prepared and ASCII-escaped run controls remain different raw bodies with equal parsed metadata.",
  "EightOne changes only the reviewed33-byte zero-add normalization; both later source bodies and all full audits remain exact.",
  "Exactly3 current source-review records are active; all historical full reviews remain preserved.",
  "All230 baseline bodies are retained in their current locations or explicit history.",
  "The only source-adapter changes are current3/full6/review3 scope; no source-policy relaxation.",
  "Prefix restoration validates the original old3, empty earlier prefix, three actual stages, full types and same object.",
  "Failed EightOne and the unattempted final2 receive no admission through the prefix adapter.",
  "Five original binary/trace descriptors are explicit local author fixtures, not fabricated object bodies.",
  "The unchanged hosted fetch/pin path verifies real accepted bytes before any new proof execution.",
  "Real Python255 validates AST, source contracts, original contexts, Root admission and exact serialization.",
  "The author-only AST run_stage terminal-LF harness correction is preserved; emitted code was unchanged.",
  "Python Path-component ordering is reproduced exactly, preserving the previously corrected sorting contract.",
  "The native686 dispatch, engine2118 stage implementation, runtime, source policy and8GiB/1200s/j1 limits are unchanged.",
  "All70 protected existing function bodies are byte-identical; changed data/scope paths have exact inverse recipes.",
  "The new prefix adapter performs only data validation and copying; it has no process or network API.",
  "The exporter retains65 fixed literal current entries; complete original77-entry custody remains in history.",
  "Root exclusively owns candidate publication, activation and original intake; this proposal has no ref or native action.",
  "The minimal future paired-U bridge is outside this suffix gate and remains separately pending supplier acceptance."
 ];
 const report={schema:"p196-physical4-suffix3-author-controller-check-v1",status:"PASS_AUTHOR_STATIC_AND_REAL_PYTHON_DATA_CHECKS_READY_FOR_INDEPENDENT_REVIEW",controller_author:"/root/support_witness_lean",baseline_authorship:"The same agent authored Physical4 R2 and independently reviewed the current EightOne repair; the new controller requires a separate independent reviewer.",scope:assembled.current.scope,check_count:checks.length,checks,failure_count:0,finding_count:findings.length,findings,prepared_control:P(assembled.prepared.raw),real_python:{report:P(I.python_report_raw),checks:255,protected_functions:70,binary_fixtures:5},native_executions:0,provider_original_acquisitions:0,ref_mutations:0};
 files["AUTHOR_STATIC_CHECKS.json"]=J(report);
 const pins=Object.fromEntries(Object.entries(files).filter(([p])=>p!=="payload_manifest.json").map(([p,raw])=>[p,P(raw)]));
 for(const [p,d]of Object.entries(refs)){if(p in pins)throw Error("Inline/ref collision "+p);pins[p]={bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}}
 const manifest={schema:"p196-physical-four-suffix-three-payload-v1",branch:b.branch,scope:assembled.current.scope,prepared_control:P(assembled.prepared.raw),source_authority:P(files["SOURCE_AUTHORITIES.json"]),accepted_context_authority:P(files["ACCEPTED_CONTEXTS.json"]),accepted_prefix_authority:P(files["ACCEPTED_PREFIX.json"]),files:pins};
 files["payload_manifest.json"]=J(manifest);pins["payload_manifest.json"]=P(files["payload_manifest.json"]);
 const tree=computeGitTrees(pins);
 const workflow=files["workflow.template.yml"].replaceAll("__PAYLOAD_MANIFEST_SHA256__",P(files["payload_manifest.json"]).sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P(assembled.prepared.raw).sha256);
 const baseByPin=new Map(Object.entries(b.payload_pins).map(([p,pin])=>[pin.git_blob,p]));
 const inline={},reused={};
 for(const [path,raw]of Object.entries(files)){
  const p=pins[path],basePath=baseByPin.get(p.git_blob);
  if(basePath!==undefined&&raw===b.payload_files[basePath])reused[path]={...p,commit:"884f6d51c1f106dbb0c8ba17a7096813020dd21c",path:b.controller_directory+"/"+basePath,role:"EXACT_PUBLISHED_BASELINE_BODY"};
  else inline[path]=raw;
 }
 Object.assign(reused,refs);
 const changed=Object.keys(b.payload_files).filter(p=>pins[p].git_blob!==b.payload_pins[p].git_blob).sort();
 const added=Object.keys(pins).filter(p=>!(p in b.payload_files)).sort();
 const proposal={schema:"p196-physical4-suffix3-inactive-controller-proposal-v1",status:"READY_FOR_INDEPENDENT_REVIEW_NO_CANDIDATE",controller_author:"/root/support_witness_lean",
  repository:"taco-jpg/p196-algorithm",candidate:null,root_tree:null,branch:b.branch,workflow_path:b.workflow_path,controller_directory:b.controller_directory,
  required_primary_parent:"ee4dfb234507c43ac1dc2dddc8716d7a3c4ac318",expected_existing_branch_head:"884f6d51c1f106dbb0c8ba17a7096813020dd21c",
  baseline_proposal:I.baseline_proposal_pin,baseline_transfer:I.baseline_transfer_pin,baseline_payload_tree:b.payload_tree.root,
  original_failed_candidate:"884f6d51c1f106dbb0c8ba17a7096813020dd21c",original_custody:assembled.context.spec.custody,actual_prefix_admission:assembled.context.spec.root_admission,
  scope:assembled.current.scope,module_order:assembled.current.moduleOrder,endpoint_counts:[2,2,2],old_module_order:assembled.current.oldOrder,
  files:inline,reused_files:reused,payload_pins:pins,payload_file_count:Object.keys(pins).length,payload_tree:tree,
  manifest:P(files["payload_manifest.json"]),workflow:{content:workflow,...P(workflow)},prepared_control:P(assembled.prepared.raw),prepared_control_raw:assembled.prepared.raw,
  prepared_staged_files:assembled.prepared.staged,author_report:{path:"AUTHOR_STATIC_CHECKS.json",...P(files["AUTHOR_STATIC_CHECKS.json"])},
  actual_python_report:{path:"suffix3/ACTUAL_PYTHON_REPORT.json",...P(I.python_report_raw)},delta:{path:"CONTROLLER_DELTA.json",...P(files["CONTROLLER_DELTA.json"])},
  original_body_retention:{count:230,all_preserved:true,history_copies:retention.filter(x=>!x.unchanged_current).length,unchanged_current:retention.filter(x=>x.unchanged_current).length},
  payload_delta:{changed,added,deleted:[]},new_workflow_revision_installed:false,independent_review_complete:false,
  activation_owner:"/root",original_collection_owner:"/root",native_executions:0,provider_original_acquisitions:0,ref_mutations:0,independent_review_metadata_outside_payload:true};
 return{proposal,files,refs,report,delta,manifest,retention,prepared:assembled.prepared};
}
