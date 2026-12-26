function validateCheckedNumericStandaloneHosted(input, sha256Text) {
  let checks=0;
  const need=(ok,label)=>{checks++;if(!ok)throw new Error(label);};
  const files=input.files,rows=input.rows;
  const J=p=>{need(typeof files[p]==="string","Retained metadata "+p);return JSON.parse(files[p]);};
  const same=(a,b,label)=>need(JSON.stringify(a)===JSON.stringify(b),label);
  const canon=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x===""||x==="."||x==="..");
  need(Object.keys(rows).length<=1800&&Object.keys(files).length<=100,"Bounded metadata packet");
  for(const[p,d]of Object.entries(rows)){
    need(canon(p)&&d.path===p&&/^[0-9a-f]{64}$/.test(d.sha256)&&Number.isInteger(d.bytes)&&d.bytes>=0,"Canonical descriptor "+p);
    if(d.git_blob!==undefined)need(/^[0-9a-f]{40}$/.test(d.git_blob),"Full Git identity "+p);
  }
  for(const[p,t]of Object.entries(files)){
    need(Object.hasOwn(rows,p)&&typeof t==="string","Named raw source "+p);
    const h=sha256Text(t);need(h.sha256===rows[p].sha256&&h.bytes===rows[p].bytes,"Raw identity "+p);
  }
  need(Object.keys(input.checkpoint_rows).length===230,"All original checkpoint paths");
  for(const[p,d]of Object.entries(input.checkpoint_rows)){
    const n=rows[p];need(n&&n.sha256===d.sha256&&n.bytes===d.bytes&&n.git_blob===d.git_blob,"Unchanged checkpoint "+p);
  }
  const adopted=J("validation/source_data_result.json");
  need(adopted.status==="PASS_ACTUAL_DEPENDENCY_DATA_BOUNDARY_ONLY"&&adopted.checks_passed===35375&&adopted.named_literal_selectors===262&&adopted.accepted_dependencies===87&&adopted.target_closure===88&&adopted.protected_paths===2760&&adopted.distinct_payloads===1564,"Completed data validation adopted");
  for(const k of ["subject_evaluations","AST_calls","compiler_calls","checker_calls","original_log_reads","archive_reads","proof_calls","restoration_calls","activation_calls"])need(adopted[k]===0,"Adopted metadata-only boundary "+k);
  function inverse(parent,output,d,label){
    need(d.forward_exact===true&&d.inverse_exact===true&&d.subject_calls===0,"Inverse flags "+label);
    const p=sha256Text(parent),q=sha256Text(output);
    need(p.sha256===d.parent_sha256&&p.bytes===d.parent_bytes&&q.sha256===d.output_sha256&&q.bytes===d.output_bytes,"Derivative endpoint "+label);
    need(Array.isArray(d.operations)&&d.operations.length<=50&&d.operation_count===d.operations.length,"Bounded operations "+label);
    let t=parent,n=0;
    for(const o of d.operations){
      need(o.from.length>0&&sha256Text(t).sha256===o.input_sha256,"Literal input "+label);
      const ps=[];let start=0,f;
      while((f=t.indexOf(o.from,start))!==-1){ps.push(f);start=f+o.from.length;need(ps.length<=50,"Bounded occurrences");}
      need(ps.length===o.count,"Occurrence count "+label);same(ps,o.positions_in_input,"Input offsets "+label);
      same(ps.map((v,i)=>v+i*(o.to.length-o.from.length)),o.positions_in_output,"Output offsets "+label);
      t=t.split(o.from).join(o.to);need(sha256Text(t).sha256===o.output_sha256,"Literal output "+label);n+=o.count;
    }
    need(t===output&&n===d.replacement_count,"Exact forward "+label);
    for(const o of [...d.operations].reverse()){
      need(sha256Text(t).sha256===o.output_sha256,"Inverse input "+label);
      for(const p of [...o.positions_in_output].reverse()){need(t.slice(p,p+o.to.length)===o.to,"Inverse text "+label);t=t.slice(0,p)+o.from+t.slice(p+o.to.length);}
      need(sha256Text(t).sha256===o.input_sha256,"Inverse output "+label);
    }
    need(t===parent,"Exact parent "+label);return[d.operation_count,n];
  }
  const restorer=files["restore_inputs.py"],coordinator=files["run_first_compile.py"],parentRestorer=files["reference/checkout_transport_parent/restore_inputs.py"];
  same(inverse(parentRestorer,restorer,J("derivations/restore_inputs.py.json"),"restorer"),[17,21],"Only stage1 transport literals");
  same(inverse(files["run_first_compile.py.template"],coordinator,J("derivations/run_first_compile.py.json"),"coordinator"),[3,3],"Only HTTP observation and plan binding");
  const req=J("requirements.json"),index=J("checkout_payload_index.json"),ct=J("checkout_transport_contract.json");
  need(req.required_paths===2760&&req.destinations.length===2760&&req.distinct_payloads===1564&&Object.keys(req.contents).length===1564&&req.accepted_dependencies===87&&req.target_closure===88,"Exact unchanged restoration scope");
  const expected=new Map(),direct=new Set();let directRows=0,directBytes=0,nestedUses=0;
  function include(r){
    need(r.repository==="taco-jpg/p196-algorithm"&&/^[0-9a-f]{40}$/.test(r.blob)&&/^[0-9a-f]{64}$/.test(r.sha256)&&Number.isInteger(r.bytes)&&r.bytes>=0&&r.bytes<=5361593,"Canonical original payload");
    const d={sha256:r.sha256,git_blob:r.blob,bytes:r.bytes};
    if(expected.has(r.sha256))same(expected.get(r.sha256),d,"Repeated original payload");
    expected.set(r.sha256,d);
  }
  for(const r of Object.values(req.contents)){
    if(r.kind==="git_blob"){include(r);direct.add(r.sha256);directRows++;directBytes+=r.bytes;}
    else if(["gzip_decode","zip_member","base64_zip_member"].includes(r.kind)){include(r.carrier);nestedUses++;}
    else need(["artifact_member","runtime_manifest_field"].includes(r.kind),"Only original locator kinds");
  }
  need(index.schema==="p196-checked-numeric-characterization-checkout-payload-index-v1"&&index.repository==="taco-jpg/p196-algorithm"&&index.relative_directory==="checkout_payloads"&&index.git_tree==="e3398e3caff1ddf879a659f5402767eabe3fbb61","Exact checkout index");
  need(index.origin_requirements.sha256===rows["requirements.json"].sha256&&index.origin_requirements.git_blob===rows["requirements.json"].git_blob&&index.origin_requirements.bytes===rows["requirements.json"].bytes,"Exact original requirements");
  need(index.entries.length===index.entry_count&&index.entry_count===1451&&expected.size===1451,"Every original direct and nested payload");
  const seen=new Set(),tree=new Map(input.checkout_tree_entries.map(x=>[x.path,x]));
  need(tree.size===1451&&input.checkout_tree_entries.length===1451,"Existing immutable subtree");
  for(const e of index.entries){
    same(Object.keys(e).sort(),["bytes","git_blob","sha256"],"Exact entry shape");
    need(!seen.has(e.sha256),"Unique entry");seen.add(e.sha256);same(e,expected.get(e.sha256),"Original payload entry");
    const d=rows["checkout_payloads/"+e.sha256],t=tree.get(e.sha256);
    need(d&&d.git_blob===e.git_blob&&d.sha256===e.sha256&&d.bytes===e.bytes,"Manifest payload link");
    need(t&&t.type==="blob"&&t.mode==="100644"&&t.sha===e.git_blob&&t.size===e.bytes,"Existing Git link identity");
  }
  need(index.total_payload_bytes===index.entries.reduce((n,x)=>n+x.bytes,0)&&index.total_payload_bytes===107658277&&index.maximum_payload_bytes===Math.max(...index.entries.map(x=>x.bytes))&&index.maximum_payload_bytes===5361593,"Exact checkout byte bounds");
  need(index.direct_content_rows===directRows&&directRows===1445&&index.direct_content_bytes===directBytes&&directBytes===107097478&&index.nested_carrier_rows===nestedUses&&nestedUses===13&&index.additional_distinct_nested_carriers===index.entries.length-direct.size&&index.additional_distinct_nested_carriers===6,"Complete nested carriers");
  need(ct.schema==="p196-immutable-checkout-restoration-contract-v1"&&ct.accepted_dependency_modules===87&&ct.complete_target_closure===88&&ct.module_count===1&&ct.endpoint_count===1&&ct.source_bytes===3644,"Transport scope");
  need(ct.checkout.git_tree===index.git_tree&&ct.checkout.unique_payloads===1451&&ct.checkout.total_bytes===107658277&&ct.checkout.max_file_bytes===5361593&&ct.checkout.index.sha256===rows["checkout_payload_index.json"].sha256&&ct.checkout.index.bytes===rows["checkout_payload_index.json"].bytes,"Contract index binding");
  need(ct.original_records.destinations===2760&&ct.original_records.distinct_payload_locators===1564&&ct.original_records.changed_records===0&&ct.current_records.destinations===2760&&ct.current_records.distinct_payload_locators===1564&&ct.current_records.added_destinations===0,"No changed restoration row");
  const plan=J("plan.json"),inputs=J("compile_source/harness/execution_inputs.json"),inv=J("compile_source/harness/import_inventory.json"),ep=J("compile_source/harness/endpoint_plan.json"),binding=J("dependency_binding.json"),contracts=J("acceptance_contracts.json");
  const M="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCheckedNumericCharacterization",D="/workspace/scratch/41adaf5a294f/profile_checked_numeric_characterization/first_compile";
  need(plan.schema==="p196-profile-checked-numeric-characterization-hosted-first-compile-plan-v1"&&plan.status==="BOUND_ACTUAL_STAGE0_FULL_FIRST_COMPILE_PENDING_ACTIVATION"&&plan.module===M&&plan.module_count===1&&plan.endpoint_count===1&&plan.accepted_dependencies===87&&plan.target_closure===88&&plan.protected_paths===2760&&plan.distinct_payloads===1564,"Standalone new target scope");
  need(plan.source_sha256==="d14839a1c529d46013be4b88906168817ccdeca73291a308c0f990feab91ced2"&&plan.source_bytes===3644&&rows["compile_source/ProfileCheckedNumericCharacterization.lean.txt"].sha256===plan.source_sha256,"Unchanged reviewed mathematical source");
  const links={workflow_sha256:"workflow.yml.draft",source_api_review_sha256:"compile_source/independent_source_API_review.json",source_preparation_review_sha256:"history/independent_source_api_review.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",compile_contract_sha256:"compile_source/first_compile_contract.json",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",runtime_restorer_sha256:"helpers/restore_runtime_portable.py",artifact_downloader_sha256:"helpers/download_bootstrap_artifacts.py",source_api_adoption_sha256:"historical_source_api_adoption.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json"};
  for(const[k,p]of Object.entries(links))need(plan[k]===rows[p].sha256,"Named raw file binding "+k);
  need(plan.checkout_payload_tree===index.git_tree&&plan.checkout_payload_count===1451&&plan.checkout_payload_bytes===107658277,"Plan checkout scope");
  const inputMap={};
  for(const r of inputs.protected_files){need(!Object.hasOwn(inputMap,r.path),"Unique protected path");inputMap[r.path]={sha256:r.sha256,bytes:r.bytes};}
  need(Object.keys(inputMap).length===2760,"Exact protected count");
  for(const r of req.destinations){const p=inputMap[r.path],c=req.contents[r.content_key];need(p&&p.sha256===r.sha256&&p.bytes===r.bytes&&r.sha256===r.content_key&&c.sha256===r.sha256&&c.bytes===r.bytes,"Inputs equal original restoration");}
  need(req.new_runtime_destination===D+"/hosted_runtime"&&!Object.keys(inputMap).some(p=>p.startsWith(D+"/hosted_runtime/")),"Fresh runtime path disjoint");
  const target="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+M.replaceAll(".","/");
  need(!inputMap[target+".lean"]&&!inputMap[target+".olean"],"Target source and object absent before installation");
  need(inv.module===M&&inv.modules.length===87&&inv.accepted_dependency_modules===87&&inv.prospective_total_module_closure===88,"Exact accepted inventory");
  const byName=Object.fromEntries(inv.modules.map(x=>[x.module,x]));need(Object.keys(byName).length===87,"Unique accepted modules");
  const reached=new Set(),queue=[...inv.direct_p196_imports];
  while(queue.length){const name=queue.pop();if(reached.has(name))continue;need(byName[name]&&name!==M,"Only accepted imports");reached.add(name);queue.push(...byName[name].direct_p196_imports);need(reached.size<=87&&queue.length<=1000,"Bounded graph");}
  need(reached.size===87,"Complete import closure");
  same(inv.direct_p196_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactCertificateCompleteness"],"Exact accepted stage0 import");
  for(const r of inv.modules){for(const role of ["source","object"]){const p=inputMap["/workspace/scratch/41adaf5a294f/"+r[role]];need(p&&p.sha256===r[role+"_sha256"]&&p.bytes===r[role+"_bytes"],"Original accepted pair protected");}}
  need(plan.compile_source_files.length===7,"Seven new source preparation files");
  for(const r of plan.compile_source_files){const p=rows["compile_source/"+r.path];need(p&&p.sha256===r.sha256&&p.bytes===r.bytes,"Exact installation source");}
  same(plan.endpoints,contracts.target.endpoints,"Exact ordered endpoint");
  need(ep.accepted_dependency_count===87&&ep.prospective_closure===88&&ep.pending_dependency_modules.length===0,"No mathematical dependency pending");
  need(plan.hosted_target_compile_limit===1&&plan.official_replays===0&&plan.old_import_compiles===0&&plan.old_proof_replays===0&&plan.stage0_source_recompiles===0&&plan.stage0_official_replays===0&&plan.stage0_original_intake_calls===0&&!plan.consumed_original_batch_reused,"Only one new strict compile planned");
  need(plan.first_timeout_seconds===60&&plan.address_space_limit_bytes===8589934592&&plan.lean_threads===1&&plan.stack_kib===262144,"Unchanged strict limits");
  for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])need(plan[k]===null,"Actual target slot unbound "+k);
  function definition(text,name){
    const lines=text.split("\n"),re=new RegExp("^\\s*def "+name+"\\(");
    const start=lines.findIndex(x=>re.test(x));need(start>=0,"Definition exists "+name);
    const indent=lines[start].length-lines[start].trimStart().length;let stop=start+1;
    while(stop<lines.length){if(lines[stop].trim()&&lines[stop].length-lines[stop].trimStart().length<=indent)break;stop++;}
    return lines.slice(start,stop).join("\n");
  }
  const helperRows=[];
  for(const name of ["need","digest","checked","dump","safe_name","redirect_request","__init__","stream_file","zip_handle","zip_member","payload","download_artifacts"]){
    const a=definition(parentRestorer,name),b=definition(restorer,name);need(a===b,"Unchanged transport helper "+name);
    helperRows.push({scope:"restorer",name,...sha256Text(b)});
  }
  for(const name of ["need","digest","checked","dump","load_json","safe_relative","redirect_request","imported","old_snapshot","installed_closure","copy_exact","context","sanitized_environment","child","validate_receipt","execute"]){
    const a=definition(files["run_first_compile.py.template"],name),b=definition(coordinator,name);need(a===b,"Unchanged coordinator helper "+name);
    helperRows.push({scope:"coordinator",name,...sha256Text(b)});
  }
  const api=definition(coordinator,"api"),apiParent=definition(files["reference/checkout_transport_parent/run_first_compile.py"],"api");
  need(api===apiParent,"Exact reviewed bounded HTTP-error helper");
  need(api.includes("error.read(4096)")&&api.includes("message[:500]")&&api.includes("error.p196_http_metadata = metadata")&&
    api.includes("X-RateLimit-Remaining")&&api.includes("Retry-After")&&api.includes("message.replace(token, '<redacted>')")&&
    api.includes("NoRedirect"),"Bounded same-request provider observation");
  const blob=definition(restorer,"blob");
  need(!blob.includes("urllib")&&!blob.includes("opener")&&blob.includes("os.O_NOFOLLOW")&&blob.includes("stat.S_ISREG")&&
    blob.includes("git_h.hexdigest() == row['blob']")&&blob.includes("incoming.read(min(1 << 20, row['bytes'] - count + 1))")&&
    blob.includes("maximum_attempts': 1")&&blob.includes("network_fallback': False"),"Exact local bounded payload copy");
  need(coordinator.includes("'provider_http_failure': getattr(error, 'p196_http_metadata', None)")&&
    coordinator.includes("'no_automatic_retry': True"),"Safe retained failure observation without retry");
  const constants={REQUIREMENTS_SHA:rows["requirements.json"].sha256,CHECKOUT_INDEX_SHA:rows["checkout_payload_index.json"].sha256,
    ORIGINAL_REQUIREMENTS_SHA:rows["requirements.json"].sha256,DOWNLOADER_SHA:rows["helpers/download_bootstrap_artifacts.py"].sha256,
    RUNTIME_RESTORER_SHA:rows["helpers/restore_runtime_portable.py"].sha256};
  const actualConstants=[...restorer.matchAll(/^([A-Z_]+) = '([0-9a-f]{64})'$/gm)];
  need(actualConstants.length===5,"All restorer digest constants enumerated");
  for(const m of actualConstants)need(Object.hasOwn(constants,m[1])&&constants[m[1]]===m[2],"Named raw-file constant "+m[1]);
  need(restorer.includes("CHECKOUT_INDEX_BYTES = "+rows["checkout_payload_index.json"].bytes)&&
    restorer.includes("CHECKOUT_TREE = '"+index.git_tree+"'")&&coordinator.includes("PLAN_SHA = '"+rows["plan.json"].sha256+"'"),"Remaining source metadata constants");
  need(restorer.includes("STATE = ROOT / 'profile_checked_numeric_characterization/first_compile/hosted_first_compile'")&&
    restorer.includes("destination = ROOT / 'profile_checked_numeric_characterization/first_compile/hosted_runtime'"),"Fresh exact restoration paths");
  const wf=files["workflow.yml.draft"],stdout=J("stdout_export_contract.json");
  need(wf===input.workflow_checkpoint_raw&&wf.includes("branches: ["+plan.branch+"]")&&wf.includes("contents: read")&&
    wf.includes("actions: read")&&wf.includes("persist-credentials: false")&&wf.includes("fetch-depth: 2"),"Unchanged owning checkout workflow");
  need(wf.includes(plan.package)&&wf.includes("hosted_first_compile/*.log")&&wf.includes("if: always()")&&
    wf.includes('python3 -B -E "$PACKAGE/print_retained_diagnostics.py" --package "$PACKAGE"'),"Original trace and bounded stdout retained");
  need(stdout.files_planned===23&&stdout.fixed_roles.length===23&&stdout.maximum_file_bytes===4194304&&
    stdout.maximum_total_bytes===16777216&&stdout.chunk_bytes===3072&&stdout.producer_sha256===rows["print_retained_diagnostics.py"].sha256,"Bounded exact unchanged producer");
  need(plan.stdout_diagnostic.sha256===stdout.producer_sha256&&plan.stdout_diagnostic.fixed_paths===23&&
    plan.stdout_diagnostic.maximum_file_bytes===stdout.maximum_file_bytes&&plan.stdout_diagnostic.maximum_total_bytes===stdout.maximum_total_bytes,"Producer plan binding");
  const fixtures={plan,inventory:inv,inputs,index,requirements:req,parent_inventory:J("history/parent_source_inventory.json")},selectors=[];
  const selector=/\b([a-z_][a-z_0-9]*)(\[(?:'[^'\r\n]+'|\d+)\](?:\[(?:'[^'\r\n]+'|\d+)\])*)/g;
  for(const[path,text]of [["restore_inputs.py",restorer],["run_first_compile.py",coordinator]]){
    selector.lastIndex=0;let m;while((m=selector.exec(text))){
      if(!Object.hasOwn(fixtures,m[1]))continue;
      const ks=[...m[2].matchAll(/\[(?:'([^']+)'|(\d+))\]/g)].map(x=>x[1]===undefined?Number(x[2]):x[1]);let v=fixtures[m[1]];
      for(const k of ks){need(v!==null&&typeof v==="object"&&Object.hasOwn(v,k),"Consumed JSON selector "+path+":"+m[0]);v=v[k];}
      selectors.push({path,offset:m.index,root:m[1],keys:ks,type:v===null?"null":Array.isArray(v)?"array":typeof v});
    }
  }
  const methodPeer=J("reference/independent_checkout_transport_source_review.json"),decoderPeer=J("reference/independent_decoder_source_review.json"),decoderManifest=J("reference/inert_decoder_source_manifest.json");
  need(methodPeer.status==="PASS_PROFILE_ORIGINAL_NUMERIC_EXTENSION_HOSTED_FIRST_COMPILE_PACKET"&&methodPeer.transport_status==="PASS_PROFILE_ORIGINAL_NUMERIC_EXTENSION_IMMUTABLE_CHECKOUT_RESTORATION_SOURCE"&&methodPeer.reviewed_commit==="b4e343b50efc5f5aebb46c6f604985a1163100ca"&&methodPeer.all_checks_pass===true&&methodPeer.source_only===true&&methodPeer.execution_authorized===false,"Genuine independent checkout-method review");
  need(methodPeer.restorer_sha256===rows["reference/checkout_transport_parent/restore_inputs.py"].sha256&&methodPeer.coordinator_sha256===rows["reference/checkout_transport_parent/run_first_compile.py"].sha256&&methodPeer.checkout_transport_contract.sha256===rows["reference/checkout_transport_parent/checkout_transport_contract.json"].sha256,"Method peer binds exact parent source");
  need(ct.method_independent_source_review.sha256===rows["reference/independent_checkout_transport_source_review.json"].sha256&&ct.method_independent_source_review.bytes===8972&&ct.method_independent_source_review.status===methodPeer.transport_status,"Genuine method peer copied unchanged");
  same(plan.checkout_restoration_review,ct.method_independent_source_review,"Plan uses actual method peer");
  need(decoderPeer.status==="PASS_PROFILE_CHECKED_NUMERIC_CHARACTERIZATION_OWNED_FIRST_COMPILE_STDOUT_DECODER_SOURCE"&&decoderPeer.reviewed_commit==="b1c7dbd5efd2b2c2cac8601674010fa8d9a6639e"&&decoderPeer.all_checks_pass===true&&decoderPeer.execution_authorized===false,"Genuine independent decoder source review");
  need(decoderPeer.producer_sha256===rows["print_retained_diagnostics.py"].sha256&&decoderPeer.source_manifest_sha256===rows["reference/inert_decoder_source_manifest.json"].sha256&&decoderPeer.fixed_roles===23&&decoderPeer.maximum_file_bytes===4194304&&decoderPeer.maximum_total_bytes===16777216&&decoderPeer.chunk_bytes===3072,"Accepted decoder matches unchanged producer and limits");
  need(decoderManifest.decoder_sha256===decoderPeer.decoder_sha256&&decoderManifest.producer_sha256===decoderPeer.producer_sha256&&decoderManifest.source_only===true&&decoderManifest.execution_authorized===false,"Exact inert decoder source manifest");
  need(plan.owned_stdout_decoder.decoder_sha256===decoderPeer.decoder_sha256&&plan.owned_stdout_decoder.source_review.sha256===rows["reference/independent_decoder_source_review.json"].sha256&&plan.owned_stdout_decoder.actual_binding===null&&plan.owned_stdout_decoder.decoder_invocations===0,"Future original decoder binding remains null");
  need(!Object.hasOwn(rows,"dispatch.json")&&!Object.hasOwn(rows,"independent_hosted_review.json"),"Final execution review and dispatch absent");
  need(!Object.keys(rows).some(x=>x.startsWith(".github/workflows/")),"No activated workflow in source packet");
  return {schema:"p196-checked-numeric-characterization-final-hosted-source-validation-v1",
    status:"PASS_SOURCE_METADATA_ONLY_NO_EXECUTION_AUTHORIZATION",checks_passed:checks,
    adopted_source_data_checks:35375,adopted_source_guard_selectors:262,
    final_consumer_selector_count:selectors.length,final_consumer_selectors:selectors,
    unchanged_helpers:helperRows,unchanged_helper_count:helperRows.length,
    restorer_derivative:{operations:17,replacements:21},coordinator_derivative:{operations:3,replacements:3},
    accepted_dependencies:87,target_closure:88,module_count:1,endpoint_count:1,
    protected_paths:2760,distinct_payloads:1564,checkout_payloads:1451,checkout_total_bytes:107658277,
    maximum_checkout_payload_bytes:5361593,checkout_nested_carrier_uses:13,
    original_checkpoint_paths_retained:230,source_sha256:plan.source_sha256,source_bytes:3644,
    source_data_checkpoint_commit:"67232c20853fb490c5c34a7967a340a2a01a967c",
    method_source_review_sha256:rows["reference/independent_checkout_transport_source_review.json"].sha256,
    decoder_source_review_sha256:rows["reference/independent_decoder_source_review.json"].sha256,
    actual_object:null,actual_compile_receipt:null,subject_evaluations:0,AST_calls:0,
    compiler_calls:0,checker_calls:0,proof_calls:0,restoration_calls:0,decoder_calls:0,
    original_log_reads:0,archive_reads:0,controls:0,native_queries:0,activation_calls:0,
    source_only:true,execution_authorized:false,P196:"UNRESOLVED"};
}
