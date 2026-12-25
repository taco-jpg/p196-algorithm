/* Pure metadata comparison only. No freezer, runtime, target, archive, or network calls. */
function(input) {
 const counts={};let total=0;
 function need(ok,group,message){counts[group]=(counts[group]||0)+1;total++;if(!ok)throw Error(group+": "+message);}
 const {baseline,requirements,layout,plan,hosted,compiled,inventory,depth,sourceFiles,compileFiles}=input;
 const root="/workspace/scratch/41adaf5a294f",d=root+"/profile_reach_loop_cut/first_compile",g=d+"/official_gate";
 const dest=new Map(requirements.destinations.map(r=>[r.path,r]));
 need(dest.size===requirements.destinations.length&&dest.size===1332,"counts","unique restoration paths");
 need(Object.keys(requirements.contents).length===844,"counts","payload count");
 need(baseline.destinations.length===1040&&Object.keys(baseline.contents).length===695,"counts","original boundary");
 for(const row of baseline.destinations)need(JSON.stringify(row)===JSON.stringify(dest.get(row.path)),"original_paths",row.path);
 for(const[key,row]of Object.entries(baseline.contents))need(JSON.stringify(row)===JSON.stringify(requirements.contents[key]),"original_payloads",key);
 for(const[path,row]of Object.entries(layout.aliases)){const actual=dest.get(path);need(actual&&actual.sha256===row.sha256&&actual.bytes===row.bytes,"literal_aliases",path);}
 for(const row of layout.same_packet_integrity_inputs)need(dest.has(row.destination),"same_packet_inputs",row.destination);
 const original=compiled.protected_inputs_before;
 need(Object.keys(original).length===1041&&JSON.stringify(original)===JSON.stringify(compiled.protected_inputs_after),"compile_map","genuine original before/after");
 for(const[path,hash]of Object.entries(original))need(dest.get(path)?.sha256===hash,"compile_protections",path);
 for(const[path,hash]of Object.entries(depth.protected_inputs)){const full=path.startsWith("/")?path:root+"/"+path;need(dest.get(full)?.sha256===hash,"depth_protections",path);}
 need(Object.keys(depth.protected_inputs).length===1188,"counts","original Depth map");
 const strict=plan.files;
 need(Object.keys(strict).length===1331,"counts","strict file count");
 for(const[path,pin]of Object.entries(strict)){const row=dest.get(root+"/"+path);need(row&&row.sha256===pin.sha256&&row.bytes===pin.bytes,"strict_files",path);}
 const expected=Object.fromEntries(Object.entries(strict).map(([p,v])=>[p,v.sha256]));
 const allowed={};
 for(const row of inventory.modules){
  need(row.module!=="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut","imports","no target import");
  const sp=root+"/"+row.source,op=root+"/"+row.object;
  need(dest.get(sp)?.sha256===row.source_sha256&&dest.get(op)?.sha256===row.object_sha256,"import_pairs",row.module);
  allowed[row.module]={source:row.source_sha256,object:row.object_sha256};
  expected[sp]=row.source_sha256;expected[op]=row.object_sha256;
 }
 const sorted=x=>Object.fromEntries(Object.entries(x).sort(([a],[b])=>a<b?-1:a>b?1:0));
 need(Object.keys(allowed).length===80&&JSON.stringify(sorted(allowed))===JSON.stringify(plan.accepted_module_pins),"imports","actual 80 accepted identities");
 need(Object.keys(expected).length===1491,"counts","full relative plus absolute protection map");
 need(Object.keys(plan.closures.ProfileReachLoopCut).length===81,"counts","closure");
 need(hosted.official_plan_files===1331&&hosted.actual_official_expected_protection_entries===1491&&hosted.protected_paths===1332,"counts","hosted scope");
 need(hosted.module_count===1&&hosted.endpoint_count===1&&hosted.endpoints.length===1,"counts","one owned endpoint");
 need(hosted.endpoints[0]===plan.modules[0].namespace+"."+plan.modules[0].endpoints[0],"endpoint","qualified actual endpoint");
 need(hosted.object_sha256===compiled.object_sha256&&hosted.object_bytes===182928,"original_object","same genuine object");
 need(requirements.new_runtime_destination===d+"/hosted_official_runtime"&&!requirements.destinations.some(x=>x.path===requirements.new_runtime_destination||x.path.startsWith(requirements.new_runtime_destination+"/")),"runtime","fresh runtime disjoint");
 need(dest.get(d+"/hosted_runtime/NATIVE_RUNTIME_READY.json")?.sha256==="848cd133ad08c6d16084798a208a687261a665f102573422acf31e26d21efafe","runtime","original READY retained");
 need(Object.keys(compileFiles).length===47,"counts","original compile preparation paths");
 for(const[path,row]of Object.entries(compileFiles))need(row.git_blob&&/^[a-f0-9]{40}$/.test(row.git_blob)&&/^[a-f0-9]{64}$/.test(row.sha256),"compile_source_inventory",path);
 const coordinator=sourceFiles["run_first_official.py"].raw,restorer=sourceFiles["restore_inputs.py"].raw,workflow=sourceFiles["workflow.yml.draft"].raw,printer=sourceFiles["print_retained_diagnostics.py"].raw;
 need(coordinator.includes("lean-4.19.0-linux/bin/lean")&&!coordinator.includes("__HOSTED_PLAN_SHA__"),"source_binding","actual toolchain and hosted pin");
 need(coordinator.includes("plan['official_plan_files'] + 160")&&coordinator.includes("invocation['fresh_endpoint_audits'] == 1"),"source_binding","complete evidence counts");
 need(restorer.includes("== 1332 and len(contents) == 844")&&restorer.includes("EXACT_1332_SOURCE_BOUND_INPUTS_RESTORED"),"source_binding","exact restoration counts");
 need(restorer.includes("except urllib.error.HTTPError as error:")&&restorer.includes("'HTTP_ERROR_NOT_RETRIED'")&&restorer.includes("range(1, 4)"),"source_binding","accepted bounded transport");
 need(workflow.includes("hosted_first_official/*.log")&&restorer.includes("'git_blob_transport_attempts.log'"),"source_binding","entire trace retained");
 need(printer.includes("'imported_axiom_source'"),"source_binding","original imported audit source exported");
 return {schema:"p196-loop-cut-hosted-first-official-metadata-validation-v1",status:"PASS_SOURCE_METADATA_ONLY",total_checks:total,groups:counts,original_paths:1040,original_payloads:695,restored_paths:1332,strict_plan_files:1331,expected_official_keys:1491,accepted_imports:80,closure:81,one_target_one_endpoint:true,original_ready_retained:true,fresh_runtime_disjoint:true,source_freezer_calls:0,restoration_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0,original_archive_reads:0};
}
