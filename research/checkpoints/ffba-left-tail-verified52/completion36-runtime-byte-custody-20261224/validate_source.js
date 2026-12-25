function validateCarrier(files,sha256){
 const checks=[];const check=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const inp=JSON.parse(files["inputs.json"]),contract=JSON.parse(files["activation_contract.json"]),src=files["byte_parts.py"],restore=files["restore_runtime_zip.py"],workflow=files["workflow.yml.txt"];
 const pins={"inputs.json":["e72c66b52b157866b4fed49c2a30e5c98b733cd0c01cdf2e28f5957905cad3c3",1877],"byte_parts.py":["cbc18f675d7d785412e049f7a751ea8d97934cab4bb02706a38897595f7f1163",11148],"restore_runtime_zip.py":["e7738ae7cb2e7f9e322aedf9544fe7224081253cf6043afaab38b67cca361671",4250],"pinned_downloader.py":["904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb",19237]};
 for(const[name,[sha,bytes]]of Object.entries(pins)){check("exact_sha:"+name,sha256(files[name])===sha);check("exact_bytes:"+name,files[name].length===bytes);check("workflow_pin:"+name,workflow.includes("'"+name+"':('"+sha+"',"+bytes+")"));}
 for(const[name,body]of Object.entries(files)){check("complete_text:"+name,typeof body==="string"&&body.length>0&&body.endsWith("\n"));check("relative_path:"+name,!name.startsWith("/")&&!name.split("/").includes(".."));if(name.endsWith(".json")){JSON.parse(body);check("json:"+name,true);}}
 check("exact_original_runtime",inp.original.artifact.id===17860608186&&inp.original.artifact.bytes===560416578&&inp.original.artifact.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38");
 check("original_run_head",inp.original.run_id===51818078399&&inp.original.job_id===160198367334&&inp.original.head==="e93ebf8f64f29fc8703b26f482e685a881cb9adc");
 check("declared_branch",contract.branch===inp.activation_branch&&workflow.includes("      - "+inp.activation_branch));
 check("unknowns_null",[contract.actual_head,contract.actual_run_id,contract.actual_job_id,contract.actual_part_artifacts,inp.custody_run_id,inp.custody_job_id,inp.part_artifact_ids].every(x=>x===null));
 check("root_single_activation",contract.activation_owner==="root"&&contract.maximum_branch_creates===1&&contract.maximum_workflow_attempt===1&&contract.maximum_runtime_archive_download_calls_in_job===1);
 check("exact_six_parts",inp.part_bytes===100663296&&inp.expected_parts===6&&5*inp.part_bytes+57100098===inp.original.artifact.bytes);
 check("accepted506_unchanged",inp.accepted_count===506&&!inp.accepted_count_changed&&inp.accepted506_core_sha256==="cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57");
 check("proof_archive_not_requested",inp.original_proof_evidence_artifact.id===17860712870&&!inp.original_proof_evidence_artifact.retrieved_again_by_this_workflow);
 check("unknown_transfer_preserved",inp.known_failed_direct_transfer.calls===1&&inp.known_failed_direct_transfer.status==="UNKNOWN"&&inp.known_failed_direct_transfer.backing_file_id===null&&!inp.known_failed_direct_transfer.retry_performed);
 const allowed=new Set(["argparse","datetime","hashlib","importlib.util","json","os","pathlib","re","time","urllib.error","urllib.request"]);
 for(const[name,body]of [["byte_parts.py",src],["restore_runtime_zip.py",restore]]){
  const imports=[...body.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]).concat([...body.matchAll(/^from ([A-Za-z0-9_.]+) import /gm)].map(m=>m[1]));
  for(const mod of imports)check("allowed_import:"+name+":"+mod,allowed.has(mod));
  for(const token of ["zipfile","tarfile","subprocess","os.system(","os.popen(","extractall(","prepare(","read_intake(","lean4checker"])check("forbidden_absent:"+name+":"+token,!body.includes(token));
 }
 check("one_download_call",(src.match(/module\.download_artifact\(/g)||[]).length===1);
 for(const snippet of ["status == 'DOWNLOADED_EXACT_ZIP'","urllib.request.build_opener(module.SafeRedirect()).open(request, timeout=60)","response.read(1024 * 1024 + 1)","len(raw) <= 1024 * 1024","token = os.environ['P196_GITHUB_TOKEN']","os.environ.get('GITHUB_RUN_ATTEMPT') == '1'","os.environ.get('GITHUB_EVENT_NAME') == 'push'","all(not p.exists() for p in (work, output, parts))","offset == artifact['bytes'] and whole.hexdigest() == artifact['sha256']","source.read(1) == b''","0 < size <= data['part_bytes']","source.read(min(BLOCK, remaining))","pin(path) == {'bytes': row['bytes'], 'sha256': row['sha256']}","restored_size == artifact['bytes'] and restored.hexdigest() == artifact['sha256']","save_json(output / 'report.json', report)"])check("required_source_mechanism:"+snippet,src.includes(snippet));
 for(const field of ["actual['id']","actual['name']","actual['expired']","actual['size_in_bytes']","actual['digest']","actual['workflow_run']['id']","actual['workflow_run']['head_sha']","actual['workflow_run']['head_branch']"])check("actual_identity:"+field,src.includes(field));
 check("credential_redaction",!workflow.includes("--token")&&!src.includes("print(token")&&!src.includes("traceback")&&src.includes("error_class=type(exc).__name__"));
 for(const snippet of ["hashlib.sha256(raw).hexdigest() == args.manifest_sha256","not destination.exists() and not partial.exists() and not receipt.exists()","row['index'] == index and row['offset'] == total","row['filename'] == data['original_filename'] + '.part%03d' % index","not path.is_symlink() and not path.parent.is_symlink() and path.resolve().is_relative_to(source)","size == row['bytes'] and h.hexdigest() == row['sha256']"])check("restore_guard:"+snippet,restore.includes(snippet));
 check("restore_resolved_destinations_distinct",restore.includes("len({destination.resolve(), partial.resolve(), receipt.resolve()}) == 3"));
 check("restore_guard_before_writes",restore.indexOf("len({destination.resolve(), partial.resolve(), receipt.resolve()}) == 3")<restore.indexOf("with partial.open"));
 check("restore_single_guard_inverse",restore.replace("    require(len({destination.resolve(), partial.resolve(), receipt.resolve()}) == 3, 'Restoration destinations must be distinct')\n","")===files["history/restore_path_alias_preimage.py"]);
 check("workflow_only_restore_pin_delta",workflow.replace("'restore_runtime_zip.py':('e7738ae7cb2e7f9e322aedf9544fe7224081253cf6043afaab38b67cca361671',4250)","'restore_runtime_zip.py':('bb89408c86d6ab18bb8e833ff64919c49bc1b516d782790530d0a061eb9fd371',4120)")===files["history/restore_path_alias_workflow_preimage.yml.txt"]);
 check("install_after_complete_hash",restore.indexOf("total == artifact['bytes'] and digest.hexdigest() == artifact['sha256']")<restore.indexOf("partial.replace(destination)"));
 check("push_only",workflow.includes("'on':\n  push:")&&!workflow.includes("workflow_dispatch")&&!workflow.includes("schedule:"));
 check("read_only_permissions",workflow.includes("  contents: read\n  actions: read")&&!workflow.includes("contents: write")&&!workflow.includes("actions: write"));
 check("checkout_no_credentials",workflow.includes("persist-credentials: false"));
 check("blocking_ast_before_download",workflow.indexOf("id: controls")<workflow.indexOf("id: custody")&&workflow.includes("ast.parse(raw,filename=name)"));
 check("same_transport_limits",workflow.includes("timeout-minutes: 20")&&workflow.includes("timeout-minutes: 15")&&workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -t 900"));
 check("seven_uploads",(workflow.match(/uses: actions\/upload-artifact@v4/g)||[]).length===7);
 check("seven_no_compression",(workflow.match(/compression-level: 0/g)||[]).length===7);
 for(let i=0;i<6;i++){const n=String(i).padStart(3,"0");check("part_upload:"+n,workflow.includes("id: part"+n)&&workflow.includes("name: p196-runtime36-byte-part-"+n+"-"));check("part_exact_path:"+n,workflow.includes("/part"+n+"/P196_Completion36_Optional_Runtime_51818078399.zip.part"+n));for(const suffix of["OUTCOME","ID","DIGEST"])check("part_binding:"+n+":"+suffix,workflow.includes("P196_PART_"+n+"_"+suffix+":"));}
 check("six_complete_split_success_guards",(workflow.match(/always\(\) && steps\.custody\.outcome == 'success'/g)||[]).length===6);
 check("metadata_separate",workflow.includes("path: ${{ runner.temp }}/p196_runtime36_parts_metadata")&&!workflow.includes("path: ${{ runner.temp }}/p196_runtime36_parts\n"));
 check("failure_evidence_always",(workflow.match(/if: always\(\)/g)||[]).length===2);
 check("actual_upload_bindings",workflow.includes("part_upload_bindings.json")&&workflow.includes("artifact_digest"));
 check("five_full_frames",workflow.includes("['checkout.json','report.json','parts_manifest.json','part_upload_bindings.json','observed_steps.json']"));
 check("no_toolchain_install",!workflow.includes("elan-init")&&!workflow.includes("lake build")&&!workflow.includes("lean -"));
 const off=JSON.parse(files["history/native_offline_boundary.json"]);check("native_context_honest",!off.python_ast_validation_executed&&off.carrier_script_executions===0&&off.native_retries_after_offline===0);
 return {schema:"p196-runtime36-byte-parts-author-validation/v1",status:"PASS_V8_SOURCE_AND_DATA_CHECKS_ONLY",checks,check_count:checks.length,python_ast_execution:false,carrier_execution:false,restore_execution:false,proof_or_intake_calls:0,workflow_activations:0};
}
