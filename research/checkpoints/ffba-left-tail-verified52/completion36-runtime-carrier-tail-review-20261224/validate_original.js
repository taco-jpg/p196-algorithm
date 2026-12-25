function validateCarrier(files,commit,directory,history,api){
const checks=[];const check=(name,ok,details)=>checks.push({name,ok:!!ok,...(details===undefined?{}:{details})});
const manifest=JSON.parse(files["manifest.json"].content),inputs=JSON.parse(files["inputs.json"].content),contract=JSON.parse(files["activation_contract.json"].content),wf=files["workflow.yml.txt"].content,split=files["byte_parts.py"].content,restore=files["restore_runtime_zip.py"].content,dl=files["pinned_downloader.py"].content;
check("original_commit",commit.sha==="f542f319d745e20c3421752bc720189150182747");
check("original_parent",commit.parents.length===1&&commit.parents[0].sha==="c17fac379ce54d318e9dad4c8c32c026731660e3");
check("original_tree",commit.commit.tree.sha==="077dd77eba92586040b8569faa5b74fe761d9181");
check("packet_count",manifest.file_count_including_manifest===20&&manifest.files.length===19&&Object.keys(files).length===20);
check("body_bytes",manifest.files.reduce((n,r)=>n+r.bytes,0)===manifest.body_bytes);
for(const r of manifest.files){const f=files[r.path];check("hash:"+r.path,!!f&&api.sha256(f.content)===r.sha256);check("bytes:"+r.path,!!f&&api.utf8(f.content).length===r.bytes);check("blob:"+r.path,!!f&&f.git_blob===r.git_blob_sha);}
const actual=new Map(directory.filter(r=>r.type==="file").map(r=>[r.name,r]));for(const r of history.tree)actual.set("history/"+r.path,r);
check("actual_paths",actual.size===20&&!history.truncated);for(const [p,f]of Object.entries(files)){const r=actual.get(p);check("actual:"+p,!!r&&r.sha===f.git_blob&&r.size===f.utf8_bytes);}
check("21_added_paths",commit.files.length===21&&commit.files.every(r=>r.status==="added")&&commit.files.every(r=>r.filename===manifest.workflow_path||r.filename.startsWith(manifest.prefix+"/")));
check("active_workflow",commit.files.find(r=>r.filename===manifest.workflow_path)?.sha===files["workflow.yml.txt"].git_blob);
check("exact_runtime",inputs.original.artifact.id===17860608186&&inputs.original.artifact.bytes===560416578&&inputs.original.artifact.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38");
check("proof_artifact_not_requested",inputs.original_proof_evidence_artifact.id===17860712870&&inputs.original_proof_evidence_artifact.retrieved_again_by_this_workflow===false);
check("accepted506_unchanged",inputs.accepted_count===506&&!inputs.accepted_count_changed&&inputs.accepted506_core_sha256==="cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57");
check("part_schedule",inputs.expected_parts===6&&inputs.part_bytes===100663296&&manifest.part_sizes.length===6&&manifest.part_sizes.slice(0,5).every(x=>x===100663296)&&manifest.part_sizes[5]===57100098&&manifest.part_sizes.reduce((a,b)=>a+b,0)===560416578);

check("sole_download_callsite",(split.match(/module\.download_artifact\(/g)||[]).length===1);
check("fresh_distinct_work",split.includes("all(not p.exists() for p in (work, output, parts))")&&split.includes("len({str(p.resolve()) for p in (work, output, parts)}) == 3"));
check("push_attempt1",split.includes("GITHUB_RUN_ATTEMPT') == '1'")&&split.includes("GITHUB_EVENT_NAME') == 'push'")&&split.includes("'refs/heads/' + data['activation_branch']"));
check("helper_exact",split.includes("pin(helper) == data['pinned_downloader']")&&api.sha256(dl)===inputs.pinned_downloader.sha256);
check("metadata_exact",split.includes("actual['workflow_run']['head_sha'] == original['head']")&&split.includes("actual['digest'] == 'sha256:' + artifact['sha256']")&&split.includes("actual['size_in_bytes'] == artifact['bytes']"));
check("bounded_download",dl.includes('if size > artifact["size_in_bytes"]')&&dl.includes('size != artifact["size_in_bytes"] or h.hexdigest() != artifact["sha256"]'));
check("redirect_auth_strip",dl.includes('hostname != "api.github.com"')&&dl.includes('new.remove_header("Authorization")'));
check("downloader_guarded_main",dl.endsWith('if __name__ == "__main__":\n    raise SystemExit(main())\n'));
check("whole_split",split.includes("source.read(min(BLOCK, remaining))")&&split.includes("source.read(1) == b''")&&split.includes("whole.hexdigest() == artifact['sha256']"));
check("independent_roundtrip",split.includes("phase = 'verify_complete_concatenation'")&&split.includes("pin(path) == {'bytes': row['bytes'], 'sha256': row['sha256']}")&&split.includes("restored.hexdigest() == artifact['sha256']"));
check("no_zip_or_runtime_calls",![split,restore].some(s=>/\b(?:zipfile|tarfile|subprocess|pickle)\b|\.extractall\(|\.extract\(/.test(s)));
check("restore_pinned",restore.includes("hashlib.sha256(raw).hexdigest() == args.manifest_sha256")&&restore.includes("h.hexdigest() == row['sha256']")&&restore.includes("digest.hexdigest() == artifact['sha256']"));
check("restore_order_size",restore.includes("row['index'] == index and row['offset'] == total")&&restore.includes("row['bytes'] == min(100663296, 560416578 - total)"));
check("restore_paths",restore.includes("not path.is_symlink() and not path.parent.is_symlink() and path.resolve().is_relative_to(source)"));
check("restore_atomic_fresh",restore.includes("not destination.exists() and not partial.exists() and not receipt.exists()")&&restore.includes("partial.open('xb')")&&restore.includes("partial.replace(destination)"));
check("restore_no_network",!/^import (?:urllib|requests|http)/m.test(restore));
check("restore_outputs_distinct",restore.includes("len({")&&restore.includes("destination, partial, receipt")&&restore.includes(".resolve()"),"Original accepts receipt=destination and overwrites the restored ZIP; successor required.");

check("sole_push_trigger",wf.includes("'on':\n  push:\n    branches:\n      - "+inputs.activation_branch)&&!wf.includes("workflow_dispatch")&&!wf.includes("schedule:"));
check("readonly_permissions",wf.includes("permissions:\n  contents: read\n  actions: read"));
check("no_cancel_credentials",wf.includes("cancel-in-progress: false")&&wf.includes("persist-credentials: false"));
check("blocking_validation_first",wf.indexOf("Validate exact byte-custody controls")<wf.indexOf("Read the exact original runtime ZIP")&&wf.includes("ast.parse(raw,filename=name)")&&!wf.includes("continue-on-error"));
for(const name of ["inputs.json","byte_parts.py","restore_runtime_zip.py","pinned_downloader.py"]){const f=files[name];check("workflow_pin:"+name,wf.includes("'"+name+"':('"+api.sha256(f.content)+"',"+api.utf8(f.content).length+")"));}
check("restore_not_invoked",!wf.includes('python3 "$P196_PACKET/restore_runtime_zip.py"'));
check("limits",wf.includes("ulimit -v 1048576")&&wf.includes("ulimit -t 900")&&wf.includes("timeout-minutes: 15")&&wf.includes("timeout-minutes: 20"));
check("six_success_conditioned_parts",(wf.match(/id: part00[0-5]\n/g)||[]).length===6&&(wf.match(/steps\.custody\.outcome == 'success'/g)||[]).length===6);
check("six_exact_part_paths",Array.from({length:6},(_,i)=>"00"+i).every(i=>wf.includes("part"+i+"/P196_Completion36_Optional_Runtime_51818078399.zip.part"+i)));
check("always_preserve",(wf.match(/if: always\(\)/g)||[]).length===2&&wf.includes("part_upload_bindings.json")&&wf.includes("observed_steps.json")&&wf.includes("published_controls"));
check("full_receipts",wf.includes("BEGIN_FULL_RECEIPT ")&&wf.includes("RECEIPT_SHA256 ")&&wf.includes("RECEIPT_UTF8_BYTES "));
check("seven_opaque_uploads",(wf.match(/compression-level: 0/g)||[]).length===7);
check("actual_upload_ids_digests",Array.from({length:6},(_,i)=>"00"+i).every(i=>wf.includes("steps.part"+i+".outputs.artifact-id")&&wf.includes("steps.part"+i+".outputs.artifact-digest")));
check("root_activation_only",contract.activation_owner==="root"&&contract.maximum_branch_creates===1&&contract.maximum_workflow_attempt===1);
check("later_restore_adoption",contract.native_restore_requires_actual_manifest_and_artifact_adoption&&contract.later_runtime_unpack_requires_separate_authorization);
return{schema:"p196-runtime36-carrier-tail-static-validation/v1",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",status:checks.every(x=>x.ok)?"PASS":"REVIEW_CORRECTION_REQUIRED",checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok),python_ast_executed:false,carrier_executed:false,restore_executed:false,artifact_calls:0,proof_or_intake_calls:0};}

