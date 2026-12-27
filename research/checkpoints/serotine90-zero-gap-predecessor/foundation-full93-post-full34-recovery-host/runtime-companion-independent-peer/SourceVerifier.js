function verifyFoundation93RuntimeCompanionSource(input,U){
 "use strict";
 const checks=[],id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const check=(name,pass,evidence)=>checks.push({name,pass:pass===true,evidence:evidence===undefined?null:evidence});
 const equal=(name,a,b)=>check(name,canon(a)===canon(b));
 function unwrap(name,x){equal(name+" whole bytes",id(x.body),x.record);return x.body;}
 const old=unwrap("historical selector",input.historical_source),s=unwrap("corrected selector",input.selected_source);
 const V=JSON.parse(unwrap("complete two-stage inverse",input.complete_inverse));
 const S=JSON.parse(unwrap("literal producer spec",input.producer_spec));
 const P=JSON.parse(unwrap("completed core peer index",input.producer_peer_index));
 unwrap("literal byte utility",input.utility);
 equal("selected exact pin",input.selected_source.record.computed_git_blob,"4a9d240993ef0f8cf74e3f0fd02e961a1784b509");
 equal("historical exact pin",input.historical_source.record.computed_git_blob,"82278001d55dd4c8ce80e25ac974a7805b529300");
 equal("complete before bytes",V.before.body,old);equal("complete after bytes",V.after.body,s);
 const bytesRecord=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
 equal("before record",id(V.before.body),bytesRecord(V.before.record));equal("after record",id(V.after.body),bytesRecord(V.after.record));
 for(const name of ["before","after"]){equal(name+" Git alias",V[name].record.git_blob,V[name].record.computed_git_blob);equal(name+" readback qualifier",V[name].record.readback,"EXACT");}
 equal("two correction stages",V.stages.length,2);
 let b=old;
 for(const [n,e]of V.stages.entries()){check("stage position "+n,Number.isSafeInteger(e.start)&&e.start>=0);equal("stage deletion "+n,b.slice(e.start,e.start+e.before.length),e.before);b=b.slice(0,e.start)+e.after+b.slice(e.start+e.before.length);}
 equal("forward exact whole source",b,s);
 for(let n=V.stages.length-1;n>=0;n--){const e=V.stages[n];equal("reverse insertion "+n,b.slice(e.start,e.start+e.after.length),e.after);b=b.slice(0,e.start)+e.before+b.slice(e.start+e.after.length);}
 equal("reverse exact whole source",b,old);
 equal("still not selected",V.selected,false);
 const contains=(name,needles)=>needles.forEach((x,n)=>check(name+" "+n,s.includes(x),x));
 const constants={MAX_BINDING:8388608,MAX_MANIFEST:1048576,MAX_TOTAL:1073741824,WALL_SECONDS:180};
 for(const[k,v]of Object.entries(constants))check("fixed finite "+k,s.includes(k+" = "+v));
 const m=s.match(/COMPACT_RECORD = (\{[\s\S]*?\n\})/);
 check("complete compact descriptor",!!m);
 const compact=m?JSON.parse(m[1].replace(/,(\s*[}\]])/g,"$1")):null;
 equal("compact exact producer identity",compact,S.nested356.compact_record);
 equal("three exact compact fields",Object.keys(compact||{}).sort(),["bytes","computed_git_blob","sha256"].sort());
 contains("literal artifact namespace",['SCHEMA = "p196-foundation93-runtime-only-companion-v1"','MARKER = "FOUNDATION93_RUNTIME_COMPACT"','PRIMARY_DIRECTORY = "'+S.paths.output_directory+'"','COMPACT_MEMBER = "'+S.paths.compact_zip+'"','BINDING_MEMBER = "primary-artifact-bindings.original.json"']);
 contains("primary upload and execution binding",['os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success"','os.environ.get("PRIMARY_ARTIFACT_ID", "")','os.environ.get("PRIMARY_ARTIFACT_DIGEST", "")','re.fullmatch("[0-9a-f]{40}", source)','int(run) > 0 and attempt == "1"','int(primary) > 0 and re.fullmatch("[0-9a-f]{64}", primary_digest)']);
 contains("complete original custody",['b["schema"] == "p196-foundation-full93-post-full34-recovery-complete-custody-v1"','b["status"] == "COMPLETE_OUTPUT_INVENTORY"','b["source_commit"] == source and str(b["run_id"]) == run','b["request_counts_known"] is True','"current_job_metadata_requests": 1','"parent_archive_endpoint_requests": 1, "parent_storage_transfers": 1','b["unverified_diagnostic_files"] == {} and b["custody_errors"] == []','b["fallback_upload_paths"] == []','b["whole_current_full34_verified"] is True','b["files"][COMPACT_MEMBER] == COMPACT_RECORD','0 < len(b["files"]) <= 8192']);
 contains("fresh isolated directory",['not final.exists() and not final.is_symlink()','not stage.exists() and not stage.is_symlink()','stage.mkdir(mode=0o700)','(stage / "retained").mkdir(mode=0o700)','p.resolve(strict=True) == p']);
 contains("safe exact regular bytes",['stat.S_ISREG(before.st_mode) and before.st_nlink == 1','os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC','os.O_WRONLY | os.O_CREAT | os.O_EXCL','stable(os.fstat(fd)) == stable(before)','stable(path.lstat()) == stable(before)','require(copied == record, "Copied original differs")','require(key not in out, "Duplicate JSON key")']);
 contains("complete size and disk bounds",['COMPACT_RECORD["bytes"] + binding_record["bytes"] + MAX_MANIFEST','needed <= MAX_TOTAL and shutil.disk_usage(tmp).free >= needed + 67108864','manifest["payload_bytes"] + len(raw) <= MAX_TOTAL']);
 contains("original literal binding and compact",['copy_to=stage / COMPACT_MEMBER','copied_compact == COMPACT_RECORD','new_bytes(stage / BINDING_MEMBER, binding_raw)','copied_binding == binding_record','read_file(primary_root / "artifact-bindings.json", MAX_BINDING)[0] == binding_record']);
 contains("manifest and exact complete closure",['"files": {COMPACT_MEMBER: copied_compact, BINDING_MEMBER: copied_binding}','"payload_files": 2, "complete_artifact_regular_files": 3','"primary_artifact_sha256": primary_digest','"primary_binding_record": binding_record','"selector_record": selector_record','== sorted([COMPACT_MEMBER, BINDING_MEMBER, "selection.json"])','not any(p.is_symlink() for p in stage.rglob("*"))']);
 contains("bounded final publication",['    tick()\n    os.rename(stage, final)','    output("directory", str(final))\n    tick()\n    output("selected", "true")','"complete_uncompressed_bytes": manifest["payload_bytes"] + len(raw)','"manifest_record": manifest_record']);
 equal("single selected-success output",s.split('output("selected", "true")').length-1,1);
 contains("precise object custody role",['retained project-object custody; no project-object installation or proof admission.','"native_admission": False, "new_mathematical_credit": 0','"native_acceptance_changed": False']);
 contains("honest optional omission",['except BaseException as error:','"status": "OMITTED_NO_RUNTIME_COMPANION"','"primary_retained": True','"partial_owned_directory_may_remain_unuploaded": True','    return 0']);
 const imports=s.split("\n").filter(l=>/^import |^from /.test(l));
 equal("bounded local-only import surface",imports,["import hashlib","import json","import os","from pathlib import Path","import re","import shutil","import stat","import time"]);
 for(const token of ["subprocess","urllib","requests.","ZipFile","extractall","shutil.rmtree","os.remove","os.unlink","chmod("])check("no prohibited new operation "+token,!s.includes(token));
 equal("no actual current primary",input.expected_current_primary,null);
 equal("no actual current companion",input.expected_current_companion,null);
 equal("no workflow selection",input.workflow_selection,null);
 equal("no runtime or original actions",input.operations,{python:0,lean:0,actual_or_synthetic_fixtures:0,old_core_source_gate_reruns:0,provider_archive_log:0,workflow_or_ref_changes:0});
 equal("core remains adopted831",P.independent_checks.passed,831);
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-foundation93-runtime-companion-independent-source-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY_UNSELECTED_COMPANION",passed:checks.length-failed.length,failed:failed.length,checks,selected_source:input.selected_source.record,complete_inverse:input.complete_inverse.record,source_only:true,current_primary:null,current_companion:null,workflow_selection:null,actual_or_synthetic_runtime_invocations:0,old_core_source_gate_reexecutions:0};
}
