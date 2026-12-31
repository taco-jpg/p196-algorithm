async function checkDiagnosticCandidate(I,H,D){
 const HT=H;
 H={...HT,sha1:v=>Array.isArray(v)?D.recoveryHashState("sha1").update(v).digest():HT.sha1(v),
    sha256:v=>Array.isArray(v)?D.recoveryHashState("sha256").update(v).digest():HT.sha256(v)};
 const checks=[];
 const add=(name,value)=>checks.push({name,pass:!!value});
 const stable=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
 const equal=(a,b)=>stable(a)===stable(b);
 const selected=I.selected;
 for(const [name,row] of Object.entries(selected))add(name+" exact source identity",equal(H.pin(row.body),row.pin));
 const C=selected.controller.body,W=selected.workflow.body,P=JSON.parse(selected.plan.body),A=JSON.parse(selected.activation.body);
 const original=I.original;
 add("Exact successful carrier tuple",equal(P.carrier,{run:52967724502,job:163995842839,head:"edd7ba93cfd251efd53c49d37d1a1c9efe09f15e",artifact:18329794046,bytes:3142500,sha256:"9969e55d1dbf15bdc72cb102bbbc671107843e5445f9cec49c5876d3f0065bf8"}));
 add("Original hosted tuple retained literally",equal(P.original,JSON.parse(original.capture_plan.body).original));
 for(const [name,key] of [["script","capture_controller"],["plan","capture_plan"],["workflow","capture_workflow"]])add("Original capture "+name+" unchanged",equal(P.capture_controls[name],original[key].pin));
 function block(source,name){
   const lines=source.split("\n"),start=lines.findIndex(x=>x.startsWith("def "+name+"(")||x.startsWith("class "+name+"("));
   if(start<0)throw Error("Missing source helper "+name);
   let end=start+1;while(end<lines.length&&!/^(?:def |class |if __name__)/.test(lines[end]))end++;
   return lines.slice(start,end).join("\n").trim();
 }
 for(const name of ["need","serial","pin","NoRedirect","request","api","file_at","read_blob","download","log_record","save_local","emit","member_pin"])
   add("Literal proven transport helper "+name,block(C,name)===block(original.transport.body,name));
 for(const [name,needle] of [
   ["Capture artifact constant","ARTIFACT=18329794046"],["Capture digest constant",P.carrier.sha256],
   ["Plan pin constant",selected.plan.pin.git_blob],["Fixed source identity",P.source_git_blob],
   ["Single exact acquisition call","data=download()"],
   ["Source/parent-only event guard",'event["before"]==parent and event["after"]==trigger'],
   ["Sole actual parent",'[p["sha"] for p in head["parents"]]==[parent]'],
   ["Exactly one added ACTIVATE",'len(diff["files"])==1'],
   ["Distinct control peer",'PASS_HOSTED646137_DIAGNOSTIC_REVIEW'],
   ["Complete equality of activation",'need(control==expected'],
   ["Unique suffix binding",'len(matches)==1'],
   ["Embedded archive digest",'embedded_pin["sha256"]==original["archive_sha256"]'],
   ["Capture manifest binding",'summary["manifest"]==manifest_pin'],
   ["Exact capture metadata",'actual==expected_metadata[name]'],
   ["Original inventory equality",'set(inner_names)==set(declared)'],
   ["Original copied inventory equality",'actual_copies==expected_copies'],
   ["Original/member/copy identity",'copied==actual'],
   ["Exact 99 file count",'original["file_count"]'],
   ["UTF8 strict decoding",'raw.decode("utf-8",errors="strict")'],
   ["Explicit full/partial distinction",'"complete":len(pieces)==1 and pieces[0][2]=="full"'],
   ["Source-entry inventory explicit",'"source_consumption_rows":marker'],
   ["No source-entry inference",'"native_outcome":"NOT_INTERPRETED"'],
   ["Pre-emission log measurement",'expected=frame_size(records)+visible_bytes'],
   ["Failure reserve",'expected<=MAX_LOG_BYTES-4096'],
   ["Mandatory inventory fails closed",'Mandatory compact inventory exceeds bounded log budget'],
   ["Complete compatible summary filename",'"RECOVERY_SUMMARY.json"'],
   ["Nonprotocol visible diagnostics",'"P196_HOSTED_DIAGNOSTIC "'],
   ["Full capture preserved",'save_local("archive/CAPTURE1_SUCCESS.zip",data)'],
   ["Embedded original preserved",'save_local("archive/HOSTED646137_ORIGINAL.zip",embedded)'],
   ["Failure metadata preserved",'save_local("DIAGNOSTIC_FAILURE.json"']
 ])add(name,C.includes(needle)||name==="Fixed source identity"&&selected.plan.body.includes(needle));
 add("Only one call of archive downloader",(C.match(/data=download\(\)/g)||[]).length===1);
 add("No native/subprocess/write API commands",!/\b(?:subprocess|Popen|execve|system|eval|exec|check_output|check_call|os\.kill|extractall)\s*[\.(]/.test(C)&&!/\bmethod=["'](?:POST|PUT|PATCH|DELETE)["']/.test(C));
 add("No original artifact endpoint literal",!C.includes("/actions/artifacts/18329177851"));
 add("No any job log endpoint",!C.includes("/logs"));
 add("Read-only workflow permissions",W.includes("contents: read\n  actions: read")&&!/:\s*write\b/.test(W));
 add("Workflow exact bootstrap pin",W.includes("EXPECTED="+JSON.stringify(selected.controller.pin)));
 add("Workflow sole controller CLI",W.includes("run: python3 -B diagnostic_original.py "+selected.controller.pin.git_blob));
 add("No workflow checkout or native step",!W.includes("actions/checkout")&&!W.includes("local_singleton")&&!W.includes("lean4checker"));
 add("Workflow single ACTIVATE path",(W.match(/      - research\/checkpoints\//g)||[]).length===1&&W.includes("root972-hosted646137-diagnostic1/ACTIVATE.json"));
 add("Workflow mandatory first attempt",W.includes('GITHUB_RUN_ATTEMPT"]=="1"')&&C.includes('GITHUB_RUN_ATTEMPT")=="1"'));
 add("Workflow mandatory first run",W.includes('GITHUB_RUN_NUMBER"]=="1"')&&C.includes('GITHUB_RUN_NUMBER")=="1"'));
 add("Always preserve artifact",W.includes("if: always()")&&W.includes("if-no-files-found: error"));
 add("Disabled activation",A.independent_peer===null&&A.expected_parent===null&&A.status==="UNSELECTED_REQUIRES_ROOT_REVIEW_AND_ACTUAL_STAGE_PARENT");
 for(const [key,row] of [["script",selected.controller],["plan",selected.plan],["workflow",selected.workflow]])add("Activation binds "+key,equal(A[key],row.pin));
 add("Activation retains carrier/original/policy",equal(A.carrier,P.carrier)&&equal(A.original,P.original)&&equal(A.io_policy,P.io_policy));
 add("Exact bounded log limits",P.limits.protocol_and_visible_log_bytes===196608&&P.limits.selected_diagnostic_bytes===65536&&P.limits.chunk_bytes===6144&&C.includes("MAX_LOG_BYTES=196608"));
 for(const key of ["original_artifact_download_requests","original_job_log_requests","capture_job_log_requests","git_writes","compiler_calls","provider_calls","runtime_calls","test_calls","target_calls"])add("Zero "+key,P.io_policy[key]===0);
 for(const needle of ['item.orig_filename==name','".."','canonical not in names','not stat.S_ISLNK(mode)','not(item.flag_bits&1)','Archive file/parent collision'])add("ZIP safe condition "+needle,block(C,"validate_zip").includes(needle));
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const base64=bytes=>{let out="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1],c=bytes[i+2];out+=alphabet[a>>2]+alphabet[((a&3)<<4)|((b??0)>>4)]+(b===undefined?"=":alphabet[((b&15)<<2)|((c??0)>>6)])+(c===undefined?"=":alphabet[c&63]);}return out;};
 const pinBytes=bytes=>({git_blob:H.sha1(H.utf8("blob "+bytes.length+"\0").concat(bytes)),bytes:bytes.length,sha256:H.sha256(bytes)});
 const asciiJSON=v=>JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const protocol=(kind,value)=>"P196_RECOVERY02_"+kind+" "+asciiJSON(value)+"\n";
 function frames(path,bytes){const p=pinBytes(bytes),chunks=Math.max(1,Math.ceil(bytes.length/6144)),out=[protocol("FILE_BEGIN",{path,...p,chunks,chunk_bytes:6144})];for(let j=0;j<chunks;j++){const raw=bytes.slice(j*6144,(j+1)*6144);out.push(protocol("CHUNK",{path,file_sha256:p.sha256,sequence:j,chunks,offset:j*6144,bytes:raw.length,sha256:H.sha256(raw),base64:base64(raw)}));}out.push(protocol("FILE_END",{path,...p,chunks}));return out.join("");}
 const files=[
   {path:"selected/000.full.txt",text:'{"status":"SYNTHETIC_FAILURE","error_type":"KeyError"}\n'},
   {path:"selected/001.head.txt",text:"a".repeat(6143)+"\u20ac"+"b".repeat(100)},
   {path:"MANIFEST.json",text:'{"schema":"SYNTHETIC","selected":[]}\n'},
   {path:"RECOVERY_SUMMARY.json",text:'{"schema":"SYNTHETIC","native_outcome":"NOT_INTERPRETED"}\n'}
 ];
 const complete={manifest:H.pin(files[2].text),summary:H.pin(files[3].text),archive:H.pin("SYNTHETIC ARCHIVE")};
 const log="P196_HOSTED_DIAGNOSTIC "+asciiJSON({scope:"SYNTHETIC_ONLY"})+"\n"+files.map(f=>frames(f.path,H.utf8(f.text))).join("")+protocol("COMPLETE",complete);
 const recovered=[];
 const decoder=D.makeRecovery02Decoder({...H,equal});
 for(let i=0;i<log.length;i+=137)await decoder.feed(log.slice(i,i+137),async f=>recovered.push({path:f.path,text:D.recoveryUtf8Parts(f.base64_parts),pin:f.pin}),i+137>=log.length);
 const finished=decoder.finish();
 add("Old decoder exact four-file synthetic transcript",recovered.length===4&&recovered.every((f,i)=>f.path===files[i].path&&f.text===files[i].text&&equal(f.pin,H.pin(files[i].text))));
 add("Old decoder accepts COMPLETE with unchanged filenames",finished.status==="EMITTED_FILE_IDENTITIES_VERIFIED_MANIFEST_RECONCILIATION_PENDING");
 add("UTF8 multibyte across 6144 boundary retained",recovered[1]?.text===files[1].text);
 add("Visible diagnostic ignored by old decoder",finished.files.length===4);
 const maxRaw=H.utf8("x".repeat(65536));
 const measured=H.utf8(frames("selected/099.full.txt",maxRaw)).length;
 add("64KiB selected bytes fit framing budget before manifest",measured<100000);
 const badFrames=frames("MANIFEST.json",H.utf8("{}\n")).replace('"sequence":0','"sequence":1');
 let rejected=false;try{await D.makeRecovery02Decoder({...H,equal}).feed(badFrames,null,true);}catch(e){rejected=true;}
 add("Corrupted synthetic chunk sequence rejected",rejected);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"P196_ROOT972_HOSTED646137_DIAGNOSTIC_AUTHOR_CHECK_RESULT_V1",status:failed.length?"FAIL":"PASS_SOURCE_METADATA_AND_SYNTHETIC_PROTOCOL_CHECKS",
   total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,
   synthetic_only:{decoded_files:recovered.length,unicode_boundary:true,largest_framed_64KiB_bytes:measured,log_bytes:H.utf8(log).length},
   python_tests:"NOT_RUN",archive_requests:0,log_requests:0,native_calls:0,ref_mutations:0};
}
return checkDiagnosticCandidate;
