function checkOriginalBlobCandidate(I,H) {
 const results=[]; const check=(name,ok,detail)=>results.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=JSON.parse(I.selected_activation_raw),O=JSON.parse(I.original_activation_raw),P=JSON.parse(I.source_bodies["ORIGINAL_LARGE_BLOB_POLICY.json"]);
 const root="research/checkpoints/direct196-5c8c/terminal-three-ci",base="a72a6eff95b9a6da45aac012b5bdfed7f7951b5d";
 check("actual current ref",I.current_ref.object.sha===base);
 check("sole current parent",I.candidate_commit.parents.length===1&&I.candidate_commit.parents[0].sha===base);
 check("base and push.before",A.base_commit===base&&same(A.parents,[base])&&A.event_before===base);
 check("review-only before independent review",A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING");
 check("acyclic detached manifest trailer",I.candidate_commit.message.endsWith("Terminal-CI-Manifest: "+H.pin(I.selected_activation_raw).git_blob)&&!I.selected_activation_raw.includes(I.candidate_commit.sha));
 check("one ordinary compare commit",I.candidate_compare.total_commits===1&&I.candidate_compare.ahead_by===1&&I.candidate_compare.behind_by===0);
 check("exact four changed paths",I.candidate_compare.files.length===4&&A.delta.length===4);
 check("no generated file mutation",same(A.reviewed_generated_outputs,O.reviewed_generated_outputs));
 check("all ten policy rows literal",same(A.unchanged_policy_files,O.unchanged_policy_files));
 check("all five maintenance rows literal",same(A.reviewed_maintenance_files,O.reviewed_maintenance_files));
 check("unknown originals untouched",same(A.unknown_prior_runs_untouched,["6697","30107","8810"]));
 for(const [path,pin]of Object.entries(O.reviewed_files)){
   if(path===A.workflow)continue;
   check("inherited reviewed row "+path,same(A.reviewed_files[path],pin));
 }
 for(const[name,text]of Object.entries(I.source_bodies)){
   check("complete source fingerprint "+name,same(H.pin(text),I.source_pins[name]));
   const path=name==="workflow.yml"?A.workflow:root+"/"+name;
   check("manifest source pin "+name,same(A.reviewed_files[path],{mode:"100644",...I.source_pins[name]}));
   const row=A.delta.find(x=>x.path===path),actual=I.candidate_compare.files.find(x=>x.filename===path);
   check("actual changed blob "+name,actual&&row&&actual.sha===row.new.git_blob&&actual.sha===I.source_pins[name].git_blob);
   const dir=path.slice(0,path.lastIndexOf("/")),leaf=path.split("/").at(-1),tree=I.candidate_tree_trace.find(x=>x.path===dir)?.response;
   check("actual mode and tree leaf "+name,tree?.tree.some(x=>x.path===leaf&&x.type==="blob"&&x.mode==="100644"&&x.sha===I.source_pins[name].git_blob));
 }
 const h=I.source_bodies["stage_one_exact_blob.py"],e=I.source_bodies["stage_original_blob.py"],w=I.source_bodies["workflow.yml"];
 let inverse=h;for(const[old,selected]of[...I.helper_delta.replacements].reverse()){check("helper replacement uniqueness "+old.slice(0,30),inverse.split(selected).length===2);inverse=inverse.replace(selected,old);}
 check("whole original disabled helper inverse",inverse===I.disabled_helper&&H.pin(inverse).git_blob==="4792d83bbfcb54701a66528d319a07bf08863f19");
 check("literal guard",H.pin(I.unchanged_guard).git_blob==="2b44087b2b74cee86505cca80771d16870f10a18");
 check("literal common",H.pin(I.unchanged_common).git_blob==="f11b611f6815f44ae6f966712e0df0a22e49fc83");
 check("one fixed POST call",h.split('conn.putrequest("POST", BLOB_ENDPOINT').length===2);
 check("one POST invocation in helper",h.split("        post_single_blob(raw, token, deadline, receipt, work)").length===2);
 check("one helper invocation in entry",e.split("        outcome = stager.stage(auth_path)").length===2);
 check("no shell/network escape in isolated helper",!/\b(?:subprocess|os\.system|eval|exec)\s*[\.(]/.test(h));
 check("fixed three allowed GET identities",h.includes('ALLOWED_GETS = {LAYOUT["git_blob"], CARRIER["git_blob"], MEMBER["git_blob"]}')&&h.includes('"GET_SCOPE"'));
 check("full member checked before POST",h.indexOf('exact(raw, MEMBER, "PRE_POST_COMPLETE_MEMBER")')<h.indexOf('conn.putrequest("POST", BLOB_ENDPOINT'));
 check("persist unknown status before POST",h.indexOf('receipt["status"] = "POST_STARTED_OUTCOME_NOT_YET_OBSERVED"')<h.indexOf('conn.putrequest("POST", BLOB_ENDPOINT'));
 check("no automatic POST retry",h.includes('"POST_OUTCOME_UNCONFIRMED_NO_AUTOMATIC_RETRY"')&&P.limits.automatic_retries===0);
 check("exact returned object and full raw readback",h.includes('result.get("sha") == MEMBER["git_blob"]')&&h.includes('require(readback == raw, "WHOLE_READBACK_BYTE_EQUALITY")'));
 check("bounded single gzip streams",h.includes("decoder.eof")&&h.includes("not decoder.unused_data and not decoder.unconsumed_tail")&&h.includes("raw_size + 1"));
 check("canonical base64 and exact chunk pins",h.includes("base64.b64decode(encoded, validate=True)")&&h.includes('"CHUNK_GZIP_IDENTITY_"')&&h.includes('"CHUNK_RAW_IDENTITY_"'));
 check("job-only contents write",w.includes("permissions:\n  contents: read\n")&&w.includes("    permissions:\n      contents: write\n")&&!w.includes("actions: write")&&!w.includes("actions: read"));
 check("no persisted checkout credentials",w.includes("persist-credentials: false"));
 check("same actual push branch only",w.includes("      - research/direct196-terminal-three-5c8c")&&w.includes("github.event_name == 'push'")&&!w.includes("workflow_dispatch"));
 check("one job and no native or maintenance command",/^jobs:\n  stage_original_blob:/m.test(w)&&!/\n  [a-z_]+:\n    (?:needs|if|runs-on)/.test(w.split("jobs:\n  stage_original_blob:")[1])&&!w.includes("run_native.py")&&!w.includes("maintenance.py"));
 check("finite job and helper budgets",w.includes("timeout-minutes: 25")&&P.limits.wall_seconds===1200&&P.limits.cpu_seconds===300&&P.limits.address_space_bytes===768*1024*1024);
 check("exact POST size",P.limits.post_request_bytes===56673458&&56673458===4*Math.ceil(P.original_member.bytes/3)+'{"encoding":"base64","content":"'.length+'"}'.length);
 check("normal guard before helper",e.indexOf("activation, binding = load_activation(checkout, evidence)")<e.indexOf("outcome = stager.stage(auth_path)"));
 check("independent PASS mandatory even maintenance_only",e.includes('review.get("status") == "PASS"')&&e.includes('"Actual independent staging review is required"'));
 check("no second local entry",e.includes('"A staging workspace already exists; no second entry"'));
 check("runtime authorization derives actual bound head",e.includes('"expected_head": binding["commit"]')&&!e.includes(I.candidate_commit.sha));
 check("safe bounded receipt-only evidence",e.includes("EVIDENCE_TOTAL_MAX = 512 * 1024")&&e.includes("LOG_MAX = 1024 * 1024")&&w.includes('path: \${{ runner.temp }}/terminal-original-large-blob'));
 check("upload never includes member or token",!w.includes("exact-generated-blob-*")&&!w.includes("verified-sources.json")&&!w.includes("original-gzip-carrier.json"));
 check("receipt-only collect has no stage call",e.slice(e.indexOf("def collect("),e.indexOf("def emit(")).indexOf("stager.stage(")<0);
 for(const [name,pin]of Object.entries(I.source_pins)){
   if(name==="workflow.yml")continue;
   const matches=[...w.matchAll(new RegExp('"'+name.replaceAll(".","\\.")+'":"([a-f0-9]{64})"',"g"))];
   check("all workflow bootstrap literals "+name,matches.length===(name.endsWith(".json")?1:2)&&matches.every(x=>x[1]===pin.sha256));
 }
 for(const [name,source]of [["guard.py",I.unchanged_guard],["native_common.py",I.unchanged_common]]){
   const pin=H.pin(source),matches=[...w.matchAll(new RegExp('"'+name.replaceAll(".","\\.")+'":"([a-f0-9]{64})"',"g"))];
   check("all inherited bootstrap literals "+name,matches.length===2&&matches.every(x=>x[1]===pin.sha256));
 }
 const L=I.carrier_layout;check("original layout exact member",same(P.original_member,Object.fromEntries(Object.keys(P.original_member).map(k=>[k,L.member[k]])))&&L.member.role==="actual_generated_file"&&L.member.mode==="100644"&&L.member.encoding==="utf-8"&&same(P.carrier,L.carrier));
 check("exact original21 chunk count",L.chunks.length===21);
 let raw=0,gzip=0;
 for(const c of L.chunks){
   check("chunk geometry "+c.index,c.index>=0&&c.index<21&&c.count===21&&c.offset===c.index*2097152&&c.raw_chunk.bytes===Math.min(2097152,42505068-c.offset));
   check("chunk same original member "+c.index,c.path==="generated/docs/catalog/sources.json"&&c.original_member.git_blob===P.original_member.git_blob&&c.original_member.bytes===42505068&&c.original_member.sha256===P.original_member.sha256);
   check("original chunk base64 size "+c.index,c.data_encoding==="base64"&&c.data_characters===4*Math.ceil(c.gzip_chunk.bytes/3));
   raw+=c.raw_chunk.bytes;gzip+=c.gzip_chunk.bytes;
 }
 check("whole original size",raw===42505068&&gzip===6176476);
 check("actual44 member recovery",I.actual_custody_receipt.decode.status==="EXACT_ORIGINAL_MEMBERS"&&I.actual_custody_receipt.decode.members===44&&I.actual_custody_receipt.raw_git_objects===43);
 check("concrete connector cap preserved",I.actual_request_rejection.status==="ACTUAL_TOOL_REQUEST_REJECTED_NO_BLOB_CREATE_CONFIRMED"&&I.actual_request_rejection.limit===16777216);
 return {schema:"p196.original-single-blob.author-checks.v1",status:results.every(x=>x.pass)?"PASS_SOURCE_AND_METADATA_CHECKS_RUNTIME_PENDING":"AUTHOR_FINDINGS",passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,results,python_execution:"NOT_RUN",helper_execution:"NOT_RUN",blob_post:"NOT_RUN",native_actions:0,ref_actions:0};
}