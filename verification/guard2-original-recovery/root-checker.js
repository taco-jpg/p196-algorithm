return function rootRecovery6(H,sourceRaw,externals,heldLogRaw,heldInventory){
 const checks=[];function need(value,code){checks.push({code,pass:!!value});if(!value)throw Error(code);}
 const equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y),same=(x,y)=>x.bytes===y.bytes&&x.sha256===y.sha256&&x.git_blob===y.git_blob;
 const S=JSON.parse(sourceRaw),R={};need(S.records.length===23,"complete-domain-23");
 for(const record of S.records){const raw=typeof record.complete_utf8==="string"?record.complete_utf8:externals[record.role];need(typeof raw==="string"&&!Object.hasOwn(R,record.role),"unique-complete:"+record.role);need(same(H.pin(raw),record.identity),"whole-identity:"+record.role);R[record.role]=raw;}
 const old=JSON.parse(R["history/recovery5-source.json"]),O=Object.fromEntries(old.records.map(x=>[x.role,x.complete_utf8])),C=JSON.parse(R["evidence/whole-correspondence.json"]);
 need(C.pairs.length===13&&C.pairs.reduce((n,p)=>n+p.spans.length,0)===54,"exact-pairs-and-span-domain");
 for(const p of C.pairs){need(same(H.pin(p.before.complete_utf8),p.before.identity)&&same(H.pin(p.after.complete_utf8),p.after.identity),"pair-identities:"+p.role);need(p.before.complete_utf8===O[p.role]&&p.after.complete_utf8===R[p.role],"pair-source-selection:"+p.role);
 let forward=p.before.complete_utf8;for(const s of p.spans){need(forward.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,"span-before:"+p.role+":"+s.offset_utf16);forward=forward.slice(0,s.offset_utf16)+s.after+forward.slice(s.offset_utf16+s.before.length);}need(forward===p.after.complete_utf8,"complete-forward:"+p.role);
 let reverse=forward;for(const s of p.spans.slice().reverse()){need(reverse.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after,"span-after:"+p.role+":"+s.offset_utf16);reverse=reverse.slice(0,s.offset_utf16)+s.before+reverse.slice(s.offset_utf16+s.after.length);}need(reverse===p.before.complete_utf8,"complete-inverse:"+p.role);}
 const before=JSON.parse(O["selection.json"]),current=JSON.parse(R["selection.json"]),allowed=["chunks","blob_posts","requests","received_bytes","sent_bytes"];
 need(equal(Object.keys(before.limits),Object.keys(current.limits)),"unchanged-limit-domain");for(const k of Object.keys(before.limits))if(!allowed.includes(k))need(before.limits[k]===current.limits[k],"literal-limit:"+k);
 need(equal(allowed.map(k=>current.limits[k]),[60,60,64,33554432,43008000]),"five-size-caps");
 const target={run_id:52749030482,run_attempt:1,job_id:163261009982,head:"46a236f0c9017a43823fa609f8a2f3db66ff2f41",workflow_path:".github/workflows/verify-outercatalog-hosted-diagnostic.yml",artifact_id:18239738118,artifact_name:"hosted-outercatalog-52749030482-1",archive:{bytes:31446867,sha256:"ff4cad4d814420d501d574bc3d89ff0e8e6bdbed03d5e94ff83997b2292ccd2f"}};
 need(equal(current.target,target),"exact-successful-original-target");
 need(equal(current.permission_scope,before.permission_scope)&&current.workflow_path===before.workflow_path,"literal-permission-and-workflow-scope");
 need(current.main_before===null&&current.source_review===null&&current.execution===null,"no-fabricated-authority");
 const expectedTail=O["relay.py"].slice(O["relay.py"].indexOf("RUN_URL = ")).replace('value.get("conclusion") == "failure"','value.get("conclusion") == "success"').replace('"source_run_conclusion": "failure" if len(self.metadata) == 2 else None','"source_run_conclusion": "success" if len(self.metadata) == 2 else None');
 need(R["relay.py"].slice(R["relay.py"].indexOf("RUN_URL = "))===expectedTail,"complete-function-tail-only-two-conclusion-literals");
 need(R["relay.py"].slice(0,R["relay.py"].indexOf("TARGET = "))===O["relay.py"].slice(0,O["relay.py"].indexOf("TARGET = ")),"literal-import-prefix");
 const functionBlocks=raw=>{const points=[...raw.matchAll(/^    def (test_[^(]+)\(/gm)];return points.map((m,i)=>({name:m[1],raw:raw.slice(m.index,i+1<points.length?points[i+1].index:raw.indexOf("\n\ndef main():",m.index)).trimEnd()}));};
 const ot=functionBlocks(O["test_relay.py"]),nt=functionBlocks(R["test_relay.py"]);need(ot.length===11&&nt.length===11,"eleven-owned-cases");
 for(let i=0;i<11;i++)if(![2,8,10].includes(i))need(ot[i].name===nt[i].name&&ot[i].raw===nt[i].raw,"literal-owned-case:"+ot[i].name);
 need(nt[2].raw===ot[2].raw.replace('("conclusion", "success"), ("status", "in_progress")','("conclusion", "failure"), ("status", "in_progress")'),"case03-reject-failure");
 need(nt[8].raw===ot[8].raw.replace('M.LIMITS["requests"], 47','M.LIMITS["requests"], 64').replace('M.LIMITS["blob_posts"], 43','M.LIMITS["blob_posts"], 60'),"case09-counters");
 const exact11=ot[10].raw.replaceAll("22413593","31446867").replaceAll("393497","513875").replaceAll("_43_post_fit","_60_post_fit").replaceAll(", 43)",", 60)").replaceAll(", 47)",", 64)").replaceAll("42 * 524288","59 * 524288").replaceAll("(43 * 524288","(60 * 524288");
 need(nt[10].raw===exact11,"case11-exact-current-size");
 const custody=JSON.parse(R["evidence/Guard2-log-custody.json"]),observation=JSON.parse(R["terminal-observation.json"]);
 need(custody.original_log.text===heldLogRaw,"Root-held-original-log-equality");
 need(same(H.pin(heldLogRaw),observation.original_log),"Root-held-original-log-identity");
 need(equal(observation.publication,heldInventory),"Root-held-complete-original-inventory-equality");
 need(observation.publication.files.length===277&&observation.publication.total_bytes===31301966,"complete-original-inventory-domain");
 need(observation.terminal.status==="PASS_HOSTED_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AXIOMS"&&observation.terminal.proof_processes_started===51&&observation.terminal.replay_count===25,"reported-native-terminal-only");
 need(observation.actual_owned_method_outcomes===null&&observation.individual_process_exits===null&&observation.full_result_body_acquired===false,"whole-original-result-still-pending");
 const fit=JSON.parse(R["budget-fit.json"]);need(fit.terminal_format_bytes.complete_manifest===52662&&fit.terminal_format_bytes.receipt_with_maximal_allowlisted_headers===43037,"terminal-format-fits-unchanged-caps");
 need(Math.ceil(target.archive.bytes/current.limits.raw_chunk_bytes)===60&&target.archive.bytes-59*524288===513875,"complete-chunk-arithmetic");
 const wf=R["workflow.yml"];need(wf.indexOf("Exercise eleven")<wf.indexOf("Transfer the one fixed")&&!wf.includes("continue-on-error"),"mandatory-owned-cases-before-acquisition");
 return {schema:"p196.Recovery6.Root-independent-source-check.v1",status:"PASS_SOURCE_ONLY",conditions:checks.length,checks,scope:"Exact current finite source changes and Root-held LOG/inventory bindings; mandatory Python and original archive validation remain pending.",source:H.pin(sourceRaw),original_archive_requests:0,original_LOG_requests:0,Python:null,native_acceptance:null};
};