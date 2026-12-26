function checkRepair(I,H,P){
const C=[],A=(id,p)=>C.push({id,passed:!!p}),E=(a,b)=>JSON.stringify(a)===JSON.stringify(b),T=k=>I.records[k].content;
for(const[k,r]of Object.entries(I.records)){const h=H(r.content);for(const f of["bytes","sha256","git_blob"])A(k+":"+f,h[f]===r[f]);if(r.reported_git)A(k+":returnedGit",h.git_blob===r.reported_git);}
const old=T("baseline_source"),now=T("current_source"),audit=T("current_audit"),prior=JSON.parse(T("baseline_review")),ds=P.declarations(old),ns=P.declarations(now),target="one_seven_second_scalar";
const a="(x b c : Nat) (hx : x ≤ 18)",b="(x b c : Nat) (_hx : x ≤ 18)";
A("baseline schema",prior.schema==="p196-independent-source-api-review-v1");A("baseline passed source only",prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.checks_failed===0&&prior.native_acceptance===false);
A("baseline paired",prior.reviewed_commit===I.baseline_pair&&prior.source.commit===I.baseline_pair&&prior.audit.commit===I.baseline_pair);
for(const[k,r]of[["baseline_source",prior.source],["baseline_audit",prior.audit]]){const h=H(T(k));A(k+":priorPin",h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob&&r.git_blob===r.git_blob_sha1);}
A("current paired",I.records.current_source.commit===I.current_pair&&I.records.current_audit.commit===I.current_pair);
A("unique old frame",old.split(a).length===2);A("unique new frame",now.split(b).length===2);A("whole forward",old.replace(a,b)===now);A("whole inverse",now.replace(b,a)===old);A("one UTF8 byte",H(now).bytes-H(old).bytes===1);
let at=0;while(at<old.length&&old[at]===now[at])at++;const line=old.slice(0,at).split("\n").length,column=at-old.lastIndexOf("\n",at-1);
A("only underscore inserted",now[at]==="_"&&old.slice(at)===now.slice(at+1));A("same measured binder site",line===115&&column===20&&old.split("\n")[114].slice(18).startsWith("(hx : x ≤ 18)"));A("audit exact",audit===T("baseline_audit"));
A("12 declarations",ds.length===12&&ns.length===12);A("ordered identities",E(ds.map(d=>[d.name,d.private,d.kind]),ns.map(d=>[d.name,d.private,d.kind])));
for(let j=0;j<ds.length;j++){A(ds[j].name+":body",ds[j].body===ns[j]?.body);if(ds[j].name!==target){A(ds[j].name+":whole",ds[j].whole===ns[j]?.whole);A(ds[j].name+":header",ds[j].raw_type===ns[j]?.raw_type);}}
const d=ds.find(x=>x.name===target),n=ns.find(x=>x.name===target);
A("private helper",d.private&&n.private);A("bound retained",d.raw_type.replace("(hx : x ≤ 18)","(_hx : x ≤ 18)")===n.raw_type);
A("binder unused",!/\bhx\b/.test(d.body)&&!/\b_hx\b/.test(n.body));
A("caller positional",!/\bone_seven_second_scalar[\s\S]*?\(hx\s*:=/.test(now.slice(now.indexOf("private theorem growing_one_seven_six"))));
A("private arguments",E(P.explicitArguments(d.raw_type),["x","b","c","hx","hb","hc","hback","hout"])&&E(P.explicitArguments(n.raw_type),["x","b","c","_hx","hb","hc","hback","hout"]));

const pub=ns.filter(x=>!x.private),oe=P.auditExamples(audit),mod="P196.Actual196NongrowthAdjacency.OneSevenSixCarryPortIncomingProfile";
const ep=mod+".actual196_one_seven_six_carry_port_incoming_profile",raw=pub[0].raw_type,full=raw.trim(),args=P.explicitArguments(raw);
A("full1 endpoint",pub.length===1&&pub[0].name===ep.slice(mod.length+1));A("full1 audit",oe.length===1);
A("raw literal equality",raw===oe[0].raw_type);A("raw1263",H(raw).bytes===1263);A("trim1257",H(full).bytes===1257);
A("eleven callers",E(args,["k","W","d","hk","hcanon","hW","h0","h1","h2","hlow","hhigh"]));
A("audit application",oe[0].body.trim()==="by\n  exact "+ep+" "+args.join(" "));
for(const k of["raw_public_types","raw_expanded_types"])A("prior:"+k,prior[k][ep]===raw);
for(const k of["full_public_types","full_expanded_types"])A("prior:"+k,prior[k][ep]===full);
const im=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),op=s=>[...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
A("Foundation-only",E(im(now),["P196.Foundations.LychrelDigitSums"])&&E(im(old),im(now)));A("audit import",E(im(audit),[mod]));
A("options unchanged",E(op(old),op(now))&&E(op(audit),op(T("baseline_audit"))));
A("no bypass",!/\b(sorry|admit|native_decide|run_tac)\b|^\s*(unsafe\s+)?axiom\s/m.test(now));
for(const[k,s]of[["source",now],["audit",audit]])A(k+":qualified print",E([...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[ep]));
const ac=JSON.parse(T("saved_acceptance")),err=T("saved_errors"),stage=ac.stages.find(s=>s.name==="02-compile");
A("one exact diagnostic",err.trim().split("\n").length===1&&err.includes(mod.replaceAll(".","/")+".lean:115:19: error: unused variable \u0060hx\u0060"));
A("valid saved partial",ac.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&ac.transcript_valid===true&&ac.partial_acceptance_verified===true);
A("saved199PASS",ac.checks_passed===199&&ac.checks_failed===0&&ac.checks.length===199&&ac.checks.every(c=>c.pass));
A("actual identity",E(ac.identity,{head:"5516874301f792bbc505349ecf2e1aed9a750829",run_id:52002580912,job_id:160786071035,run_attempt:1}));
A("only failed compile",E(ac.failed_stages,["02-compile"])&&stage.module===mod&&stage.kind==="compile"&&stage.status==="FAILED"&&stage.returncode===1);
A("measured exact old source",stage.source_hashes_before[mod]===H(old).sha256&&stage.source_hashes_after[mod]===H(old).sha256);
A("failed object null",stage.object_hashes_before[mod]===null&&stage.object_hashes_after[mod]===null);A("no timeout or interrupt",stage.timed_out===false&&stage.interrupted===false);
A("Fourteen accepted separately",ac.accepted_module_count===1&&ac.accepted_endpoint_count===1&&ac.accepted[0].module==="P196.Actual196NongrowthAdjacency.FourteenThirteenNineIncomingProfile"&&ac.accepted[0].stage_receipts.length===3&&ac.accepted[0].stage_receipts.every(r=>r.status==="PASS"));
A("failed OneSeven not accepted",E(ac.partition.failed,[mod])&&!ac.verified_accepted_modules.includes(mod)&&ac.full_cohort_native_acceptance===false);
A("four unattempted",E(ac.partition.unattempted,["P196.Actual196NongrowthAdjacency.SixteenNineNineFivePredecessorProfile","P196.Actual196NongrowthAdjacency.TenSixFifteenIncomingProfile","P196.Actual196NongrowthAdjacency.FiveThreeSevenIncomingProfile","P196.Actual196NongrowthAdjacency.TwoElevenNineWrapObstruction"]));

const de=JSON.parse(T("author_delta")),api=JSON.parse(T("author_api")),fi=JSON.parse(T("author_failure")),cp=JSON.parse(T("author_checkpoint")),ma=JSON.parse(T("author_manifest"));
A("author actual before declaration",de.complete_declaration_before===d.whole.trim());A("author actual after declaration",de.complete_declaration_after===n.whole.trim());
A("author public unchanged",de.complete_public_declaration_before===ds.filter(x=>!x.private)[0].whole.trim()&&de.complete_public_declaration_after===pub[0].whole.trim());
A("author origins",api.source.commit===I.current_pair&&api.audit.commit===I.current_pair&&api.source_snapshot===I.current_pair&&api.audit_snapshot===I.current_pair);
for(const k of["raw_public_types","raw_expanded_types"])A("author:"+k,api[k][ep]===raw);
for(const k of["full_public_types","full_expanded_types"])A("author:"+k,api[k][ep]===full);
A("author caller map",api.explicit_argument_counts[ep]===11&&E(api.argument_order[ep],args));
A("author exact diagnostic",fi.exact_diagnostic===err);A("author original identity",E(fi.original_identity,ac.identity));A("author partition",E(fi.partition,ac.partition));
A("author native pending",fi.current_repair_native_acceptance===false);
A("failure locator resolved",cp.original_failure_publication_pending===false&&cp.original_failure.immutable_locator.commit===I.records.saved_acceptance.commit&&cp.original_failure.diagnostic.commit===I.records.saved_errors.commit);
A("checkpoint pending native",cp.native_acceptance===false&&cp.source_pair===I.current_pair);
A("manifest paired",ma.source_snapshot===I.current_pair&&ma.source_repair_native_acceptance===false);
for(const role of["current_source","current_audit"]){const r=I.records[role],m=ma.paired_files.find(m=>m.path===r.path);A("manifest:"+role,!!m&&m.commit===I.current_pair&&m.bytes===r.bytes&&m.sha256===r.sha256&&m.git_blob===r.git_blob);}
for(const role of["author_delta","author_api","author_failure","author_checkpoint"]){const r=I.records[role],m=ma.complete_document_inputs.find(m=>m.path===r.path);A("manifest:"+role,!!m&&m.bytes===r.bytes&&m.sha256===r.sha256&&m.git_blob===r.git_blob);}
const blockers=C.filter(c=>!c.passed);return{schema:"p196-independent-one-seven-unused-binder-static-review-v1",status:blockers.length?"BLOCKED":"PASS",checks_passed:C.length-blockers.length,checks_failed:blockers.length,checks:C,blockers,observed_api:{endpoint:ep,raw_type:raw,full_type:full,argument_order:args,raw_bytes:H(raw).bytes,trimmed_bytes:H(full).bytes},observed_delta:{declaration:target,before:a,after:b,byte_delta:1,line,column,full_forward_inverse:true},previous_review_checks_reused:prior.checks_passed,previous_review_checks_reexecuted:0,scalar_census_invocations:0,native_invocations:0,original_endpoint_calls:0,binary_reads:0,intake_invocations:0,ref_mutations:0};
}
