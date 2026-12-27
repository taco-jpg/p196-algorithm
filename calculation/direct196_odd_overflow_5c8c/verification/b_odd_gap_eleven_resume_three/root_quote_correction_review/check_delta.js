function reviewQuoteCorrection(I){
const {oldBodies,changedBodies,commit,oldDirectory,oldReview,integrity:U}=I,W=".github/workflows/research-direct196-b-odd-gap-eleven-native.yml",prefix="calculation/direct196_odd_overflow_5c8c/verification/b_odd_gap_eleven_resume_three/preactivation_branch_correction/",get=n=>JSON.parse(changedBodies[prefix+n]),D=get("exact_delta.json"),M=get("manifest.json"),P=get("plan.json"),N=get("unchanged_payload_bindings.json"),WI=get("workflow_inventory.json"),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const old=oldBodies[W],g=D.groups[0],corrected=old.slice(0,g.offset)+g.new+old.slice(g.offset+g.old.length);
ck("exact frozen first parent",commit.parents[0].sha==="8bcf1b56420ba74583fa41cf8c003994b4d2e2b6");
ck("exact successor tree",commit.commit.tree.sha==="3c85bfc479851c777b2895bb9ba05c3b1b7efe74");
ck("complete nine-file delta only one active workflow",commit.files.length===9&&commit.files.filter(f=>f.status==="modified").length===1&&commit.files.every(f=>f.filename===W||f.filename.startsWith(prefix))&&commit.files.find(f=>f.status==="modified").filename===W);
ck("one exact literal span at recorded offset",D.groups.length===1&&old.slice(g.offset,g.offset+g.old.length)===g.old&&old.split(g.old).length===2);
ck("only two double quotes removed",g.old.replace(/"/g,"")===g.new&&g.old.length-g.new.length===2&&corrected.length===old.length-2);
ck("whole literal inverse exact",corrected.replace(g.new,g.old)===old);
for(const [label,s,pin]of [["before",old,D.before],["after",corrected,D.after]])ck(label+" full bytes/SHA/Git",U.bytes(s)===pin.bytes&&U.sha256(s)===pin.sha256&&U.git(s)===pin.git_blob);
ck("new whole workflow binds actual changed-path Git",U.git(corrected)===commit.files.find(f=>f.filename===W).sha);
const bodies={...changedBodies,[W]:corrected};
for(const p of M.files)ck("corrected manifest whole body "+p.path,typeof bodies[p.path]==="string"&&U.bytes(bodies[p.path])===p.bytes&&U.sha256(bodies[p.path])===p.sha256&&U.git(bodies[p.path])===p.git_blob);
for(const f of commit.files)ck("actual candidate body "+f.filename,typeof bodies[f.filename]==="string"&&U.git(bodies[f.filename])===f.sha);
const branch=P.branch,fixture=oldBodies["calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1/test_b_odd_gap_eleven.py"];
ck("unchanged fixture really requires exact unquoted form",fixture.includes('"branches: ["+self.policy["branch"]+"]"')||fixture.includes("'branches: ['+self.policy['branch']+']'"));
ck("corrected workflow satisfies original exact literal",corrected.includes("branches: ["+branch+"]")&&!old.includes("branches: ["+branch+"]"));
ck("same one safe plain YAML branch",/^[A-Za-z0-9_./-]+$/.test(branch)&&branch.startsWith("ci/")&&corrected.split("branches: ["+branch+"]").length===2);
ck("all unchanged baseline selected payloads exact",N.unchanged_original_payloads.length===37&&N.unchanged_original_payloads.every(p=>typeof oldBodies[p.path]==="string"&&U.bytes(oldBodies[p.path])===p.bytes&&U.sha256(oldBodies[p.path])===p.sha256&&U.git(oldBodies[p.path])===p.git_blob));
ck("policy757 pins and31 source/audit pairs unchanged",P.program_pins.retained===757&&P.program_pins.changed===0&&P.program_pins.added===0&&P.program_pins.removed===0&&P.source_audit_bodies.retained===62&&P.source_audit_bodies.changed===0&&commit.files.every(f=>!f.filename.includes("/isolated/")));
ck("same scope and policy digest",eq(P.scope,I.policy.scope)&&P.policy_sha256===U.sha256(oldBodies["calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1/policy.json"]));
ck("same authored unexecuted28/8022",P.prerequisites.commands===28&&P.prerequisites.tests===8022&&P.prerequisites.executed===false);
ck("forty actual inherited workflows and one change",WI.rows.length===40&&oldDirectory.length===40&&WI.rows.filter(r=>r.changed).length===1&&WI.rows.find(r=>r.changed).path===W);
for(const row of WI.rows){const prior=oldDirectory.find(x=>x.path===row.path),after=row.path===W?U.git(corrected):prior?.sha;ck("workflow inventory "+row.path,!!prior&&row.before.git_blob===prior.sha&&row.after.git_blob===after&&row.changed===(row.path===W));}
ck("preserved root integrated review has only the resolved defect",oldReview.static_review.passed===114&&oldReview.static_review.failed.length===1&&oldReview.static_review.failed[0].name==="workflow literal branch satisfies current main fixture");
ck("no execution or original/ref action in correction",P.native_execution===false&&P.original_endpoint_acquisition===false&&P.ref_action===false);
return {schema:"p196.root-j3-quote-only-delta-review.v1",candidate:commit.sha,tree:commit.commit.tree.sha,status:"SOURCE_CONTROL_PASS_NATIVE_PENDING",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),whole_workflow:{bytes:U.bytes(corrected),sha256:U.sha256(corrected),git_blob:U.git(corrected)},prior_root_review:"9c070c4bc91d0acbbac627d8df469fa9249ae0d7",prior_scope_reused:true,native_execution:false,Python_fixture_execution:false,original_acquisition:false,ref_action:false,p196_status:"UNDECIDED"};
}
