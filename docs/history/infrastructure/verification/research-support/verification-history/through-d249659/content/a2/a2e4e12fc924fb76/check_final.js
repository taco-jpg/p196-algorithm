function verify(X,H) {
 const checks=[];const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function ok(name,x){checks.push({name,passed:!!x});}
 const A=X.manifest,T=X.template,M="d84d3159d57225eef6a2940feebff8eb64b28911",W=".github/workflows/p196-terminal-three.yml",WS="6386f4cf3bc5f8104a081e8778ec6a06cd706467",NT="e62d6371e2cac9e06027350676d4c98795f73a03";
 ok("Exact physical candidate commit/tree/sole actual M parent",X.commit.sha===X.candidate&&X.commit.tree.sha===NT&&eq(X.commit.parents.map(p=>p.sha),[M]));
 ok("Exact detached manifest pointer",X.commit.message.split("\n").filter(x=>x.startsWith("Terminal-CI-Manifest: ")).length===1&&X.commit.message.includes("Terminal-CI-Manifest: "+H.pin(X.manifest_raw).git_blob));
 ok("Actual parent/base/event.before binding",A.base_commit===M&&eq(A.parents,[M])&&A.event_before===M);
 ok("Explicit maintenance-only finalization",A.mode==="maintenance_only");
 const changed=Object.keys({...T,...A}).filter(k=>!eq(T[k],A[k])).sort();
 ok("Only eight declared manifest finalization fields",eq(changed,["mode","base_commit","parents","event_before","independent_control_review","activation_scope","original_maintenance_custody","preserved_run10"].sort()));
 for(const key of ["reviewed_files","unchanged_policy_files","reviewed_maintenance_files","reviewed_generated_outputs","delta","unknown_prior_runs_untouched"])
  ok("Literal inherited "+key,eq(A[key],T[key]));
 ok("Unchanged72/10/6/12 exact identity counts",Object.keys(A.reviewed_files).length===72&&Object.keys(A.unchanged_policy_files).length===10&&Object.keys(A.reviewed_maintenance_files).length===6&&Object.keys(A.reviewed_generated_outputs).length===12);
 ok("Selected full workflow exact body pin",H.pin(X.workflow).git_blob===WS&&eq(H.pin(X.workflow),{bytes:A.reviewed_files[W].bytes,sha256:A.reviewed_files[W].sha256,git_blob:A.reviewed_files[W].git_blob}));
 ok("Only reviewed depth8-to11 body delta",X.workflow.replace("fetch-depth: 11","fetch-depth: 8")===X.original_workflow);
 ok("Exactly bounded maintenance11/native1 depths",eq([...X.workflow.matchAll(/fetch-depth: (\d+)/g)].map(x=>Number(x[1])),[11,1]));
 const boots=[...X.workflow.matchAll(/"([a-z_]+\.py)":"([0-9a-f]{64})"/g)];
 ok("All six workflow bootstrap hashes match exact reviewed rows",boots.length===6&&boots.every(m=>A.reviewed_files[A.packet+"/"+m[1]]?.sha256===m[2]));
 ok("Mandatory maintenance implementation unchanged",H.pin(X.maintenance_source).git_blob==="d7e40b3aa4db9e64d55578f80163026edb559334");
 ok("Native retains successful same-run maintenance prerequisite",X.workflow.includes("needs: maintenance")&&X.workflow.includes("needs.maintenance.result == 'success'")&&X.workflow.includes("needs.maintenance.outputs.native_ready == 'true'"));
 ok("Maintenance-only code cannot mark native ready",X.maintenance_source.includes('elif activation["mode"] == "native":')&&X.maintenance_source.includes('"GENERATED_PATCH_REQUIRES_REVIEW_NATIVE_BLOCKED"'));
 ok("Mandatory generated patch/status behavior remains literal",X.maintenance_source.includes('result["status"] = "GENERATED_PATCH_REQUIRES_REVIEW_NATIVE_BLOCKED"')&&X.workflow.includes("Preserve actual maintenance and exact generated-output patch"));
 ok("Actual M origin confirmed independently",X.actual_M.sha===M&&X.actual_M.tree.sha==="73da782f885cb08b7357ee093b5ed7e4bf17ab44"&&X.actual_M.parents[0].sha==="d134080f0b5ec0757be56e360a0a78642388fd5c");
 ok("Original successful publication bound",A.original_maintenance_custody.actual_M===M&&A.original_maintenance_custody.actual_run===52823058056&&A.original_maintenance_custody.actual_publication_receipt.git_blob==="a590ca9ddd9f96af1d0c7b9f8a2478feb876a0ce");
 ok("Complete actual e005 remote readback bound",eq(A.original_maintenance_custody.whole_e005_remote_readback,X.actual_publication.original_member_remote_readback)&&X.actual_publication.original_member_remote_readback.git_blob==="e00539a1bf4aafd88ddd473e78fc7b32e30d89e8"&&X.actual_publication.original_member_remote_readback.bytes===42505068);
 ok("All original evidence map pins bound",eq(A.original_maintenance_custody.original_run10_evidence,X.actual_evidence_map));
 ok("Actual run10 adds no maintenance/native acceptance",A.preserved_run10.native_actions===0&&A.preserved_run10.maintenance_actions===0&&A.preserved_run10.provider_actions===0);
 ok("Exactly one workflow leaf compare",X.compare.status==="ahead"&&X.compare.ahead_by===1&&X.compare.total_commits===1&&X.compare.files.length===1&&X.compare.files[0].filename===W&&X.compare.files[0].sha===WS);
 const expect=[...X.actual_publication.verified_targets.map(t=>({path:t.path,sha:t.git_blob})),{path:W,sha:WS}].sort((a,b)=>a.path.localeCompare(b.path));
 const actual=X.total16.files.map(f=>({path:f.filename,sha:f.sha})).sort((a,b)=>a.path.localeCompare(b.path));
 ok("Exact16 total path scope over two commits",X.total16.ahead_by===2&&X.total16.total_commits===2&&actual.length===16&&eq(actual,expect));
 ok("No publication helper/hook/source modification in N",X.compare.files.every(f=>f.filename===W));
 ok("Existing repository/ref and normal push scope unchanged",A.repository===T.repository&&A.ref===T.ref&&A.packet===T.packet&&A.workflow===T.workflow&&X.workflow.includes("research/direct196-terminal-three-5c8c"));
 ok("No write permission in selected maintenance/native workflow",!X.workflow.includes("contents: write")&&X.workflow.includes("contents: read")&&X.workflow.includes("actions: read"));
 ok("Complete actual11-commit ancestry through original frozen snapshot",X.actual_ancestry.chain.length===11&&X.actual_ancestry.chain[0]===X.candidate&&X.actual_ancestry.chain[10]==="cf4728ea95099162c42d3c51013b7abde02d32b2"&&X.actual_ancestry.commits.every((c,i)=>c.sha===X.actual_ancestry.chain[i]&&(i===10||(c.parents.length===1&&c.parents[0].sha===X.actual_ancestry.chain[i+1]))));
 ok("Selected shallow11 is exactly sufficient",X.original_ancestry.required_commit_depth===11&&X.actual_ancestry.chain.length===11);
 return {schema:"p196.actual-M-workflow-only-finalization-checks.v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks};
}
return verify;