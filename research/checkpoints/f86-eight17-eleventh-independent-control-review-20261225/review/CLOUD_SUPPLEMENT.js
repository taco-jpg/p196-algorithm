function reviewCloud(A,D,hashCode,treeCode) {
 const H=new Function("s",hashCode+"return pins(s);");
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checkRows=[];
 function check(check,passed,detail){const row={check,passed:!!passed};if(detail!==undefined)row.detail=detail;checkRows.push(row);}
 check("hash empty known vector",H("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 check("hash abc known vector",H("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"&&H("abc").git_blob_sha1==="f2ba8f84ab5c1bce84a7b441cb1959cfc7093b7f");
 const fresh=Object.fromEntries(D.fresh_complete_bodies.map(r=>[r.path,r]));
 const J=n=>JSON.parse(fresh[n]?.content??A.fresh_complete_bodies[n].content);
 const req=J("CONTROL_REVIEW_REQUIREMENTS.json"),old=J("prior/schema_literal_rejected_ea1/CONTROL_REVIEW_REQUIREMENTS.json"),pins=J("gate_pins.json");
 const expected=JSON.parse(JSON.stringify(old));
 expected.approved_workflow_sha256=H(fresh["WORKFLOW.yml"].content).sha256;
 expected.approved_immutable_input_count=1190;expected.packet_file_count=1192;
 const oldFirst="Read current complete controller and workflow. Verify17 controller and10 workflow inverse groups against actual4b9d original42; all1021 originals and all earlier failures are retained.";
 const newFirst="Read current complete controller and workflow. Verify17 controller and11 workflow inverse groups against actual4b9d original42; all1021 originals and all earlier failures are retained.";
 const appended="Verify the single workflow schema correction against preserved ea1f274 and exact agreement of workflow, controller and pins schema; no controller/native/source/helper change. Original inactive preparation is rejected and retained.";
 check("prior first required check exact",old.required_review_checks[0]===oldFirst);
 expected.required_review_checks[0]=newFirst;expected.required_review_checks.push(appended);
 check("complete requirements exact expected dependent delta",eq(req,expected));
 check("unchanged remaining nine required checks",eq(req.required_review_checks.slice(1,10),old.required_review_checks.slice(1)));
 check("added required check explicitly covers observed defect",req.required_review_checks.length===11&&req.required_review_checks[10]===appended);
 check("workflow inverse count was actually reviewed as eleven",J("WORKFLOW_DELTA.json").group_count===11);
 const actual=Object.fromEntries(D.tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 check("current inventory1192 untruncated",Object.keys(actual).length===1192&&D.tree.truncated===false);
 for(const r of D.fresh_complete_bodies){const p=H(r.content),g=actual[r.path];check("fresh full changed body "+r.path,!!g&&p.git_blob_sha1===r.git_blob_sha1&&p.git_blob_sha1===g.sha&&p.bytes===g.size&&g.mode==="100644");}
 const binding=J("BODY_BINDINGS.json"),manifest=J("SOURCE_MANIFEST.json");
 const rows=Object.fromEntries(binding.files.map(r=>[r.path,r]));
 for(const n of binding.excluded_recursive_and_mutable_metadata){
   const content=fresh[n]?.content??A.fresh_complete_bodies[n]?.content;
   if(content!==undefined)rows[n]={path:n,...H(content),mode:actual[n].mode};
 }
 if(!rows["INDEPENDENT_CONTROL_REVIEW.json"]){const g=actual["INDEPENDENT_CONTROL_REVIEW.json"];rows[g.path]={path:g.path,bytes:g.size,sha256:pins.files[g.path],git_blob_sha1:g.sha,mode:g.mode,body_basis:"Completed pre-offline independent whole-body review; unchanged authenticated identity."};}
 check("complete reconstructed1192 bound rows",Object.keys(rows).length===1192&&eq(Object.keys(rows).sort(),Object.keys(actual).sort()));
 for(const[n,r]of Object.entries(rows)){const g=actual[n];check("current complete body identity "+n,r.bytes===g.size&&r.git_blob_sha1===g.sha&&r.mode===g.mode&&(n==="gate_pins.json"||pins.files[n]===r.sha256));}
 for(const n of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=J(n);check(n+" exact inventory",m.file_count===m.files.length&&eq(m.files.map(r=>r.path).sort(),Object.keys(actual).filter(p=>!m.excluded_recursive_and_mutable_metadata.includes(p)).sort()));for(const r of m.files)check(n+" five-field current row "+r.path,eq(Object.keys(r).sort(),["path","bytes","sha256","git_blob_sha1","mode"].sort())&&r.bytes===rows[r.path].bytes&&r.sha256===rows[r.path].sha256&&r.git_blob_sha1===rows[r.path].git_blob_sha1&&r.mode===rows[r.path].mode);}
 check("pins1191 immutable1190",Object.keys(pins.files).length===1191&&Object.keys(pins.files).filter(n=>n!=="INDEPENDENT_CONTROL_REVIEW.json").length===1190);
 check("inactive exact two-field descriptor",pins.enabled===false&&eq(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pins.files["INDEPENDENT_CONTROL_REVIEW.json"]}));
 check("four exact current code hashes",Object.keys(req.approved_code_sha256).length===4&&Object.entries(req.approved_code_sha256).every(([n,h])=>H(A.fresh_complete_bodies[n].content).sha256===h&&pins.files[n]===h));
 const t=new Function("rows",hashCode+treeCode+"return treeFromFiles(rows);")(Object.values(rows));
 check("actual entire current packet tree",t.sha===D.tree.sha&&t.sha==="d0151662c2854d62d4bc028650cbfbe337ef441a");
 for(const r of D.tree.tree.filter(r=>r.type==="tree"))check("exact recursive tree "+r.path,t.trees[r.path]?.sha===r.sha);
 const sr=JSON.parse(A.fresh_complete_bodies["source_reviews/OuterElevenTenEightSeventeenEleventhSupport.json"].content),target=req.native_source_audits[0];
 check("genuine source and literal audit full pins",H(A.fresh_complete_bodies[target.source_file].content).sha256===target.source_sha256&&H(A.fresh_complete_bodies[target.audit_file].content).sha256===target.audit_sha256&&sr.source.sha256===target.source_sha256&&sr.audit.sha256===target.audit_sha256);
 check("full17/14 reviewed type uncompiled",sr.original_binders===17&&sr.original_premises===14&&sr.new_premises===0&&sr.literal_support.length===33&&sr.native_acceptance===null&&sr.status==="PASS_UNCOMPILED");
 const failed=checkRows.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"BLOCKED":"PASS",basis:"Retained full Git bodies and identities; JavaScript DATA-only supplement after executor offline. No new local execution is asserted.",checks:checkRows.length,passed:checkRows.length-failed.length,failed,all_checks:checkRows,corrected_reviewer_predicate:{original_local_result:"SUCCESSOR_CHECK_RESULT.json",original_sha256:"76e381e61818f225089174874710bc2d78b000d53fe40ae10ca1bb452c8a1aa4",original_checks:6333,original_passed:6332,original_failure:"requirements only dependent updates",disposition:"The reviewer omitted the two explicit required_review_checks descriptive changes from its expected metadata delta. This supplement checks the complete exact old-to-new JSON, including both changes. The original failed local result is retained and not relabelled."},bindings:Object.values(rows),actual_tree:D.tree,calculated_trees:t.trees,requirements:req};
}
