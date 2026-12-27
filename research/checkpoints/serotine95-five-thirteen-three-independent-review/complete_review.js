function completeFiveThirteenReview(I,M,U,G) {
  const R=reviewFiveThirteen(I,U,G), checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:G(b,U)};};
  const ep=R.endpoints[0],Q=I.receipt_custody,qr=JSON.parse(Q.qualification),rp=pin(Q.receipt),qp=pin(Q.qualification);
  C("native review schema",R.schema==="p196-independent-source-api-review-v1");
  C("source API pass remains native pending",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&!R.native_acceptance&&!R.lean_parse_verified);
  C("exact paired source under review",R.reviewed_commit===I.pair.sha&&R.source.commit===I.pair.sha&&R.audit.commit===I.pair.sha);
  C("one exact endpoint and full type",R.endpoints.length===1&&Object.keys(R.full_public_types).length===1&&Object.keys(R.full_expanded_types).length===1&&R.full_public_types[ep]===R.full_expanded_types[ep]);
  C("source and audit use required git_blob_sha1",/^[a-f0-9]{40}$/.test(R.source.git_blob_sha1)&&/^[a-f0-9]{40}$/.test(R.audit.git_blob_sha1));
  C("base checks clear",R.checks_passed===137&&R.checks_failed===0&&R.blockers.length===0);
  C("twenty substantive manual findings",M.length===20&&new Set(M.map(x=>x.id)).size===20&&M.every(x=>x.finding.length>80));
  C("all caller arguments retained",R.explicit_argument_counts[ep]===13&&R.argument_order.join(" ")==="k W b c d hk hcanon hW hbb hcb h0 h1 h2");
  C("exact unchanged receipt pin",eq(rp,Q.expected_receipt));
  C("qualification full bytes and blob",qp.bytes===Q.expected_qualification.bytes&&qp.git_blob_sha1===Q.expected_qualification.git_blob_sha1);
  C("actual receipt carrier sole closure pair",Q.carrier.sha==="4eb2dcfe5541e923e036af1ead616a8ddcc624e7"&&eq(Q.carrier.parents.map(x=>x.sha),[Q.closure_pair.sha]));
  C("closure pair actual parent is reviewed author documents",eq(Q.closure_pair.parents.map(x=>x.sha),[I.docs.sha]));
  C("review publication base follows actual receipt carrier",eq(Q.review_base.parents.map(x=>x.sha),[Q.carrier.sha]));
  const receiptPath=I.source.path ? I.source.path : R.source.path.replace(/sources\/.+$/,"PUBLICATION_READBACK.json");
  const stem=R.source.path.replace(/sources\/.+$/,"");
  C("actual receipt path bound to complete saved blob",Q.carrier_delta.some(x=>x.path===stem+"PUBLICATION_READBACK.json"&&!x.previous&&x.current.sha===rp.git_blob_sha1));
  C("actual qualification path bound to complete blob",Q.carrier_delta.some(x=>x.path===stem+"RECEIPT_PUBLICATION_QUALIFICATION.json"&&!x.previous&&x.current.sha===qp.git_blob_sha1));
  C("failed sole receipt plan preserved",qr.old_receipt_only_commit===null&&qr.old_receipt_only_plan_fulfilled===false&&qr.old_receipt_only_tree==="32cac549a97c9668c70673e1afd5ab22ef841785");
  C("actual amendment uses unchanged paired source",qr.paired_source_commit===I.pair.sha&&qr.author_docs_commit===I.docs.sha&&qr.source_and_audit_unchanged===true&&eq(qr.receipt_exact_pin,rp));
  C("no original or accepted proof execution",R.original_endpoint_requests===0&&R.accepted_proof_replays===0&&R.new_scalar_diagnostics_reexecuted===0&&R.native_actions===0);
  const findDoc=n=>I.documents.find(x=>x.path.endsWith("/"+n)).content;
  const authorFn=new Function("return "+findDoc("check_source.js"))(),AU=new Function("return "+findDoc("evidence_utils.js"))();
  const AR=authorFn(JSON.parse(findDoc("AUTHOR_INPUTS.json")),AU),AE=JSON.parse(findDoc("AUTHOR_CHECKS.json"));
  C("pure author checker reproduces from complete saved documents",eq(AR,AE)&&AR.checks_passed===94&&AR.checks_failed===0);
  C("historical occupancy wrapper not represented as reproduced",R.historical_occupancy_chunks_retrieved_by_reviewer===0&&R.author_checks_attributed.scope.includes("historical occupancy wrapper not rerun"));
  const failed=checks.filter(x=>!x.pass);
  return {...R,status:failed.length?"SOURCE_API_REVIEW_BLOCKED":R.status,
    contract_and_publication_checks:checks,contract_checks_passed:checks.length-failed.length,contract_checks_failed:failed.length,
    checks_failed:R.checks_failed+failed.length,blockers:[...R.blockers,...failed.map(x=>x.name)],
    manual_findings:M,manual_findings_count:M.length,
    author_receipt_custody:{commit:Q.carrier.sha,path:stem+"PUBLICATION_READBACK.json",...rp,
      qualification:{path:stem+"RECEIPT_PUBLICATION_QUALIFICATION.json",...qp},
      actual_parent:Q.closure_pair.sha,old_sole_path_plan_fulfilled:false,
      qualification_text:"Complete pre-existing receipt bytes are now authenticated at the actual carrier tree. A Contents endpoint returned 404; exact Git tree metadata plus the already acquired full blob establish path and content. The separate closure source is outside this review."},
    separate_width_five_closure_reviewed:false};
}
