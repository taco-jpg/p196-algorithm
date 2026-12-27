function checkEightThirteenFiveContract(R,E,H,L,C){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const module="P196.Actual196NongrowthAdjacency.EightThirteenFiveIncomingProfile",ep=module+".actual196_eight_thirteen_five_incoming_profile",pub=L.declarationList(E.current_source.text).filter(x=>!x.private),aud=L.auditList(E.current_audit.text);
 ck("native source-review schema",R.schema==="p196-independent-source-api-review-v1");
 ck("source-only pass",R.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("module and endpoint",R.module===module&&eq(R.endpoints,[ep]));
 ck("actual current origin",R.reviewed_commit==="0a5767d92c10e7ed999433fd97171acde3867bc7"&&R.reviewed_commit===E.current_metadata.sha);
 ck("actual current tree",E.current_metadata.tree.sha==="73eed3f5b0293b81130692c435fceb4290d1c981");
 ck("actual sole source parent",eq(E.current_metadata.parents.map(x=>x.sha),[E.original_pair.sha]));
 ck("original exact pair additions",E.original_delta.length===2&&E.original_delta.every(x=>x.status==="added"));
 ck("exact correction and qualification",E.current_delta.length===2&&E.current_delta.filter(x=>x.status==="modified").length===1&&E.current_delta.filter(x=>x.status==="added").length===1);
 ck("actual author binding",R.current_author_commit==="107580527fe541edc40767ed38be7eeb2fd5082b"&&R.current_author_commit===E.author.metadata.sha);
 ck("actual author sole parent",eq(E.author.metadata.parents.map(x=>x.sha),[R.reviewed_commit]));
 ck("twelve author additions",E.author.delta.length===12&&E.author.delta.every(x=>x.status==="added"&&!x.path.includes("/sources/")));
 ck("twelve complete author reads",E.author.read_records.length===12&&E.author.read_records.every(x=>x.commit===R.current_author_commit&&H(x.text).git_blob===x.binding.entry.sha&&H(x.text).bytes===x.binding.entry.size));
 for(const role of ["source","audit"]){const r=E["current_"+role],p=R[role];ck("native "+role+" origin",p.commit===R.reviewed_commit&&p.path===r.path);ck("native "+role+" pin",p.bytes===H(r.text).bytes&&p.sha256===H(r.text).sha256&&p.git_blob_sha1===H(r.text).git_blob);}
 ck("one public theorem and audit",pub.length===1&&aud.length===1&&R.explicit_imported_types===1);
 ck("full public map",eq(R.full_public_types,{[ep]:pub[0].raw_type.trim()}));
 ck("full imported map",eq(R.full_expanded_types,{[ep]:aud[0].raw_type.trim()}));
 ck("raw type maps",eq(R.raw_public_types,{[ep]:pub[0].raw_type})&&eq(R.raw_expanded_types,{[ep]:aud[0].raw_type}));
 ck("literal byte identity",R.full_expanded_audit_matches_public_type_byte_for_byte===true&&pub[0].raw_type===aud[0].raw_type);
 ck("seven callers",eq(R.explicit_arguments[ep],["k","W","d","hcanon","h0","h1","h2"])&&R.explicit_argument_counts[ep]===7);
 ck("character and UTF8 distinction",eq([R.type_lengths[ep].raw_characters,R.type_lengths[ep].trimmed_characters,R.type_lengths[ep].raw_utf8_bytes,R.type_lengths[ep].trimmed_utf8_bytes],[1449,1443,1553,1547]));
 ck("all returned witnesses",eq(R.shared_witnesses,["r","L"])&&eq(R.growing_witnesses,["b","t"]));
 ck("all branch inventories",eq(R.public_field_inventory,C.public_field_inventory)&&eq(Object.values(R.public_field_inventory).map(x=>x.length),[7,13,17]));
 ck("no added hypotheses",R.caller_premises_added.length===0);
 ck("all independent checks exact",R.checks_passed===209&&R.checks_failed===0&&eq(R.independent_source_checks,C)&&C.checks.every(x=>x.pass));
 ck("no blockers",eq(R.blockers,[]));

 const authorResult=JSON.parse(E.author.files["AUTHOR_CHECK_RESULT.json"]),bind=JSON.parse(E.author.files["SOURCE_BINDINGS.json"]);
 ck("separate author69",R.author_checks.checks_passed===69&&R.author_checks.checks_failed===0&&authorResult.checks_passed===69&&authorResult.checks_failed===0);
 ck("whole author runner reproduced",R.author_reproduction.status==="PASS"&&R.author_reproduction.whole_saved_runner===true&&JSON.parse(R.author_reproduction.stdout).checks===69);
 ck("exact author source inputs",E.author.input.source===E.current_source.text&&E.author.input.original_source===E.original_source.text&&E.author.input.audit===E.current_audit.text);
 ck("current author source binding",bind.source_commit===R.reviewed_commit&&bind.source.git_blob===R.source.git_blob_sha1&&bind.audit.git_blob===R.audit.git_blob_sha1);
 const accepted=JSON.parse(E.generic_acceptance.text).accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.TwoElevenThirteenAffineIncomingProfile");
 ck("exact saved donor record",eq(norm(E.author.input.accepted_generic_record),norm(accepted))&&E.author.input.accepted_generic_source===E.generic_source.text);
 ck("precise repair declaration boundary",R.repair.bytes_added===37&&R.repair.declaration_types_unchanged===13&&R.repair.other_complete_declarations_unchanged===12&&R.repair.accepted_helper_wholes_unchanged===9);
 ck("no invented source failure",R.repair.observed_native_failure===false&&JSON.parse(E.current_preventive_record.text).native_failure_of_this_source_observed===false);
 ck("only accepted direct imports",eq(R.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual"]));
 ck("nine accepted copied helpers",R.dependencies.generic_donor.literal_private_declarations.length===9&&R.dependencies.generic_donor.direct_import===false);
 ck("scalar program retained but not run",R.computational_corroboration.scalar_program_read_as_text===true&&R.computational_corroboration.scalar_program_executed===false&&R.computational_corroboration.review_reexecutions===0&&!R.author_reproduction.read_paths.includes("incoming_prefix.js"));
 ck("twenty-two findings",R.findings.length===22&&new Set(R.findings.map(x=>x.id)).size===22);
 ck("independent implementation review with shared provenance",R.independence.source_author==="Root"&&R.independence.reviewer.includes("Incoming")&&R.independence.independent_implementation_specification_api_review===true&&R.independence.independent_discovery_claim===false);
 ck("exact mechanical author assist",E.author.publication_assist.response.structuredContent.sha===R.current_author_commit&&E.author.publication_assist.response.isError===false&&E.author.publication_assist.request.parent_sha===R.reviewed_commit);
 ck("native and official replay pending",R.native_acceptance===false&&R.lean_executed===false&&R.official_checker_executed===false);
 ck("no prohibited review operations",["scalar_enumeration_reexecutions","accepted_module_replays","accepted_module_rebuilds","original_endpoint_requests","object_payload_reads","ref_mutations"].every(k=>R[k]===0));
 ck("original196 undecided",R.original196_status==="UNDECIDED");
 return {schema:"p196-eight-thirteen-five-independent-report-contract-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false};
}
