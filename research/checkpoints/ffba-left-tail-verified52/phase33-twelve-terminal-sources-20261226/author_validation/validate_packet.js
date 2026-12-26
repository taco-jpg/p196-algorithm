function validateHead12TerminalPacket(docs, input, H) {
  const checks=[];
  function requireCheck(name, ok) { checks.push({name,pass:!!ok}); if(!ok) throw Error(name); }
  const sourcePath="RootEightPhaseThirtyThreeTwelveTerminalSources.lean";
  const source=docs[sourcePath], registry=JSON.parse(docs["registry.json"]);
  const dependency=JSON.parse(docs["dependency_bindings.json"]);
  const api=JSON.parse(docs["api_contracts.json"]);
  const core=JSON.parse(docs["evidence/accepted548/core548.json"]);
  requireCheck("Exact input file set",JSON.stringify(Object.keys(docs).sort())===JSON.stringify(input.files.map(x=>x.path)));
  for(const row of input.files) {
    requireCheck("SHA256 "+row.path,H.sha256(docs[row.path])===row.sha256);
    requireCheck("Git blob "+row.path,H.gitBlobOfText(docs[row.path],H.utf8)===row.git_blob);
    requireCheck("UTF8 bytes "+row.path,H.utf8(docs[row.path]).length===row.bytes);
  }
  const parsed=H.inspectLeanSource(source);
  requireCheck("Frozen source SHA",H.sha256(source)===input.source_sha256);
  requireCheck("One exact accepted direct import",JSON.stringify(parsed.imports)===JSON.stringify(dependency.direct_accepted_dependencies.map(x=>x.module)));
  requireCheck("Four endpoint registry",registry.endpoint_count===4 && registry.endpoints.length===4 && parsed.audits.length===4);
  requireCheck("Audit order exactly registry",JSON.stringify(parsed.audits)===JSON.stringify(registry.endpoints.map(x=>x.full_name)));
  for(const e of registry.endpoints) requireCheck("Complete endpoint header "+e.full_name,parsed.declarations[e.full_name]?.header===e.header);
  requireCheck("No proof placeholder or added axiom",!/(?:\\bsorry\\b|\\badmit\\b|^axiom\\s|\\bunsafe\\b|\\bnative_decide\\b)/m.test(source));
  requireCheck("No unreviewed downstream import",!parsed.imports.some(x=>/TwelveFortyFive/.test(x)));
  requireCheck("No downstream following-zero premise",!source.includes("returning_phase33_twelve_phase37_following_reverse_zero"));
  requireCheck("Author remains native-pending",registry.status==="NEW_SOURCE_ONLY_NATIVE_PENDING"&&dependency.source_status==="NEW_SOURCE_ONLY_NATIVE_PENDING");
  requireCheck("Historical accepted core count",core.accepted_count===548 && core.pairs.length===548);
  requireCheck("Historical core exact SHA",H.sha256(docs["evidence/accepted548/core548.json"])===dependency.accepted_api_identity_snapshot.core_sha256);
  const index=new Map(core.pairs.map(x=>[x.module,x]));
  for(const row of dependency.accepted_support_tuples) {
    const actual=index.get(row.module);
    requireCheck("Exact accepted tuple "+row.module,!!actual&&JSON.stringify(actual.imports)===JSON.stringify(row.imports)&&actual.source_sha256===row.source_sha256&&actual.object_sha256===row.object_sha256);
    requireCheck("Full accepted source "+row.module,H.sha256(docs[row.path])===row.source_sha256);
    requireCheck("Exact source import order "+row.module,JSON.stringify(H.inspectLeanSource(docs[row.path]).imports)===JSON.stringify(row.imports));
  }
  requireCheck("Sixteen accepted API snapshots",dependency.accepted_support_tuples.length===16);
  requireCheck("Direct source accepted",dependency.direct_accepted_dependencies.every(x=>index.get(x.module)?.source_sha256===x.source_sha256));
  for(const a of api.supplier_headers) {
    requireCheck("Supplier complete header "+a.full_name,H.inspectLeanSource(docs[a.path]).declarations[a.full_name]?.header===a.header);
    requireCheck("Supplier source identity "+a.full_name,H.sha256(docs[a.path])===a.source_sha256);
  }
  for(const a of api.definitions) {
    requireCheck("Complete definition "+a.name,docs[a.path].includes(a.text));
    requireCheck("Definition source identity "+a.name,H.sha256(docs[a.path])===a.source_sha256);
  }
  for(const a of api.standard_headers) {
    requireCheck("Exact installed standard header "+a.full_name,docs[a.path].includes(a.header));
    requireCheck("Standard source identity "+a.full_name,H.sha256(docs[a.path])===a.source_sha256);
  }
  const inherited=api.old_witness.replace("abbrev TwelveSuffixSources","abbrev TwelveTerminalSources");
  requireCheck("All26 old fields exact same-witness prefix",source.includes(inherited+" ∧\n    KTerminalSources K L"));
  requireCheck("Physical old conclusion literal prefix",source.includes("PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelveSourceTrace Q ∧\n    Phase33TwelveTerminalTrace Q"));
  requireCheck("Full terminal10 retained",source.includes("phase34AfterFive (u::L)=(s::J)++[10]"));
  requireCheck("Full terminal4 retained",source.includes("phase36AfterFourteen\n      (N152CarrySeparation.NeutralRunInverse.aligned (s::J) 0 1)=V++[4]"));
  requireCheck("Actual phase36 low inlet1",source.includes("have ht := exit_bound P 1")&&source.includes("2+(m+exitCarry P 1)/10+m%10=4"));
  requireCheck("Actual phase34 prefix port",source.includes("4+(m+exitCarry P 0)/10+(m+1)%10=10"));
  requireCheck("Original J low quotient explicit",source.includes("have hsdiv : s/10=0")&&source.includes("have hprefixcarry : exitCarry (s::A) 0=p"));
  requireCheck("Both terminal source disjunctions literal",source.includes("K=A++[12] ∧ exitCarry A 1=0")&&source.includes("K=A++[16] ∧ exitCarry A 1=1")&&source.includes("J=A++[10] ∧ exitCarry A 0=1")&&source.includes("J=A++[15] ∧ exitCarry A 0=0"));
  requireCheck("Complete resulting aligned suffixes literal",["L=aligned A 1 1++[5]","L=aligned A 1 1++[14]","G=aligned A 0 1++[2]","G=aligned A 0 1++[11]"].every(x=>source.includes(x)));
  requireCheck("Isolated boundary control exact",source.includes("phase36AfterFourteen (aligned (5::[15]) 0 1)=(7::[4])++[4]")&&source.includes("exitCarry [4].reverse 0=0"));
  requireCheck("Coupled common length lower bounds",source.includes("2≤K.length ∧ 2≤J.length")&&source.includes("phase34AfterFive (10::[14])=[6,6]++[10]"));
  requireCheck("No finite numeric census",!/(?:Finset|List.range|decide \\+kernel|native_decide|interval_cases)/.test(source));
  const parentReview=JSON.parse(docs["adopted_parent_review/review.json"]);
  const original=JSON.parse(docs["evidence/accepted548/new_original_pass.json"]);
  requireCheck("Full adopted parent peer identity",H.sha256(docs["adopted_parent_review/review.json"])===dependency.parent_full_review.sha256);
  requireCheck("Parent peer reviewed exact accepted source",parentReview.source_sha256===dependency.direct_accepted_dependencies[0].source_sha256);
  requireCheck("Genuine original supplier success",original.status==="PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS"&&original.receipt_sha256===dependency.parent_original_native.receipt_sha256&&original.object_sha256===dependency.direct_accepted_dependencies[0].object_sha256);
  requireCheck("Genuine supplier execution context separate",original.accepted_context.count===546&&dependency.accepted_api_identity_snapshot.count===548);
  return {schema:"p196-author-text-data-validation/v1",status:"PASS_TEXT_HASH_AND_API_BINDINGS_ONLY",execution_context:"CLOUD_V8",source_sha256:H.sha256(source),file_count:input.files.length,checks_passed:checks.length,checks,lean_compiler_calls:0,kernel_replay_calls:0,object_reads:0,archive_or_log_fetches:0,activation_calls:0};
}
