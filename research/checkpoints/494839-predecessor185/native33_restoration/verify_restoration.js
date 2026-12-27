function verifyNative33(m,input,H,baseText,currentText) {
 const flat=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const clone=x=>JSON.parse(JSON.stringify(x));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[];
 function check(label,ok,detail){checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);}
 const b=input.base,r=input.readiness,si=input.index,api=input.recent,hist=input.subjectHistory;
 check("schema",m.schema==="p196-through36-light-restoration-v1");
 check("status",m.status==="COMPLETE_ORIGINAL_RESTORATION_33_SUBJECTS_PENDING");
 check("ready_false",m.ready===false);
 check("scope_counts",eq([m.scope.subjects,m.scope.original_dependencies,m.scope.accepted191_dependencies,m.scope.other_original_dependencies,m.scope.total_modules,m.scope.new_source_axiom_commands],[33,153,104,49,186,200]));
 check("planned_history_counts",m.scope.planned_current_source_first_invocations===30&&m.scope.planned_qualification_gap_reverifications===3);
 for(const k of ["old_source_compiles","old_proof_replays","old_object_keys_recomputed","diagnostic_object_adoption","ledger_adoption","canonical_acceptance"])check("scope_preserves_"+k,eq(m.scope[k],b.scope[k]));
 for(const k of ["prior_official","official_success_authentication_basis","limits","qualified_forward_original","execution"])check("whole_baseline_"+k,eq(m[k],b[k]));
 check("full_prior_std2",eq(m.prior_std2_verification,input.e5.prior_std2_verification));
 check("old_six_std2_bindings",eq(m.std2_metadata_bindings,input.std2Bindings)&&Object.keys(m.std2_metadata_bindings).length===6);
 check("fixed_checkpoint",m.source_checkpoint==="ff5660cc8bb1df6d740ef097a1a7056a86014fd1"&&m.source_checkpoint_role==="BASE_ONLY"&&m.source_checkpoint_provenance.source_presence_at_base==="NOT_ASSERTED");
 check("required37",m.required_synthetic_cases===37&&m.stage_needs.required_synthetic_cases===37);
 check("stage_branch",m.stage_needs.branch==="ci/494839-through36-light-source-verification");
 check("stage_workflow",m.stage_needs.workflow===".github/workflows/p196_through36_light_source_verification.yml");
 check("stage_prefix",m.stage_needs.owned_prefix==="research/checkpoints/494839-through36-light-source-verification");
 const allRecords=[...m.foundation_bundle.selected,...m.original_objects],byModule=Object.fromEntries(allRecords.map(x=>[x.module,x]));
 const oldRows=Object.fromEntries([...b.foundation_bundle.selected,...b.original_objects].map(x=>[x.module,x]));
 check("record_count",allRecords.length===153&&Object.keys(byModule).length===153);
 const recordProof=[];
 for(const row of r.originals){
  const actual=byModule[row.module],old=row.complete_retained_record;
  check("original_whole:"+row.module,eq(actual,old));
  check("original_import:"+row.module,eq(m.imports[row.module],r.imports[row.module]));
  recordProof.push({module:row.module,kind:row.kind,complete_before:old,complete_after:actual,imports:m.imports[row.module]});
 }
 for(const [module,row]of Object.entries(oldRows))check("preserved_baseline_original:"+module,eq(byModule[module],row));
 const bf=clone(b.foundation_bundle),mf=clone(m.foundation_bundle);delete bf.selected;delete mf.selected;
 check("foundation_envelope_whole",eq(bf,mf));
 const ef=Object.fromEntries(input.e5.foundation_bundle.selected.map(x=>[x.module,x]));
 for(const row of m.foundation_bundle.selected)check("foundation_exact_e5:"+row.module,eq(row,ef[row.module]));
 check("104_foundations",m.foundation_bundle.selected.length===104);
 check("49_other_originals",m.original_objects.length===49);
 check("no_subject_original_overlap",m.subjects.every(x=>!byModule[x.module]));
 check("recent_api_pin",eq(m.recent_originals_api,flat(input.pins.recent)));
 for(const [field,key]of [["selected_recent_modules","selected_modules"],["recent_originals","original_objects"],["prior_recent_verifications","batches"],["recent_metadata_bindings","metadata_bindings"]])check("recent_whole_"+field,eq(m[field],api[key]));
 check("recent_count10",m.recent_originals.length===10&&m.selected_recent_modules.length===10);
 check("recent_metadata13",Object.keys(m.recent_metadata_bindings).length===13);
 for(const row of m.recent_originals)check("recent_original_matches_install:"+row.module,eq(row,byModule[row.module]));
 check("recent_selected_disjoint_subjects",m.selected_recent_modules.every(x=>!m.subjects.some(s=>s.module===x)));
 check("selected_official_exact",eq(m.selected_official_modules,["P196.W20ScalarT240.Terminal45TenNineCut","P196.W20ScalarT240.Terminal45TwelveFourteenCut"]));
 check("selected_std2_exact",eq(m.selected_std2_modules,["P196.W20ScalarT240.ClockZeroThreeRowCellFinite"]));
 check("whole_subject_history",eq(m.subject_history,hist));
 check("no_gap_original_adoption",hist.qualification_gap_modules.every(x=>!byModule[x]));
 const cache=input.sources,subjectProof=[];
 let prints=0;
 check("source_count33",m.subjects.length===33&&si.sources.length===33);
 for(let i=0;i<m.subjects.length;i++){
  const x=m.subjects[i],s=si.sources[i],sh=hist.subjects.find(y=>y.module===x.module),raw=cache[x.source.git_blob].text;
  check("source_order:"+x.module,x.order===i&&x.module===s.module);
  check("source_pin:"+x.module,eq(x.source,s.pin)&&eq(H.pin(raw),x.source));
  check("stored_path:"+x.module,x.stored_source===s.path);
  const imports=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(y=>y[1]);
  const commands=raw.split("\n").filter(y=>/^#print axioms /.test(y));
  check("source_imports:"+x.module,eq(imports,x.imports)&&eq(x.imports,m.imports[x.module]));
  check("source_print_literals:"+x.module,eq(commands,x.source_print_commands));
  check("source_print_names:"+x.module,eq(x.axiom_commands,s.printed_declarations)&&eq(x.printed_declarations,s.printed_declarations));
  check("source_print_count:"+x.module,commands.length===x.axiom_commands.length);
  check("source_history:"+x.module,x.prior_status===sh.prior_status&&x.verification_kind===sh.verification_kind&&eq(x.original_native195_record,sh.original_native195_record));
  check("current_uninvoked:"+x.module,x.status==="CURRENT_SOURCE_NATIVE_PENDING"&&x.current_verification_status==="NOT_INVOKED_IN_THIS_PROJECTED_SCOPE");
  prints+=x.axiom_commands.length;
  subjectProof.push({module:x.module,source:x.source,stored_source:x.stored_source,imports,source_print_commands:commands,printed_declarations:x.axiom_commands,prior_status:x.prior_status,verification_kind:x.verification_kind,source_text_bytes:H.pin(raw).bytes});
 }
 check("200_prints",prints===200);
 check("compile_order",eq(m.stage_needs.compile_order,m.subjects.map(x=>x.module)));
 check("source_paths",eq(m.stage_needs.current_sources,m.subjects.map(x=>x.stored_source)));
 check("subject_history30",m.subjects.filter(x=>x.verification_kind==="CURRENT_SOURCE_FIRST_INVOCATION").length===30);
 check("subject_history3",m.subjects.filter(x=>x.verification_kind==="QUALIFICATION_GAP_REVERIFICATION").length===3);
 check("whole_graph",eq(m.imports,r.imports)&&Object.keys(m.imports).length===186);
 check("whole_external",eq(m.external,r.external));
 const topo=r.topological_order,pos=Object.fromEntries(topo.map((x,i)=>[x,i])),closure=new Set(),external=new Set(m.external);
 function walk(n){if(external.has(n))return;check("graph_has:"+n,!!m.imports[n]);if(closure.has(n))return;closure.add(n);for(const d of m.imports[n])walk(d);}
 for(const s of m.subjects)walk(s.module);
 check("exact186_closure",closure.size===186&&Object.keys(m.imports).every(x=>closure.has(x)));
 for(const [n,deps]of Object.entries(m.imports))for(const d of deps)check("topological:"+n+"<-"+d,external.has(d)||pos[d]<pos[n]);
 const metadataExpected=["RESTORATION.json","OFFICIAL_AUTHENTICATION_BASIS.json","SUBJECT_HISTORY.json","RECENT_ORIGINALS_API.json",...Object.keys(input.std2Bindings),...Object.keys(api.metadata_bindings)];
 check("staged_metadata23",eq(m.stage_needs.required_gate_metadata,metadataExpected)&&new Set(metadataExpected).size===23);
 check("subject_history_stage",eq(m.stage_needs.subject_history,flat(input.pins.subjectHistory)));
 check("qualified_forward_install_latch",m.stage_needs.qualified_forward_authentication_before_install===true&&m.stage_needs.raw_decode_and_identity_verification==="REQUIRED_BEFORE_INSTALL");
 check("std2_raw_latch",m.stage_needs.bounded_std2_gzip_and_raw_verification_required_before_installation===true);
 check("recent_raw_latch",m.stage_needs.bounded_recent_gzip_and_raw_verification_required_before_installation===true);
 check("flat_source_review_pins",m.source_reviews.every(x=>eq(Object.keys(x),["git_blob","bytes","sha256"])&&/^[0-9a-f]{40}$/.test(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256)));
 check("whole_prior_history",eq(m.history.complete_previous_history,b.history)&&eq(m.history.previous_subjects,b.subjects)&&eq(m.history.previous_qualification,b.qualification));
 const operations=[];
 for(const key of [...new Set([...Object.keys(b),...Object.keys(m)])]){
  const before=Object.prototype.hasOwnProperty.call(b,key),after=Object.prototype.hasOwnProperty.call(m,key);
  if(before===after&&eq(b[key],m[key]))continue;
  operations.push({path:"/"+key,before_present:before,after_present:after,...(before?{before:clone(b[key])}:{}),...(after?{after:clone(m[key])}:{})});
 }
 const forward=clone(b),backward=clone(m);
 for(const op of operations){const k=op.path.slice(1);if(op.after_present)forward[k]=clone(op.after);else delete forward[k];}
 for(const op of operations.slice().reverse()){const k=op.path.slice(1);if(op.before_present)backward[k]=clone(op.before);else delete backward[k];}
 check("whole_forward_exact",JSON.stringify(forward,null,2)+"\n"===currentText);
 check("whole_inverse_exact",JSON.stringify(backward,null,2)+"\n"===baseText);
 const inverse={schema:"p196-through36-light-restoration-whole-inverse-v1",status:"EXACT_WHOLE_FORWARD_AND_REVERSE",baseline:flat(input.pins.base),current:H.pin(currentText),operation_count:operations.length,operations};
 return{inverse,comparison:{schema:"p196-through36-light-restoration-author-comparison-v1",status:"PASS_METADATA_ONLY",baseline:flat(input.pins.base),current:H.pin(currentText),scope:m.scope,counts:{checks:checks.length,whole_inverse_operations:operations.length,original_records:153,sources:33,graph_modules:186,print_commands:prints,metadata_files:23},checks,complete_original_record_comparisons:recordProof,complete_source_header_and_print_projection:subjectProof,actions:{native:0,controller:0,fixture:0,payload:0,query:0,host:0}}};
}