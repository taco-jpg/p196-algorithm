return function(H,U,input){
"use strict";
let checked=0;const need=(x,m)=>{checked++;if(!x)throw Error(m);},eq=(a,b)=>U.canonical(a)===U.canonical(b);
const selector=U.strictJSON(input.selector),bodies=input.bodies;
need(selector.rows.length===31&&Object.keys(bodies).length===31,"31 selected complete bodies");
let bytes=0;const grouped={};const commitMap={};
for(const c of selector.original_native_commits){
 need(!commitMap[c.sha],"Distinct original native commit");
 const b=U.decode64(c.raw_base64,c.native_bytes),s=H.stream.init("sha1");
 H.stream.update(s,H.utf8("commit "+b.length+"\0"));H.stream.update(s,b);
 need(H.stream.finish(s)===c.sha,"Original raw commit identity");
 const headers=U.utf8(b).split("\n\n")[0].split("\n");
 need(headers[0]==="tree "+c.tree,"Raw commit tree");
 need(eq(headers.filter(x=>x.startsWith("parent ")).map(x=>x.slice(7)),c.parents),"Raw ordered parents");
 commitMap[c.sha]=c;
}
need(Object.keys(commitMap).length===22,"22 original native commits");
for(const r of selector.rows){
 const raw=bodies[r.identity.git_blob];need(typeof raw==="string","Complete selected body");
 const p=H.pin(raw);need(p.git_blob===r.identity.git_blob&&p.bytes===r.identity.bytes,"Whole selected body identity");
 bytes+=p.bytes;
 need(r.identity.mode==="100644"&&r.identity.type==="blob","Original typed regular source");
 for(const v of r.selected_versions){
  need(eq(v.tuple,r.identity),"Selected version tuple");
  for(const o of v.occurrences)need(!!commitMap[o.commit]&&o.side==="after"&&Number.isInteger(o.edge),"Selected historical occurrence");
 }
 const path=r.selected_versions[0].path,m=/finite196-native(38|39|40|41|42|43|44|45)\//.exec(path);
 need(!!m,"Bounded original role domain");
 (grouped[m[1]]??=[]).push({path,identity:p,document:U.strictJSON(raw),versions:r.selected_versions});
}
need(bytes===278623&&bytes===selector.selected_whole_bytes,"Selected whole bytes");
const expected={"38":12,"39":6,"40":7,"41":6,"42":6,"43":9,"44":10,"45":10};
const aggregate={planned_source_entries:0,source_calls:0,type_calls:0,both_pass:0,source_rejected:0,type_rejected:0,dependency_blocked:0,unentered:0,passed_public_type_entries:0};
const batches=[];
for(const n of Object.keys(expected)){
 const rows=grouped[n],get=(suffix)=>rows.find(x=>x.path.endsWith(suffix));
 const terminal=rows.find(x=>/\/(?:ORIGINAL_)?RESULT.json$/.test(x.path));
 need(!!terminal&&terminal.document.native_exit_code===1&&terminal.document.status==="NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE","Original terminal failure retained");
 const release=get("/ROOT_RELEASE.json"),rd=release.document;
 const planned=rd.source_count??rd.source_compiler_invocations_authorized??rd.counts?.new_sources;
 need(planned===expected[n],"Frozen planned source count");
 aggregate.planned_source_entries+=planned;
 const b=get("/BATCH_RECEIPT.json"),sourceRows=[],counts={planned,source_calls:0,type_calls:0,both_pass:0,source_rejected:0,type_rejected:0,dependency_blocked:0,unentered:0,passed_public_type_entries:0};
 if(b){
  const d=b.document;need(d.source_compiler_invocations===d.results.length,"Exact actual source calls");
  const enteredTypes=d.results.filter(r=>r.imported_type_audit).map(r=>r.imported_type_audit);
  need(eq(enteredTypes,d.type_results)&&d.imported_type_compiler_invocations===enteredTypes.length,"Exact actual type calls");
  need(d.run_id===terminal.document.run_id&&d.head===terminal.document.head,"Original run binding");
  need(d.automatic_retry_allowed===false&&d.old_original_endpoint_requests===0&&d.prior_provider_compiler_invocations===0&&d.prior_type_reexecutions===0,"No old-source credit");
  counts.source_calls=d.results.length;counts.type_calls=enteredTypes.length;
  for(const r of d.results){
   const o=r.original,t=r.imported_type_audit;
   need(eq(r.source,o.source)&&r.module===o.module,"Source receipt binding");
   need(r.historical_object_reused===false&&o.historical_object_reused===false&&r.historical_registry_or_ledger_writes===0&&o.historical_registry_or_ledger_writes===0,"No historical mutation");
   need(o.original_invocations===1&&o.new_guard_source_compiler_invocations===1&&o.dependency_cache_compiler_invocations===0,"Exactly one new source call");
   if(t)need(t.separate_official_object_checker===false&&t.accepted_provider_source_invocations===0&&t.original_subject_proof_recompilations===0,"Historical type audit scope");
   let status;
   if(r.status==="PASS"){
    need(o.status==="PASS"&&o.exit_code===0&&o.adoptable_object===true&&r.usable_fresh_object===true&&t?.status==="PASS"&&t.exit_code===0,"Both source/type pass");
    need(eq(o.printed_axioms,t.printed_axioms)&&o.printed_axioms.length===t.public_type_count,"Ordered public axioms");
    for(const a of t.printed_axioms)need(Array.isArray(a.axioms)&&a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"Standard reported axioms");
    counts.both_pass++;counts.passed_public_type_entries+=t.public_type_count;status="HISTORICAL_SOURCE_AND_IMPORTED_TYPE_PASS";
   }else if(r.status==="IMPORT_TYPE_AUDIT_REJECTED"){
    need(o.status==="PASS"&&o.exit_code===0&&t?.status==="REJECTED"&&t.exit_code!==0&&r.usable_fresh_object===false,"Source pass/type rejection");counts.type_rejected++;status="HISTORICAL_IMPORTED_TYPE_REJECTED";
   }else{
    need(r.status==="REJECTED"&&o.status==="REJECTED"&&o.exit_code!==0&&!t&&r.usable_fresh_object===false,"Source rejection");counts.source_rejected++;status="HISTORICAL_SOURCE_REJECTED";
   }
   sourceRows.push({index:r.index,module:r.module,source:r.source,status,source_exit_code:o.exit_code,type_exit_code:t?.exit_code??null,public_type_count:t?.public_type_count??null,passed_public_axioms:r.status==="PASS"?t.printed_axioms:[],official_object_checker:false,current_canonical_native_credit:false});
  }
  for(const r of d.uninvoked){
   need(r.status==="EXPLICIT_UNINVOKED"&&r.compiler_invocations===0&&r.blocked_imports.length>0,"Explicit dependency blocked source");
   counts.dependency_blocked++;sourceRows.push({index:r.index,module:r.module,source:r.source,status:"HISTORICAL_DEPENDENCY_BLOCKED_UNINVOKED",blocked_imports:r.blocked_imports,current_canonical_native_credit:false});
  }
 }else{
  const z=rows.find(x=>/\/(?:NO_ENTRY_CUSTODY|ZERO_ENTRY_RECEIPT).json$/.test(x.path));need(!!z,"Explicit zero-entry receipt");
  const d=z.document,zero=n==="41"?d:d.actual;
  need(zero.source_compiler_invocations===0&&zero.imported_type_compiler_invocations===0&&zero.provider_restores===0&&zero.runtime_installs===0,"No native source or type entry");
  const src=n==="41"?d.source_selection:d.unentered_sources;need(src.length===planned,"All unentered sources accounted");
  src.forEach((r,index)=>sourceRows.push({index:r.index??index,module:r.module,source:r.source,status:"UNENTERED_BEFORE_VALIDATE_INPUTS",current_canonical_native_credit:false}));
  counts.unentered=src.length;
 }
 sourceRows.sort((a,b)=>a.index-b.index);
 need(sourceRows.length===planned&&sourceRows.every((r,i)=>r.index===i),"Complete original selected partition");
 for(const k of Object.keys(counts))if(k!=="planned")aggregate[k]+=counts[k];
 const adopter=rows.find(x=>/\/(?:adopter|adopted)\/(?:ROOT_RECEIPT|RECEIPT|ACTUAL_RECEIPT|ADOPTER_RECEIPT).json$/.test(x.path));
 let admission=null;
 if(adopter){
  const a=adopter.document;need((a.actual_invocations??a.actual_data_adopter_invocations)===1,"Data adopter once");
  if(a.execution)need(Object.values(a.execution).every(x=>x===0),"Data-only adopter execution");
  if(a.observer_native_source_type_original_endpoint_replays!==undefined)need(a.observer_native_source_type_original_endpoint_replays===0,"No adopter reexecution");
  if(a.native_invocations!==undefined)need(a.native_invocations===0&&a.original_endpoint_requests===0,"No new native request");
  if(a.counts){need(a.counts.admitted===counts.both_pass&&a.counts.entered===counts.source_calls&&a.counts.new_public_types===counts.passed_public_type_entries,"Adopter actual partition");admission={status:"REPORTED_DATA_ONLY_ADOPTION",counts:a.counts,evidence:adopter.identity};}
  else admission={status:"DATA_ONLY_ADOPTER_COMPLETED_COUNTS_NOT_IN_SELECTED_RECEIPT",evidence:adopter.identity};
 }
 batches.push({historical_batch:Number(n),origin:{run_id:terminal.document.run_id,head:terminal.document.head,attempt:terminal.document.attempt},terminal_status:terminal.document.status,preparation:{identity:release.identity,status:rd.status,execution_credit:false},counts,source_rows:sourceRows,historical_data_adoption:admission,selected_evidence:rows.map(x=>({path:x.path,identity:x.identity,versions:x.versions}))});
}
need(eq(aggregate,{planned_source_entries:66,source_calls:40,type_calls:27,both_pass:25,source_rejected:13,type_rejected:2,dependency_blocked:10,unentered:16,passed_public_type_entries:66}),"Bounded aggregate exact");
return {schema:"p196.historical-native-status-qualification.v1",status:"COMPLETE_BOUNDED_ORIGINAL_EVIDENCE_READING",selector:H.pin(input.selector),bodies:31,whole_bytes:bytes,raw_native_commit_identities:22,checked_conditions:checked,aggregate,batches,scope:{historical_path_membership:"Qualified reliance on the independently completed Tail624 full history result identified by the selector",current_membership:"Not inferred; Intake owns complete current comparison",official_current_module_kernel_replay:false,current_canonical_native_credit:false,mathematical_truth_from_compiler_failure:false,original_endpoint_requests:0,source_execution:0,P196:"UNRESOLVED"},qualifications:["Terminal workflow failure does not replace the exact per-source partition.","Prepared releases are authorization and source preparation, not execution evidence.","Imported public type checks in these receipts are not separate official object replay.","A later passing version does not change an earlier rejected or unentered version.","The 66 planned entries and 25 source/type passes are historical entries, not counts of distinct new current results.","Native41 failed during prepared controller retrieval; Native44 failed an activation metadata status check. Both entered no Lean source or type checker.","Native38 data adoption has no selected counts; Native45 has no selected adopter receipt."]};
};