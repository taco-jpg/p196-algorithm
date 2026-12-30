function validateFree65RecoveredPublication(input,H) {
 const checks=[]; const check=(label,pass,details={})=>{const r={label,pass:!!pass,details};checks.push(r);if(!r.pass)throw Error("Publication check failed: "+label);};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinOf=r=>({git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256});
 for(const k of ["sourceIndex","priorPublication","targetIndex","finalLedger","start","resetReceipt","reconciledLedger"]){const d=input[k];check("input."+k+".full_pin",equal(H.pin(d.text),d.pin));check("input."+k+".parsed_text",equal(JSON.parse(d.text),d.value));}
 const s=input.sourceIndex.value,p=input.priorPublication.value,t=input.targetIndex.value,l=input.finalLedger.value,b=input.start.value,z=input.resetReceipt.value;
 check("source_count",s.files.length===1067&&s.modules===1067);
 check("source_bytes",s.source_bytes===18286376&&s.files.reduce((n,r)=>n+r.bytes,0)===18286376);
 check("declaration_count",s.declarations===17703&&s.files.reduce((n,r)=>n+r.declarations,0)===17703);
 check("print_count",s.axiom_commands===1066&&s.files.reduce((n,r)=>n+r.axiom_commands.length,0)===1066);
 check("original_source_status",s.source_status==="NOT_INVOKED");
 check("old758",p.source_readbacks.length===758&&p.source_files_full_readback===758);
 check("fixed309",t.targets.length===309&&t.count===309&&t.bytes===2445129);
 check("completed309",l.completed.length===309&&l.completed_count===309&&l.completed_bytes===2445129);
 check("original_source_and_publication_bindings",equal(t.author_source_index,input.sourceIndex.pin)&&equal(t.publication_before,input.priorPublication.pin));
 const old=new Map(p.source_readbacks.map(r=>[r.path,r])),fresh=new Map(l.completed.map(r=>[r.path,r])),fixed=new Map(t.targets.map(r=>[r.path,r])),expected=new Map(s.files.map(r=>[r.path,r]));
 check("unique_old",old.size===758);check("unique_fresh",fresh.size===309);check("unique_fixed",fixed.size===309);check("unique_expected",expected.size===1067);
 const complement=s.files.filter(r=>!old.has(r.path));
 check("exact_ordered_complement",equal(complement.map(r=>r.path),t.targets.map(r=>r.path)));
 check("completed_order",equal(l.completed.map(r=>r.path),t.targets.map(r=>r.path)));
 const sourceRows=[];
 for(const r of s.files){
  const original=old.get(r.path),restored=fresh.get(r.path),w=original||restored;
  check(r.path+".one_history",!!original!==!!restored);
  check(r.path+".exact_pin",!!w&&equal(original?pinOf(original):restored.pin,pinOf(r)));
  check(r.path+".excluded_lean_text",r.path.endsWith(".lean.txt")&&r.source_status==="NOT_INVOKED");
  check(r.path+".module_path",r.path==="source/"+r.module.replaceAll(".","/")+".lean.txt");
  if(restored){check(r.path+".readback",restored.status==="REMOTE_FULL_READBACK");check(r.path+".fixed_target",equal(fixed.get(r.path).pin,pinOf(r)));}
  sourceRows.push({path:r.path,module:r.module,pin:pinOf(r),phase:r.phase,category:r.category,declarations:r.declarations,axiom_commands:r.axiom_commands,source_status:r.source_status,publication_origin:original?"ORIGINAL758_UNCHANGED":"FIXED309_EXACT_BYTE_RECOVERY",readback:"FULL"});
 }
 check("recovered_target_bytes",l.completed.reduce((n,r)=>n+r.pin.bytes,0)===2445129);
 check("old_bytes",p.source_readbacks.reduce((n,r)=>n+r.bytes,0)===15841247);
 check("twenty_batches",l.batches.length===20&&b.batches.length===20);
 const batchRows=[];
 for(let i=0;i<20;i++){
  const a=l.batches[i],e=b.batches[i];
  check("batch"+(i+1)+".ordinal",a.ordinal===i+1&&e.ordinal===i+1);
  check("batch"+(i+1)+".paths",equal(a.paths,e.paths));
  check("batch"+(i+1)+".counts",a.source_count===a.paths.length&&a.source_count<=16&&a.source_bytes===e.expected_bytes&&a.source_bytes<=262144);
  check("batch"+(i+1)+".pins_and_status",equal(a.adapter,b.adapter)&&a.source_status==="NOT_INVOKED");
  if(i===15){check("batch16.reset_qualification",a.elapsed_ms===null&&a.tree===null&&a.status==="EXISTING_EXACT_BLOBS_RECOVERED_BY_READBACK_AFTER_RESET"&&equal(a.history,input.resetReceipt.pin));}
  else{check("batch"+(i+1)+".bounded_adapter",Number.isFinite(a.elapsed_ms)&&a.elapsed_ms>=0&&a.elapsed_ms<=15000&&a.status==="EXACT_RECOVERY_AND_FULL_READBACK"&&/^[0-9a-f]{40}$/.test(a.tree));}
  batchRows.push(a);
 }
 check("batch_coverage",equal(l.batches.flatMap(r=>r.paths),t.targets.map(r=>r.path)));
 check("reset_prior240",z.confirmed_before.sources===240&&z.confirmed_before.bytes===1928330);
 check("reset_existing16",z.read_only_reconciliation.filter(r=>r.batch===16&&r.status==="EXACT_EXISTING_BLOB_FULL_READBACK").length===16);
 check("reset_404_unwritten16",z.read_only_reconciliation.filter(r=>r.batch===17&&r.status==="NO_TEXT_RETURNED"&&r.response.structuredContent.error_code==="NOT_FOUND").length===16);
 check("reset_no_false_timing",z.confirmed_after.batch16_elapsed_and_original_ledger==="UNOBSERVED_AFTER_RUNTIME_RESET");
 check("metadata_unchanged",p.metadata_files_expected===72&&p.metadata_files_full_readback===13&&p.metadata_readbacks.length===13&&l.metadata59_excluded===true);
 check("old_bodies_excluded",l.old758_unchanged===true);
 check("all_source_not_invoked",l.source_status==="NOT_INVOKED");
 check("prior_ledgers_full_readback",input.originalLedgerReadbacks.length===15&&input.originalLedgerReadbacks.every(r=>r.status==="EXACT_ORIGINAL_LEDGER_FULL_READBACK"));
 return {schema:"p196-free65-source-byte-recovery-complete-comparison-v1",status:"ALL_CHECKS_PASS",checks,check_count:checks.length,failed:0,source_rows:sourceRows,batch_rows:batchRows,counts:{source_files:1067,source_bytes:18286376,declarations:17703,axiom_commands:1066,old_unchanged:758,recovered:309,recovered_bytes:2445129,original_metadata_files:72,metadata_full_readback:13,metadata_pending:59},qualifications:{source_status:"NOT_INVOKED",complete_math_peer:false,compiler_invocations:0,model_calls:0,extractor_replays:0,original_generator_main_calls:0,reset_timing_preserved_unknown:true},inputs:Object.fromEntries(["sourceIndex","priorPublication","targetIndex","finalLedger","start","resetReceipt","reconciledLedger"].map(k=>[k,input[k].pin]))};
}
