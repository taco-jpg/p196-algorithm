/* Focused source-only gate; it never invokes the actual-output verifier or any native/controller/provider operation. */
function checkRemainingThreeActualVerifierSource(input,U) {
 const checks=[],need=(v,m)=>{if(!v)throw Error(m);},ok=(v,m)=>{need(v,m);checks.push(m);};
 const same=(a,b,m)=>ok(U.equalLosslessValues(a,b),m);
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const rec=r=>{const g=r&&(r.computed_git_blob||r.git_blob);need(r&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(g),"Invalid complete pin");if(r.git_blob&&r.computed_git_blob)need(r.git_blob===r.computed_git_blob,"Conflicting aliases");return{bytes:r.bytes,sha256:r.sha256,computed_git_blob:g};};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const auth=(v,n)=>{need(v&&typeof v.body==="string","Missing complete body "+n);U.assertIdentity(id(v.body),rec(v.record),n);checks.push("Complete bytes "+n);return v.body;};
 const span=(s,a,b)=>{const p=s.indexOf(a),q=s.indexOf(b,p+a.length);need(p>=0&&q>p,"Missing literal segment");return s.slice(p,q);};
 need(input.schema==="p196-original18-remaining3-actual-verifier-source-input-v1","Source input schema");
 auth(input.byte_utility,"utility");same(rec(input.byte_utility.record).computed_git_blob,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Exact lossless utility");
 for(const[k,v]of Object.entries(input.operations))same(v,0,"No source-gate "+k);
 const inv=input.inverse.value,pool=inv.source_pool;
 U.assertIdentity(id(JSON.stringify(inv,null,2)+"\n"),rec(input.inverse.record),"Complete inverse");checks.push("Complete inverse bytes");
 for(const[k,v]of Object.entries(pool)){auth(v,"inverse pool "+k);same(rec(v.record).computed_git_blob,k,"Exact pool address "+k);}
 let stages=0,positions=0;
 for(const pair of inv.pairs){
  let s=pool[pair.before_ref].body;
  for(const st of pair.stages){
   const a=own(st,"old_ref")?pool[st.old_ref].body:st.old,b=own(st,"new_ref")?pool[st.new_ref].body:st.new;
   need(st.offset_units==="UTF16_CODE_UNITS"&&typeof a==="string"&&typeof b==="string"&&st.positions.length,"Positioned full edit");
   U.assertIdentity(id(s),rec(st.before),"Stage before "+st.label);
   for(let i=0;i<st.positions.length;i++){const p=st.positions[i];need(Number.isSafeInteger(p)&&p>=0&&s.slice(p,p+a.length)===a,"Exact old span");if(i)need(p>=st.positions[i-1]+a.length,"Nonoverlap");}
   let t=s;for(const p of [...st.positions].reverse())t=t.slice(0,p)+b+t.slice(p+a.length);
   U.assertIdentity(id(t),rec(st.after),"Stage after "+st.label);
   let r=t;for(const p of st.positions.map((x,i)=>x+i*(b.length-a.length)).reverse()){need(r.slice(p,p+b.length)===b,"Exact inverse span");r=r.slice(0,p)+a+r.slice(p+b.length);}
   need(r===s,"Whole inverse round trip");s=t;stages++;positions+=st.positions.length;checks.push("Forward/inverse "+pair.path+" :: "+st.label);
  }
  same(s,pool[pair.after_ref].body,"Whole final body "+pair.path);
 }
 same({pairs:inv.pairs.length,stages,positions},{pairs:3,stages:64,positions:69},"Exact3/64/69 complete inverse");same(inv.counts,{pairs:3,stages:64,positions:69},"Declared inverse counts");
 const bodyOf=r=>{const k=rec(r).computed_git_blob;need(pool[k],"Missing selected source");U.assertIdentity(id(pool[k].body),rec(r),"Selected artifact");return pool[k].body;};
 const v=bodyOf(input.selected.actual_verifier),tb=bodyOf(input.selected.null_input_template),cb=bodyOf(input.selected.output_contract);
 const t=JSON.parse(tb),c=JSON.parse(cb),old=pool["3d32219b7e1bb1f535627e1ec3695b259409baa0"].body;
 new Function(v);checks.push("Actual-verifier syntax constructed without invocation");
 ok(v.includes("function verifyOriginal18RemainingThreeActual(input,U)"),"Exact actual entry");
 for(const[n,a,b]of [
 ["byte/number/fingerprint","  const require =","  require(obj(input)"],
 ["canonical raw bytes","  const raw = {}, values = {}, analyses = {};","\n  const missingSuccess="],
 ["complete epoch/object","  function checkEpoch(","\n  let base="],
 ["native stage-input/source/process","  for(const [i,name]of attempted.entries()){","\n  require(!attempted.length||observedCompilers"]
 ])same(span(old,a,b),span(v,a,b),"Literal inherited "+n+" primitive");
 same(span(old,"  function checkProcess(","\n  function printed(").replace(/\n  let duplicateObservation=null;$/,""),span(v,"  function checkProcess(","\n  function printed("),"Literal process primitive; removed adjacent obsolete duplicate variable only");
 for(const[k,f]of Object.entries(input.files)){auth(f,"reference "+k);same(rec(f.record).computed_git_blob,k,"Reference address "+k);}
 for(const[r,k]of Object.entries(input.roles))ok(own(input.files,k),"Complete selected reference "+r);
 const f=r=>input.files[input.roles[r]].body;
 auth(t.fixed_scope,"fixed scope");auth(t.fixed_supplier_manifest,"supplier manifest");
 const s=JSON.parse(t.fixed_scope.body),supplier=JSON.parse(t.fixed_supplier_manifest.body),controller=f("controller"),helper=f("prefix352_helper");
 same(rec(t.fixed_scope.record).computed_git_blob,"4ef858ad7e38f75c9e71d2b817b686a5e106c863","Exact selected scope");
 same(t.schema,"p196-original18-remaining3-actual-input-v1","Actual input schema");
 same(t.status,"INACTIVE_SOURCE_ONLY_NO_CURRENT_OUTPUT_OR_EXPECTED_EXECUTION","Inactive input template");
 same(Object.keys(t.external_expected),["host_controller_record","host_run_binding_record","host_source_review","host_actual_output_review","original_job_log_record","decoder_record","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","runner_temp","os_defpath","root_component_binding","effective_component_binding","raw_file_records","terminal_outcome"],"Exact19 external expected fields");
 for(const[k,x]of Object.entries(t.external_expected))same(x,null,"Future "+k+" NULL");same(t.raw_files,{},"No genuine/synthetic current raw fixture");

 same(s.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[0,6,18],[18],[18]],"Full0/6/18/18/18 caller arities");
 same([s.counts.fresh_modules,s.counts.new_full_endpoints,s.counts.explicit_arguments,s.counts.native_stages,s.counts.retained_parent_objects,s.counts.retained_parent_context_files,s.counts.initial_context_files,s.counts.final_context_objects,s.counts.final_context_files],[3,5,60,9,31,80,86,34,89],"Literal3/full5/60/9 and31/80/86 to34/89");
 for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])same(s.counts[k],0,"No accepted-prefix action "+k);
 same(supplier.merged_parent_context,s.merged_parent_context,"Literal accepted28/71 supplier map");
 const statements=[];
 for(const[i,row]of s.targets.entries()){
  const source=f("target_"+i+"_source"),audit=f("target_"+i+"_audit");
  U.assertIdentity(id(source),rec(row.source),"Exact source");U.assertIdentity(id(audit),rec(row.audit),"Exact audit");checks.push("Literal source/audit "+row.module);
  for(const x of row.full_statements){
   ok(source.includes(x.public_header),"Whole public header "+x.endpoint);
   ok(audit.includes(x.full_header)&&audit.includes(x.full_call),"Whole imported header/caller "+x.endpoint);
   same(x.argument_names.length,x.explicit_arguments,"Caller count "+x.endpoint);
   same(x.argument_types.map(y=>y.name),x.argument_names,"Caller argument order "+x.endpoint);statements.push(x);
  }
  const prints=b=>Array.from(b.matchAll(/^#print axioms ([^\s]+)\s*$/gm),m=>m[1]);
  same(prints(source).map(x=>x.includes(".")?x:row.module+"."+x),row.source_axiom_endpoints,"Exact source queries "+row.module);
  same(prints(audit),row.endpoints,"Full imported queries "+row.module);
 }
 same(statements.length,5,"Five full statements");same(statements.reduce((a,x)=>a+x.explicit_arguments,0),60,"All60 explicit arguments");
 const names=[],members=[];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)names.push(String(i*3+j+1).padStart(2,"0")+"-"+["compile","replay","audit"][j]);
 for(const n of ["compiler-before-native",...names,"compiler-after-native"]){
  for(const x of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+x);
  if(n.startsWith("compiler-"))members.push(n+".json");else members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
 }
 members.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","original18-remaining3-acceptance.json","attempt-result.json");members.sort();
 same(members.length,70,"70 complete native originals");same(new Set(members).size,70,"Unique native membership");
 same(c.native_success.required_members,members,"Contract exact member bijection");
 const pc=JSON.parse(f("producer_output_contract")),hs=JSON.parse(f("host_spec_reference"));
 same([...pc.success_native_members].sort(),members,"CG producer literal70");
 same([...hs.output_raw_contract.success_native_members].sort(),members,"Root host reference literal70");
 same(c.separate_current_host_bindings,hs.host_binding_export,"Separate two-binding export contract");
 same(hs.host_binding_export.prefix,"REMAINING3_HOST_BINDING","Exact binding namespace");
 same(hs.host_binding_export.first_transfer_id,8700000000,"Exact binding transfer base");
 same(hs.host_binding_export.native_raw_members_added,0,"No binding members added to native70");
 same(hs.host_binding_export.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],"Both whole original bindings");
 ok(!members.some(n=>n.includes("bindings")||n==="fifteen-audit-print-observations.json"),"Bindings and historical Fifteen are not native70");
 same(c.native_success.stage_rows.filter(r=>r.kind==="audit").flatMap(r=>r.full_statements),statements,"Contract complete public statements and callers");
 same(c.native_success.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Only approved standard axioms");
 const pyfun=(src,name,occ=0)=>{
  const lines=src.split("\n"),hits=[];for(let i=0;i<lines.length;i++){const m=/^(\s*)def (\w+)\(/.exec(lines[i]);if(m&&m[2]===name)hits.push({i,indent:m[1].length});}
  need(hits[occ],"Missing producer method "+name);const h=hits[occ];let e=lines.length;
  for(let j=h.i+1;j<lines.length;j++){const m=/^(\s*)(?:def |class )/.exec(lines[j]);if(m&&m[1].length<=h.indent){e=j;break;}}
  return lines.slice(h.i,e).join("\n");
 };
 // Read only lexical top-level literal dictionary keys; never execute Python or actual verifier.
 const dict=(src,mark)=>{
  const m=src.indexOf(mark),a=src.indexOf("{",m+mark.length);need(m>=0&&a>=0,"Producer dictionary marker");
  const stack=["{"],keys=[];let i=a+1;
  while(stack.length&&i<src.length){
   const ch=src[i];
   if(ch==="#"||(ch==="/"&&src[i+1]==="/")){const e=src.indexOf("\n",i);i=e<0?src.length:e+1;continue;}
   if(ch==="'"||ch==='"'||ch.charCodeAt(0)===96){
    const width=src.slice(i,i+3)===ch.repeat(3)?3:1,start=i+width;let j=start;
    while(j<src.length){if(src[j]==="\\"){j+=2;continue;}if(src.slice(j,j+width)===ch.repeat(width))break;j++;}
    need(j<src.length,"Closed dictionary string");let k=j+width;while(k<src.length&&/\s/.test(src[k]))k++;
    if(stack.length===1&&src[k]===":")keys.push(src.slice(start,j));i=j+width;continue;
   }
   if(stack.length===1&&/[A-Za-z_]/.test(ch)){let j=i+1;while(j<src.length&&/\w/.test(src[j]))j++;let k=j;while(k<src.length&&/\s/.test(src[k]))k++;if(src[k]===":")keys.push(src.slice(i,j));i=j;continue;}
   if("{[(".includes(ch))stack.push(ch);else if("}])".includes(ch))need(stack.pop()===({"}":"{","]":"[",")":"("})[ch],"Dictionary matching delimiters");i++;
  }
  need(!stack.length&&keys.length&&new Set(keys).size===keys.length,"Complete dictionary keys");return keys;
 };
 const uses=(src,name)=>Array.from(new Set(Array.from(src.matchAll(new RegExp("\\b"+name+"\\.([A-Za-z_]\\w*)","g")),m=>m[1]))).sort();
 const subset=(a,b,label)=>ok(a.every(k=>b.includes(k)),label+" /"+a.length+" fields");
 const run=pyfun(controller,"run"),close=pyfun(controller,"close_receipt"),cost=pyfun(controller,"retry_cost_record");
 subset(uses(v.slice(v.indexOf('  const attempt=needJSON("attempt-result.json")')),"attempt"),dict(close,"result ="),"Actual attempt fields match producer");
 subset(uses(v.slice(v.indexOf('  const a=needJSON("original18-remaining3-acceptance.json")')),"a"),dict(run,"receipt ="),"Actual acceptance fields match producer");
 subset(uses(span(v,"  function checkPriorReceipt(","\n  const attempt="),"c"),dict(cost,"return "),"Current cumulative cost fields match producer");
 same(dict(v,"const priorValidationExpected=").sort(),dict(pyfun(helper,"validate"),"report =").sort(),"All prior352 validation fields exactly match helper");
 subset(uses(v,"prefix352Validation"),dict(pyfun(helper,"restore"),"report ="),"Accepted31 restoration fields match helper");
 const remain=pyfun(controller,"remaining",1);
 for(const x of ['self.scope["retry_budget"]["cumulative_native_group_caps"]','wall -= debit["wall_seconds"]','cpu -= debit["cpu_seconds"]','require(wall > 0','require(cpu >= 1'])ok(remain.includes(x),"Cumulative guard "+x);
 ok(run.indexOf("self.remaining()")>=0&&run.indexOf("self.remaining()")<run.indexOf('self.status = "THREE_REMAINING_MODULES_FIVE_FULL_ENDPOINTS60_ACCEPTED"'),"Last resource check precedes success");

 same(s.retry_budget.aggregate_debit,{wall_seconds:662,cpu_seconds:605},"Prior debit662wall/605CPU");
 same(s.retry_budget.available_before_current_costs,{wall_seconds:538,cpu_seconds:595},"Current remaining538wall/595CPU");
 same(s.retry_budget.original_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800},"Recorded original1800 caps");
 same(s.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative prior-inclusive1200 caps");
 for(const[k,x]of Object.entries({virtual_memory_bytes:8589934592,per_audit_wall_seconds:60,cleanup_wall_seconds:3,threads:1}))same(s.limits[k],x,"Strict native resource "+k);
 ok(s.retry_budget.prior_current352_cpu_is_measured===true&&s.retry_budget.older329_cpu_exact===null&&s.retry_budget.prior_cumulative_debit_is_measurement===false&&!s.retry_budget.prior329_or340_doublecounted&&!s.retry_budget.accepted_prefix_cost_refunded,"Measured352 versus unknown329 and conservative cumulative debit");
 const old352=s.accepted352;
 same(Object.keys(t.historical_accepted352_originals).sort(),Object.keys(old352.originals).sort(),"Exact historical54 membership");
 same(Object.keys(old352.originals).length,54,"Historical52 native plus2 bindings");
 for(const[n,r]of Object.entries(old352.originals)){
  const item=t.historical_accepted352_originals[n];auth(item,"historical352 "+n);U.assertIdentity(id(item.body),rec(r),"Original historical352 "+n);
  if(n.endsWith(".json"))U.parseLosslessJSON(item.body);
 }
 same(Object.keys(t.historical_accepted352_authority).sort(),["peer","root"],"Both final352 authorities");
 for(const n of ["root","peer"]){
  const item=t.historical_accepted352_authority[n];auth(item,"final352 "+n);U.assertIdentity(id(item.body),rec(old352.authority[n]),"Exact admission "+n);
  const value=JSON.parse(item.body);for(const check of old352.authority[n].checks){let x=value;for(const k of check.path)x=x[k];same(x,check.equals,"Sealed352 authority "+n+" "+check.path.join("."));}
 }
 const orig=n=>U.parseLosslessJSON(t.historical_accepted352_originals[n].body).value;
 const ha=orig("attempt-result.json"),full86=orig("stage-results/06-audit.json").context_after,hf=orig("stage-results/07-compile.json");
 same(ha.status,"FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE","Whole historical352 remains failed");
 same(hf.context_after,null,"Failed07 after-context remains NULL");same(hf.process,null,"Failed07 embedded process remains NULL");
 same(Object.keys(full86).length,86,"Whole original31/86 epoch retained");
 same(old352.excluded_uncompiled_source_audit_paths.length,6,"Exactly six unaccepted source/audit texts removed");
 const projected=Object.fromEntries(Object.entries(full86).filter(([p])=>!old352.excluded_uncompiled_source_audit_paths.includes(p)).map(([p,r])=>[p,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob}]));
 same(projected,old352.restored_context,"Exact full86 to accepted80 byte projection");
 same(Object.keys(projected).length,80,"Exact restored80 files");same(Object.keys(projected).filter(p=>p.endsWith(".olean")).length,31,"Exact restored31 objects");
 for(const[k,x]of Object.entries(s.retry_history.exact_observed_decimal_literals)){const n=ha.retry_cumulative_costs[k];same(typeof n==="number"?String(n):n.source,x,"Preserved original numeric token "+k);}
 ok(!own(t.historical_accepted352_originals,"compiler-after-native.json")&&!own(t.historical_accepted352_originals,"original18-remaining5-acceptance.json"),"No missing historical compiler/acceptance manufactured");
 same(Object.keys(t.historical_accepted340_originals).sort(),Object.keys(s.accepted340.originals).sort(),"Seven original340 records stay separate");
 for(const[n,item]of Object.entries(t.historical_accepted340_originals)){auth(item,"historical340 "+n);U.assertIdentity(id(item.body),rec(s.accepted340.originals[n]),"Exact340 "+n);}
 for(const x of [
  'if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0','if(e.terminal_outcome==="FAILURE"){',
  'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"','full_component_admission:false',
  'status:"MATCHED_REMAINING3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"',
  'host_custody_or_archive_authenticated_by_this_verifier:false','binary_payloads_acquired_or_authenticated_by_this_verifier:false',
  'keys(observedCompilers,["before-native","after-native"]',
  'require(baseEpoch&&mergedEpoch&&prefix340Epoch&&parentEpoch&&finalEpoch&&attempted.length===9',
  'same(r.context_before,epoch,"Exact sequential complete context before "+name)',
  'same(r.context_after,epoch,"Replay/audit unchanged full context "+name)',
  'require(!own(epoch,path),"New compile cannot overwrite an accepted object")',
  'same(a.final_context_records,finalEpoch','same(f.full_statements,row.full_statements',
  'same(f.object,stages[ns[2]].context_after[row.context_object]','original_numeric_tokens_rounded_or_reserialized:false',
  'numericLexeme(oldCosts[field])===literal','(n+d-1n)/d===BigInt(debit)','a===debit+b',
  'c.prior_completed_child_cpu_is_measured===true','c.older329_completed_cpu_seconds===null','c.prior_debit_is_measurement===false',
  'between(c.cumulative_charged_wall_seconds,0,1200','between(c.cumulative_charged_cpu_seconds,0,1200',
  'oldFailed.context_after===null&&oldFailed.process===null','historicalFifteen.stage===6','historicalFifteen.occurrences===2',
  'historicalFifteen.printed_lists[0],historicalFifteen.printed_lists[1]',
  'Unique current axiom observations; no current Fifteen override'
 ])ok(v.includes(x),"Actual source guard "+x);
 ok(!v.includes("duplicateObservation"),"No live Fifteen duplicate adapter");
 const bind=JSON.parse(f("inactive_binding"));ok(bind.state.startsWith("INACTIVE_"),"Component binding remains inactive");
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(bind[k],null,"Component current "+k+" unbound");
 for(const[k,x]of Object.entries(c.operations))same(x,0,"Contract no-operation "+k);
 same(c.current_context,{base25:{objects:25,files:60},existing_suppliers:{objects:28,files:71},accepted340:{objects:29,files:74},accepted352:{objects:31,files:80},initial:{objects:31,files:86},final:{objects:34,files:89},same_object_replay_and_full_context_immutability:true,canonical_ledger_entries_added:0},"Exact full restoration/final context contract");
 return {
  schema:"p196-original18-remaining3-actual-verifier-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_CURRENT_ACTUAL_VERIFIER_INVOCATION",
  checks,check_count:checks.length,selected:input.selected,inverse:input.inverse.record,
  producer_controller:input.files[input.roles.controller].record,producer_scope:t.fixed_scope.record,
  host_reference:input.files[input.roles.host_reference].record,
  exact_counts:{modules:3,full_endpoints:5,explicit_arguments:60,native_stages:9,native_originals:70,separate_current_bindings:2,historical352_originals:54,historical340_originals:7,initial_objects:31,initial_files:86,final_objects:34,final_files:89},
  source_inverse:{pairs:3,stages,positions},prior_debit:{wall_seconds:662,cpu_seconds:605,group_wall:1200,group_cpu:1200},
  source_gate_only:true,current_actual_verifier_invocations:0,synthetic_current_fixtures:0,native_processes:0,
  provider_or_original_requests:0,ref_mutations:0,old_proof_or_native_suite_reexecutions:0,
  future_current_execution_unbound:true,authorship:input.authorship,
  qualification:"Source/data consistency and syntax only. Full current success requires genuine70 originals, both separate host bindings, observed execution, external host custody and all nine native stages."
 };
}
