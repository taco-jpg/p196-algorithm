function reviewThrough45Unfold(input,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),decls=[],sourceRows=[],currentAPI=JSON.parse(input.priorAPI.text);
 const from=":= by\n  decide +kernel",to=":= by\n  unfold forestStepClaim\n  decide +kernel";
 function check(label,pass,details){checks.push({label,pass:!!pass,...(details===undefined?{}:{details})});}
 const byBefore=Object.fromEntries(input.pairs.map(p=>[p.before.pin.git_blob,p]));
 const phases=[],printedAll=[],insertions=[];
 let countDecl=0,countChanged=0,totalAdded=0;
 for(const pair of input.pairs){
  const {before,after,index}=pair,s=Number(index.module.match(/(\d+)$/)[1]);phases.push(s);
  const operation=input.inverse.value.operations.find(o=>o.module===index.module);
  check("whole-before-pin:"+s,eq(H.pin(before.text),index.before)&&eq(before.pin,index.before));
  check("whole-after-pin:"+s,eq(H.pin(after.text),index.after)&&eq(after.pin,index.after));
  check("whole-author-before:"+s,operation.before.text===before.text&&eq(operation.before.pin,before.pin));
  check("whole-author-after:"+s,operation.after.text===after.text&&eq(operation.after.pin,after.pin));
  check("exact-edit-contract:"+s,eq(operation.edit,{from,to,count:index.explicit_unfold_insertions}));
  const n=before.text.split(from).length-1,m=after.text.split(to).length-1;
  check("exact-edit-count:"+s,n===index.explicit_unfold_insertions&&m===n);
  check("whole-source-forward:"+s,before.text.split(from).join(to)===after.text);
  check("whole-source-inverse:"+s,after.text.split(to).join(from)===before.text);
  check("only-new-unfold-lines:"+s,(before.text.match(/^  unfold forestStepClaim$/gm)||[]).length===0&&(after.text.match(/^  unfold forestStepClaim$/gm)||[]).length===n);
  check("exact-size-increase:"+s,after.pin.bytes-before.pin.bytes===25*n);
  totalAdded+=after.pin.bytes-before.pin.bytes;insertions.push(n);
  for(const k of ["import","open","namespace","set_option","end"]){
   const re=new RegExp("^"+k+"(?: |$).*$","gm");check("unchanged-"+k+":"+s,eq(before.text.match(re),after.text.match(re)));
  }
  const prints=[...before.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  check("unchanged-prints:"+s,eq(prints,[...after.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1])));printedAll.push(...prints);
  check("unchanged-numeric-literal-texts:"+s,eq(before.text.match(/\[(?:\s*\d+\s*,)*\s*\d+\s*\]/g),after.text.match(/\[(?:\s*\d+\s*,)*\s*\d+\s*\]/g)));
  check("kernel-terms-unchanged:"+s,(before.text.match(/decide \+kernel/g)||[]).length===(after.text.match(/decide \+kernel/g)||[]).length);
  check("no-admitted-proof:"+s,!/\b(?:sorry|admit|native_decide)\b/.test(after.text));
  const names=[...before.text.matchAll(/^(?:def|theorem|lemma) ([^\s:(]+)/gm)].map(m=>m[1]);
  check("declaration-order-unchanged:"+s,eq(names,[...after.text.matchAll(/^(?:def|theorem|lemma) ([^\s:(]+)/gm)].map(m=>m[1])));
  const records=input.priorAPI.value.own.filter(a=>a.source.git_blob===before.pin.git_blob);
  check("all-declarations-covered:"+s,eq(records.map(a=>a.name),names));
  const oldIndex=input.priorIndex.value.files.find(f=>f.module===index.module);
  check("prior-peer-source-binding:"+s,oldIndex.git_blob===before.pin.git_blob&&oldIndex.bytes===before.pin.bytes&&oldIndex.sha256===before.pin.sha256);
  const invSubject=input.inventory.value.subjects.find(x=>x.module===index.module);
  check("same-conditional13-module:"+s,!!invSubject&&eq(invSubject.source,before.pin));
  for(const old of records){
   countDecl++;
   const oldAt=before.text.indexOf(old.full);
   check("old-complete-record:"+old.name,oldAt>=0&&old.type+old.separator+old.body===old.full&&eq(H.pin(old.full),old.full_pin));
   check("old-exact-interval:"+old.name,oldAt>=0&&H.utf8(before.text.slice(0,oldAt)).length===old.start_byte&&H.utf8(before.text.slice(0,oldAt+old.full.length)).length===old.end_byte);
   const full=old.full.split(from).join(to),at=after.text.indexOf(full),changed=full!==old.full;
   check("new-complete-record:"+old.name,at>=0&&full.startsWith(old.type+old.separator));
   const now={...old,source:after.pin,start_byte:H.utf8(after.text.slice(0,at)).length,end_byte:H.utf8(after.text.slice(0,at+full.length)).length,full,body:full.slice(old.type.length+old.separator.length),full_pin:H.pin(full)};
   now.body_pin=H.pin(now.body);
   check("identical-public-type:"+old.name,now.type===old.type&&eq(now.type_pin,old.type_pin)&&now.type+now.separator+now.body===now.full);
   check("body-exact-inverse:"+old.name,now.body.split("  unfold forestStepClaim\n").join("")===old.body);
   if(changed){
    countChanged++;check("only-part-proof-changed:"+old.name,new RegExp("^part"+s+"_\\d+_ok$").test(old.name)&&old.kind==="theorem");
    check("exact-old-new-proof:"+old.name,old.body.trim()==="by\n  decide +kernel"&&now.body.trim()==="by\n  unfold forestStepClaim\n  decide +kernel");
    check("full-original-forest-claim:"+old.name,old.type.includes("forestStepClaim "+s+" ")&&old.type.includes(" pForest"+(s+1)+" (lateOneGuard "+(s+1)+")"));
   }else check("other-declaration-full-byte-exact:"+old.name,now.full===old.full&&now.body===old.body);
   const j=currentAPI.own.findIndex(x=>x.qualified_name===old.qualified_name);check("unique-own-record:"+old.name,j>=0&&currentAPI.own.filter(x=>x.qualified_name===old.qualified_name).length===1);
   currentAPI.own[j]=now;
   decls.push({module:index.module,name:old.name,changed_proof:changed,old,current:now});
  }
  sourceRows.push({module:index.module,before:before.pin,after:after.pin,insertions:n,declarations:records.length,prints,imports:[...after.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1])});
 }
 for(const row of currentAPI.source_map){const pair=byBefore[row.pin.git_blob];if(pair)row.pin=pair.after.pin;}
 check("all-nine-phases",eq(phases,[36,37,38,39,40,41,42,43,44]));
 check("exact-insertion-vector",eq(insertions,[2,2,3,3,6,5,10,8,16]));
 check("exact-55-insertions",insertions.reduce((a,b)=>a+b,0)===55&&countChanged===55&&input.index.value.total_insertions===55);
 check("exact-1375-added-bytes",totalAdded===1375);
 check("exact-128-declarations",countDecl===128);
 check("exact-73-prints",printedAll.length===73&&new Set(printedAll).size===73);
 check("called-records-exact",eq(currentAPI.called,input.priorAPI.value.called));
 const oldUntouched=input.priorAPI.value.own.filter(a=>!byBefore[a.source.git_blob]),newUntouched=currentAPI.own.filter(a=>!input.pairs.some(p=>p.after.pin.git_blob===a.source.git_blob));
 check("other-36-own-records-exact",oldUntouched.length===36&&eq(oldUntouched,newUntouched));
 const inverseAPI=JSON.parse(JSON.stringify(currentAPI));
 inverseAPI.own=inverseAPI.own.map(a=>input.priorAPI.value.own.find(o=>o.qualified_name===a.qualified_name)||a);
 inverseAPI.source_map=JSON.parse(JSON.stringify(input.priorAPI.value.source_map));
 check("complete-api-record-inverse",eq(inverseAPI,input.priorAPI.value));
 check("qualification-source-inferred",input.index.value.status==="SOURCE_INFERRED_PREVENTIVE_AMENDMENT_NOT_INVOKED"&&input.index.value.native_invocations===0);
 check("no-through45-failure-claim",input.index.value.qualification.includes("Through45 sources were uninvoked")&&input.index.value.qualification.includes("No failure is attributed to Through45"));
 check("prior-peer-identity",input.index.value.preserved_peer===input.priorReview.pin.git_blob);
 check("prior-native13-identity",input.index.value.prior_inventory===input.inventory.pin.git_blob);
 return{schema:"p196-through45-explicit-unfold-independent-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",counts:{checks:checks.length,source_pairs:9,full_original_amended_texts:18,complete_changed_module_declarations:countDecl,changed_proof_bodies:countChanged,unchanged_other_declarations:countDecl-countChanged,unchanged_type_count:countDecl,unchanged_prints:printedAll.length,insertions:55,added_bytes:totalAdded,inherited_own_records:36,inherited_called_records:currentAPI.called.length},checks,source_comparisons:sourceRows,declarations:decls,current_api_records:currentAPI,qualification:{amendment:"SOURCE_INFERRED_PREVENTIVE",observed_through45_failures:0,through45_native_invocations:0,related_failure_pointer:input.index.value.observed_related_failure,related_diagnostic_read:false,temporal_or_finite_evaluation:0,host_probes:0,global_verdict:false}};
}