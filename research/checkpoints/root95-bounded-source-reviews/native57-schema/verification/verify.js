function(input,H){
 const checks=[]; const check=(label,ok,detail=null)=>checks.push({label,pass:!!ok,...(detail===null?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinok=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const delta=JSON.parse(input.delta);
 for(const item of delta.code){
  const src=input.files[item.file]; check(item.file+" exact after pin",pinok(src,item.after));
  let reverse=src, framesOK=true;
  for(const frame of [...item.frames].reverse()){
   if(reverse.slice(frame.offset,frame.offset+frame.after.length)!==frame.after){framesOK=false;break;}
   reverse=reverse.slice(0,frame.offset)+frame.before+reverse.slice(frame.offset+frame.after.length);
  }
  check(item.file+" measured inverse restores exact previous bytes",framesOK&&pinok(reverse,item.before));
 }
 let opCount=0;
 for(const item of delta.json){
  const text=input.files[item.file];check(item.file+" exact after pin",pinok(text,item.after));
  const obj=JSON.parse(text);let good=true;
  for(const op of [...item.operations].reverse()){
   opCount++;let parent=obj;for(const k of op.path.slice(0,-1))parent=parent[k];const key=op.path.at(-1);
   if(op.op==="replace"){if(!eq(parent[key],op.after))good=false;parent[key]=op.before;}
   else if(op.op==="add"){if(!eq(parent[key],op.after))good=false;delete parent[key];}
   else good=false;
  }
  check(item.file+" all declared JSON changes reverse exactly",good&&pinok(JSON.stringify(obj,null,2)+"\n",item.before));
 }
 const record=JSON.parse(input.record),adopt=JSON.parse(input.adoption),ledger=JSON.parse(input.ledger),ev=JSON.parse(input.evidence);
 check("whole real record, adoption, ledger identities",pinok(input.record,ev.record)&&pinok(input.adoption,ev.adoption)&&pinok(input.ledger,record.cumulative_consumption));
 check("exact generation57 real schemas",record.schema==="P196_NATIVE57_TERMINAL_ORIGINAL_EVIDENCE_V1"&&record.status==="ROOT_VERIFIED_TERMINAL_ORIGINAL_FILES"&&record.adoption_state==="ROOT_VERIFIED_ORIGINAL_PASS_OBJECTS_ADOPTED"&&adopt.schema==="P196_NATIVE57_ORIGINAL_PASS_ADOPTION_V1"&&adopt.status==="ROOT_VERIFIED_ORIGINAL_OBJECTS_ADOPTED");
 const expected={selected:82,pass:19,rejected:15,timeout:0,uninvoked:48,consumed:34,unknown:0,clean_audits:112,accepted_before:987,accepted_after:1006,new_object_bytes:19525808};
 check("real exact accounting fields",eq(record.counts,expected)&&eq(adopt.counts,expected));
 const rows=record.dispositions,pass=rows.filter(x=>x.raw_status==="PASS"),cons=rows.filter(x=>x.classification==="CONSUMED_COMPLETE"),un=rows.filter(x=>x.classification==="EXPLICIT_UNINVOKED");
 check("ordered82 dispositions, complete34 and explicit48",rows.length===82&&new Set(rows.map(x=>x.source.git_blob)).size===82&&rows.every((x,i)=>x.index===i)&&cons.length===34&&un.length===48&&pass.length===19&&rows.filter(x=>x.raw_status==="REJECTED").length===15&&eq(cons.map(x=>x.source.git_blob),record.consumed_source_ids)&&eq(un.map(x=>x.source.git_blob),record.uninvoked_source_ids));
 check("same run/head and real registry fields",adopt.run===record.run_id&&adopt.job===record.job_id&&adopt.head===record.head&&adopt.registry_before.git_blob===record.old_registry.git_blob&&adopt.registry_before.count===987&&adopt.registry_after.git_blob===record.new_registry.git_blob&&adopt.registry_after.count===1006);
 const ps=new Map(pass.map(x=>[x.module,x]));
 check("nineteen real adoption source/object/receipt correlations",adopt.adoptions.length===19&&new Set(adopt.adoptions.map(x=>x.module)).size===19&&adopt.adoptions.every(x=>{const y=ps.get(x.module);return y&&x.index===y.index&&eq(x.source,y.source)&&eq(x.original_receipt,y.receipt)&&eq(x.source,x.provider.source)&&eq(x.object,x.provider.object);}));
 check("112 permitted axiom reports and original object bytes",adopt.adoptions.reduce((s,x)=>s+x.audits.length,0)===112&&adopt.adoptions.every(x=>x.audits.every(y=>y.axioms.every(z=>["propext","Classical.choice","Quot.sound"].includes(z))))&&adopt.adoptions.reduce((s,x)=>s+x.object.bytes,0)===19525808);
 const latest=ledger.runs.filter(x=>x.native===57);
 check("real minimal57 ledger compatible without fabricated optional fields",latest.length===1&&eq(latest[0].original_batch,record.original_batch)&&eq(latest[0].consumed_source_ids,record.consumed_source_ids)&&ledger.consumed_source_ids.length===655&&new Set(ledger.consumed_source_ids).size===655&&eq(ledger.basis_previous_ledger,record.previous_cumulative_consumption));
 check("unchanged new subject IDs remain absent",delta.unchanged.source_ids.every(x=>!rows.some(y=>y.source.git_blob===x)&&!ledger.consumed_source_ids.includes(x)));
 for(const option of ["pair","pilot"]){
  const hook=input.files[option+"/owner_scope_hook.py"],authority=JSON.parse(input.files[option+"/unissued/OWNER_AUTHORITY.DRAFT.json"]);
  check(option+" explicit legacy and57 dispatch; unknown rejected",hook.includes('if number == 57:\n        return complete_original57(record)')&&hook.includes('need(number in {55, 56}')&&hook.includes('need(record.get("run_number") in {55, 56}')&&hook.includes('need(same_pin(record_pin, NATIVE57["record"])'));
  check(option+" pinned real57 evidence before transition",hook.includes('record == read(NATIVE57["record"])')&&hook.includes('same_pin(record["adoption"], NATIVE57["adoption"])')&&hook.includes('same_pin(adoption["disposition_record"], NATIVE57["dispositions"])'));
  check(option+" authority remains unissued",["UNISSUED","NOT_AUTHORIZED"].some(x=>JSON.stringify(authority).includes(x))&&delta.authority_issued===false);
 }
 check("exact change inventory and unchanged subject context",opCount===46&&delta.code.length===4&&delta.unchanged.accepted_provider_count===106&&delta.unchanged.accepted_role_count===212&&delta.unchanged.raw_bytes===72151412&&delta.unchanged.owner_core_count===8);
 return {schema:"P196_ROOT95_NATIVE57_SCHEMA_BOUNDED_REVIEW_V1",status:checks.every(x=>x.pass)?"BOUNDED_SOURCE_REVIEW_PASS_NATIVE_UNINVOKED":"REVIEW_FINDINGS",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,scope:"Independent exact delta inverse and real published schema-field checks. No Python, authority, source compile, provider or native entry. No rechecking of accepted proof validity.",python_executed:false,native_executed:false,authority_issued:false};
}
