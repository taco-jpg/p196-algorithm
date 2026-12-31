return function(I,H){
 const checks=[];const check=(name,ok)=>{checks.push({name,ok:!!ok});};
 const P=JSON.parse(I.patch),B=JSON.parse(I.bundle);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const obj=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function extract(r,expected){
   if(!obj(r))throw Error("Malformed record");
   const carriers=[];if(own(r,"source"))carriers.push(r.source);
   if(own(r,"target")){if(!obj(r.target))throw Error("Malformed target");if(own(r.target,"source"))carriers.push(r.target.source);}
   if(!carriers.length)throw Error("Missing carrier");
   const ids=carriers.map(v=>obj(v)?v.git_blob:v);
   if(!ids.every(v=>typeof v==="string"&&v.length===40&&/^[0-9a-f]{40}$/.test(v)))throw Error("Malformed ID");
   if(!ids.every(v=>v===expected))throw Error("Conflicting ID");
   return ids[0];
 }
 check("actual bundle exact pin",pinEq(H.pin(I.bundle),P.actual_receipts));
 check("actual original count",B.count===44&&B.rows.length===44);
 check("guard coverage",eq([...new Set(B.rows.map(r=>r.guard))],[1,2,3,4,5,6,7,8,9]));
 for(const e of P.edits){
   const before=I[e.label+"_before"],after=I[e.label+"_after"];
   check(e.label+" original exact pin",pinEq(H.pin(before),e.before));
   check(e.label+" successor exact pin",pinEq(H.pin(after),e.after));
   check(e.label+" unique old block",before.split(P.old_block).length===2);
   check(e.label+" unique anchor",before.split(P.insertion_anchor).length===2);
   check(e.label+" exact two-location forward patch",before.replace(P.old_block,P.new_block).replace(P.insertion_anchor,P.helper+P.insertion_anchor)===after);
   check(e.label+" exact inverse restores all other bytes",after.replace(P.helper,"").replace(P.new_block,P.old_block)===before);
   check(e.label+" helper unique",after.split(P.helper).length===2);
   check(e.label+" old unsafe read absent",!after.includes(P.old_block));
   check(e.label+" original checks literal",after.includes('need(source_id==receipt["source"] and source_id in selected and')&&after.includes('R["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY"')&&after.includes('R.get("reentry_allowed",R.get("automatic_reentry_allowed")) is False'));
 }
 for(const row of B.rows){
   const r=JSON.parse(row.raw),tag="Guard"+row.guard+":"+row.pin.git_blob;
   check(tag+" exact raw pin",pinEq(H.pin(row.raw),row.pin));
   check(tag+" original nested identity",obj(r.target)&&obj(r.target.source)&&r.target.source.git_blob===row.source);
   check(tag+" original module",r.target?.module===row.module);
   check(tag+" inherited top-level read is absent",!own(r,"source"));
   let value,error;try{value=extract(r,row.source);}catch(e){error=String(e);}
   check(tag+" extracted expected ID",!error&&value===row.source);
   check(tag+" original consumption",r.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
   check(tag+" original no reentry",r.reentry_allowed===false);
 }
 for(const f of P.fixtures){
   let accepted=false,value;try{value=extract(f.record,f.expected);accepted=true;}catch{}
   check("fixture:"+f.id,accepted===f.accept&&(!accepted||value===f.expected));
 }
 return {schema:"P196_RECEIPT_REPAIR_SOURCE_DATA_REVIEW_V1",status:checks.every(r=>r.ok)?"PASS_SOURCE_DATA_ONLY":"FAIL",checks:checks.length,failures:checks.filter(r=>!r.ok),all:checks,actual_receipts:B.rows.length,fixtures:P.fixtures.length,python_execution:0,native_execution:0,qualification:"JavaScript source/data comparisons only. Python tests are separately supplied and not executed. No inferred run52965083554 phase or consumption."};
}