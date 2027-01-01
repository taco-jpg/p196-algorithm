function checkLineage31Repair(x,H) {
 const checks=[],findings=[];
 const canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)findings.push(name);};
 const pin=(n,r,p)=>ck(n,eq(H.textPin(r),p));
 pin("original source",x.before,x.old.subject.source);
 pin("current source",x.after,x.current.subject.source);
 pin("unchanged driver",x.driver,x.old.subject.driver);
 pin("exact diagnostic",x.stdout,x.current.current_authority.original_stdout);
 ck("whole current source",x.current.whole_source_utf8===x.after);
 ck("driver metadata unchanged",eq(x.current.complete_public_type_driver,x.old.complete_public_type_driver));
 ck("single proof region",x.inverse.regions.length===1);
 const r=x.inverse.regions[0],at=r.offset_before_utf16,bt=r.offset_after_utf16;
 ck("whole original inverse",x.inverse.before_utf8===x.before);
 ck("whole current inverse",x.inverse.after_utf8===x.after);
 ck("forward",x.before.slice(0,at)+r.after+x.before.slice(at+r.before.length)===x.after);
 ck("reverse",x.after.slice(0,bt)+r.before+x.after.slice(bt+r.after.length)===x.before);
 ck("rejected source identity",eq(x.receipt.source,x.old.subject.source));
 ck("rejected native process",x.receipt.status==="REJECTED"&&x.receipt.exit_code===1&&x.receipt.original_invocations===1&&!x.receipt.adoptable_object);
 ck("rejected qualification",x.qualified.status==="REJECTED"&&x.qualified.usable_fresh_object===false&&eq(x.qualified.original,x.receipt));
 const errors=[...x.stdout.matchAll(/^P196\/CarrySwitchStockLineage\.lean:(\d+):(\d+): error:/gm)].map(m=>[+m[1],+m[2]]);
 ck("seven exact helper errors",eq(errors,[[111,61],[118,45],[120,55],[134,52],[141,33],[141,33],[143,74]]));
 ck("failed sorryAx retained",x.stdout.includes("sorryAx"));
 ck("25 declarations",x.current.own_declarations.length===25&&x.old.own_declarations.length===25);
 for(let i=0;i<x.old.own_declarations.length;i++){
  const o=x.old.own_declarations[i],n=x.current.own_declarations[i];
  ck(o.name+" name/visibility",o.name===n.name&&o.visibility===n.visibility);
  ck(o.name+" header literal",o.full_header===n.full_header);
  ck(o.name+" current extent",x.after.slice(n.source_start_utf16,n.source_end_utf16)===n.full_declaration);
  pin(o.name+" declaration identity",n.full_declaration,n.declaration_identity);
  pin(o.name+" header identity",n.full_header,n.header_identity);
  if(o.name!=="rank_equal_step")ck(o.name+" whole literal",o.full_declaration===n.full_declaration);
 }
 ck("four definitions literal",x.old.own_declarations.filter(d=>d.kind==="def").length===4&&x.old.own_declarations.filter(d=>d.kind==="def").every(o=>x.current.own_declarations.find(n=>n.name===o.name).full_declaration===o.full_declaration));
 ck("15 full types",x.current.public_types.length===15);
 for(let i=0;i<x.old.public_types.length;i++){
  const o=x.old.public_types[i],n=x.current.public_types[i];
  ck(n.name+" type literal",o.full_type===n.full_type&&o.full_header===n.full_header);
  ck(n.name+" example literal",o.full_imported_example===n.full_imported_example);
  ck(n.name+" example extent",x.driver.slice(n.driver_start_utf16,n.driver_end_utf16)===n.full_imported_example);
  ck(n.name+" source pin",eq(n.source,x.current.subject.source));
  ck(n.name+" header extent",x.after.slice(n.source_header_start_utf16,n.source_header_end_utf16)===n.full_header);
 }
 const audits=s=>[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
 ck("11 source audits literal",eq(audits(x.before),audits(x.after))&&audits(x.after).length===11);
 ck("driver ordered audits",eq(audits(x.after).map(n=>x.current.subject.namespace+"."+n),audits(x.driver)));
 ck("API audits literal",eq(x.current.ordered_audits,x.old.ordered_audits));
 ck("77 inherited full contracts literal",eq(x.current.direct_defining_contracts,x.old.direct_defining_contracts)&&x.current.direct_defining_contracts.contracts.length===77);
 ck("45-module cone",x.current.complete_source_closure.modules.length===45);
 const prior=x.old.complete_source_closure.modules.filter(m=>m.object);
 ck("44 prior objects",prior.length===44);
 for(const o of prior)ck(o.module+" provider literal",eq(o,x.current.complete_source_closure.modules.find(m=>m.module===o.module)));
 const own=x.current.complete_source_closure.modules.find(m=>m.module===x.current.subject.module);
 ck("own uncompiled",own.object===null&&own.status==="FRESH_MEASURED_GUARD31_REPAIR_UNCOMPILED"&&eq(own.source,x.current.subject.source));
 for(const d of x.donors.local_donors){
  ck(d.name+" original donor extent",x.donorSource.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  pin(d.name+" donor hash",d.full_declaration,d.declaration_identity);
 }
 const proof=x.current.own_declarations.find(d=>d.name==="rank_equal_step").full_declaration;
 const pushDecl=x.donors.local_donors.find(d=>d.name==="rank_push").full_declaration;
 const push=pushDecl.slice(pushDecl.indexOf(" := by\n")+7).replace(/\bps\b/g,"qs");
 const markDecl=x.donors.local_donors.find(d=>d.name==="mark_add").full_declaration;
 const mark=markDecl.slice(markDecl.indexOf(" := by\n")+7);
 const adapted=push.replace("have hm := mark_add o p","have hm : mark (addLength o p) ≤ mark o+mark p := by\n"+mark);
 const start=proof.indexOf(" := by\n",proof.indexOf("  have hPush"))+7;
 const local=proof.slice(start,proof.indexOf("  have hBound"));
 const norm=s=>s.replace(/\s+/g,"");
 ck("local bound equals qualified donor cases",norm(local)===norm(adapted));
 ck("public global bound retained",proof.includes("have hLe := normalize_rank_le ps"));
 ck("scalar equality before conjunction",proof.includes("have hBound := hPush (normalizeProfile ps)\n  have ht : rank (normalizeProfile ps)=rank ps := by omega\n  refine ⟨ht,?_⟩\n  rw [ht]\n  exact h"));
 ck("no private imported reference",!proof.includes("_private")&&!proof.includes("rank_push"));
 ck("no bypass tokens",!/(^|\W)(sorry|admit|native_decide|axiom|unsafe)(\W|$)/m.test(x.after));
 ck("imports unchanged",eq(x.before.match(/^import .+$/gm),x.after.match(/^import .+$/gm)));
 return {schema:"P196_STOCK_LINEAGE_GUARD31_AUTHOR_CHECKS_V1",comparisons:checks.length,findings,checks,execution:{static_javascript_only:true,native:0,source:0,provider:0,type:0,original_endpoint:0,refs:0}};
}
function materializeLineage31Inputs(raw) {
 const old=JSON.parse(raw.oldAPI), declarations=JSON.parse(raw.declarations), types=JSON.parse(raw.types), closure=JSON.parse(raw.closure), donors=JSON.parse(raw.donors), inverse=JSON.parse(raw.inverse);
 const current={subject:{...old.subject,source:declarations.source},whole_source_utf8:raw.after,own_declarations:declarations.declarations,public_types:types.public_types,complete_public_type_driver:old.complete_public_type_driver,ordered_audits:old.ordered_audits,direct_defining_contracts:old.direct_defining_contracts,complete_source_closure:closure,current_authority:{original_stdout:inverse.original_evidence.stdout}};
 return {before:raw.before,after:raw.after,driver:raw.driver,stdout:raw.stdout,receipt:JSON.parse(raw.receipt),qualified:JSON.parse(raw.qualified),old,current,inverse,donors,donorSource:raw.donorSource};
}