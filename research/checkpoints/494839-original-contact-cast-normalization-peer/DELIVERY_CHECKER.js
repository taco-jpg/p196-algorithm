function checkCastDelivery(input,read,identity){
 const checks=[],norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v,same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,ck=(id,ok)=>checks.push({id,ok:!!ok}),doc=p=>JSON.parse(read(p.git_blob));
 const ix=doc(input.INDEX),map=doc(input.MAP),app=doc(input.APPEND),hand=doc(input.HANDOFF),rows=[...map.files,...app.files],by=new Map(rows.map(x=>[x.path,x]));
 ck("paths.unique",new Set(rows.map(x=>x.path)).size===rows.length);
 ck("paths.source_only",rows.every(x=>!x.path.endsWith(".lean")&&!x.path.endsWith("/ACTIVATE.json")&&!x.path.startsWith(".github/")));
 for(const r of rows)ck("readback."+r.path,same(identity(read(r.git_blob)),pin(r)));
 ck("delivery.map",same(app.map,input.MAP)&&same(hand.map,input.MAP)&&same(hand.index,input.INDEX));
 ck("delivery.subjects",same(ix.subjects,hand.subjects));
 for(const r of input.subjects){
  const x=ix.subjects.find(x=>x.index===r.index),part=r.name==="quotients"?"quotient":r.name,path=map.root+"/"+part+"/";
  ck(r.name+".subject",x.module===r.module&&same(x.source,r.source)&&same(x.prior_source,r.prior_source)&&same(x.driver,r.driver)&&same(x.API,r.API)&&same(x.inverse,r.inverse));
  for(const[k,file]of [["source","SOURCE.lean.txt"],["driver","IMPORTED_PUBLIC_TYPES.lean.txt"],["API","FULL_API.json"],["inverse","WHOLE_SOURCE_INVERSE.json"]])ck(r.name+".map."+k,same(pin(by.get(path+file)),r[k]));
 }
 ck("counts.current",same(ix.fixed19_after,{sources:19,source_bytes:232310,driver_bytes:99038,public_types:75,audits:61,providers:58})&&same(ix.fixed19_after,hand.fixed19_after));
 ck("counts.own",ix.counts.subjects===3&&ix.counts.complete_declarations===25&&ix.counts.unchanged_other_bodies===22&&ix.counts.public_types===12&&ix.counts.audits===9);
 ck("author_checks.bound",same(ix.files.checks,input.author_checks)&&doc(input.author_checks).comparisons===1307&&doc(input.author_checks).failures===0&&doc(input.author_checks).findings.length===0);
 return{schema:"P196_GUARD35_THREE_CAST_DELIVERY_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:0};
}
