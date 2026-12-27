function checkFresh43Identities(subjects,own,refs,called,H){
 const checks=[];
 const ck=(name,ok,detail={})=>{checks.push({name,passed:!!ok,...detail});if(!ok)throw Error(name);};
 const pinEq=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const texts=[...subjects,...refs],byPin=new Map(texts.map(s=>[s.pin.git_blob,s]));
 ck("four subject sources",subjects.length===4);
 ck("seventeen full own declarations",own.length===17);
 ck("fifty-four retained called declarations",called.length===54);
 ck("thirty-two full subject/reference texts",texts.length===32);
 for(const s of texts)ck("whole-source identity "+s.module,pinEq(H.pin(s.text),s.pin),{source:s.pin});
 for(const [i,r] of [...own,...called].entries()){
  const p=r.source||r.source_pin,s=byPin.get(p.git_blob),start=r.start_byte??r.start_utf8,end=r.end_byte??r.end_utf8;
  const label=i+":"+r.qualified_name;
  ck("source present "+label,!!s);
  ck("source pin "+label,pinEq(s.pin,p));
  const bytes=H.utf8(s.text),fullBytes=H.utf8(r.full);
  ck("complete byte interval "+label,JSON.stringify(bytes.slice(start,end))===JSON.stringify(fullBytes),{source:p,start,end});
  ck("type separator body reconstruction "+label,r.type+r.separator+r.body===r.full);
  ck("full pin "+label,pinEq(H.pin(r.full),r.full_pin));
  ck("type pin "+label,pinEq(H.pin(r.type),r.type_pin));
  ck("body pin "+label,pinEq(H.pin(r.body),r.body_pin));
 }
 const prints=[];
 for(const s of subjects){
  const ns=s.text.match(/^namespace ([^\s]+)$/m)[1];
  for(const m of s.text.matchAll(/^#print axioms ([^\s]+)$/mg)){
   const q=ns+"."+m[1]; prints.push({module:s.module,name:q});
   ck("source-bound printed theorem "+q,own.some(r=>r.qualified_name===q&&r.source_pin.git_blob===s.pin.git_blob));
  }
  ck("no new proof escape "+s.module,!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(s.text));
 }
 ck("fourteen printed endpoints",prints.length===14);
 ck("unique own qualified declarations",new Set(own.map(d=>d.qualified_name)).size===own.length);
 ck("exact physical context module",subjects[3].module==="P196.W20ScalarT240.Terminal22Selected16FreshPhase45PartitionContext");
 const directImports=subjects.map(s=>({module:s.module,source:s.pin,imports:Array.from(s.text.matchAll(/^import ([^\s]+)$/mg),m=>m[1])}));
 const order=new Map(subjects.map((s,i)=>[s.module,i]));
 for(const [i,row] of directImports.entries())for(const imp of row.imports){
  ck("direct import bound "+row.module+" -> "+imp,texts.some(s=>s.module===imp));
  if(order.has(imp))ck("source build order "+row.module+" -> "+imp,order.get(imp)<i);
 }
 return{schema:"p196-fresh43-source-api-identity-comparison-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",counts:{subjects:4,own:17,called:54,whole_sources:32,prints:14,checks:checks.length},checks,prints,directImports};
}
