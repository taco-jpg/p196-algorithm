function checkOutgoingSourceAPI(x,H){
 const checks=[],q=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const sourceMap=new Map(x.sources.map(s=>[s.pin.git_blob,s]));
 for(const s of x.sources)q("whole:"+s.module,pin(H.pin(s.text),s.pin));
 for(const [label,api] of [["base",x.baseApi],["letters",x.letterApi]])for(const group of ["own","called"])api[group].forEach((r,i)=>{
  const s=sourceMap.get(r.source.git_blob),id=label+":"+group+":"+i+":"+r.name;
  q(id+":source",!!s);if(!s)return;
  q(id+":source_pin",pin(s.pin,r.source));
  q(id+":chars",s.text.slice(r.span.char_start,r.span.char_end)===r.full);
  q(id+":bytes",eq(H.utf8(s.text).slice(r.span.byte_start,r.span.byte_end),H.utf8(r.full)));
  q(id+":start",H.utf8(s.text.slice(0,r.span.char_start)).length===r.span.byte_start);
  q(id+":end",H.utf8(s.text.slice(0,r.span.char_end)).length===r.span.byte_end);
  q(id+":split",r.type+r.separator+r.body===r.full);
  for(const f of ["full","type","body"])q(id+":"+f+"_pin",pin(H.pin(r[f]),r[f+"_pin"]));
  q(id+":module",s.module===r.module);
  q(id+":path",r.source_file.endsWith(r.module.replaceAll(".","/")+".lean.txt"));
  if(r.name==="actualState"||r.name==="candidate"||r.kind==="structure"){const p=r.full.indexOf(" where\n");q(id+":where",p>=0&&r.type===r.full.slice(0,p)&&r.separator===" where\n"&&r.body===r.full.slice(p+" where\n".length));}
  if(r.kind==="theorem")q(id+":proof",r.full.indexOf(" :=")===r.type.length&&r.separator===" :="&&r.body.trim().length>0);
 });
 const own=x.baseApi.own.concat(x.letterApi.own);q("own40",own.length===40);
 const subjects=x.sources.filter(s=>s.path.startsWith("source/"));q("subjects3",subjects.length===3);
 for(const s of subjects){
  const rs=own.filter(r=>r.source.git_blob===s.pin.git_blob).sort((a,b)=>a.span.char_start-b.span.char_start);
  const starts=[...s.text.matchAll(/^(?:private\s+)?(?:def|theorem|structure|instance)\b/gm)].map(m=>m.index);
  q("inventory:"+s.module,eq(starts,rs.map(r=>r.span.char_start)));
  const ps=[...s.text.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
  q("prints:"+s.module,eq(ps,x.baseApi.prints.concat(x.letterApi.prints).filter(p=>p.module===s.module).map(p=>p.name)));
  for(const n of ps)q("print:"+s.module+":"+n,rs.some(r=>r.name===n));
  q("no_placeholder:"+s.module,!/^\s*(axiom|opaque)\s|(^|\W)(sorry|admit|native_decide)(\W|$)/m.test(s.text));
 }
 q("old_pin",pin(H.pin(x.source01),x.inverse.before));q("new_pin",pin(H.pin(x.letters),x.inverse.after));
 q("inverse_old",x.inverse.operation.before===x.source01);q("inverse_new",x.inverse.operation.after===x.letters);
 q("forward",x.source01.replace(x.inverse.operation.before,x.inverse.operation.after)===x.letters);
 q("reverse",x.letters.replace(x.inverse.operation.after,x.inverse.operation.before)===x.source01);
 for(const r of x.letterApi.own.filter(r=>r.name!=="run_letter_conditions"))q("preserved:"+r.name,x.source01.includes(r.full));
 const added=own.find(r=>r.name==="run_letter_conditions");
 const oldRecovered=x.letters.replace(added.full+"\n\n","").replace("#print axioms run_letter_conditions\n","").replace("/-- Exact finite-letter conditions inherited by every Run. The final scalar\nletter is consumed by the final transition, not discarded at closure. -/\n","");
 q("only_theorem_and_print_added",oldRecovered===x.source01);
 for(const [n,s] of Object.entries(x.iface.complete_signatures))q("signature:"+n,x.letterApi.own.find(r=>r.name===n)?.type===s);
 q("iface_pin",pin(x.iface.source,H.pin(x.letters)));
 return {schema:"p196-outgoing-independent-source-api-comparison-v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),counts:{own:40,called_records:41,whole_sources:8,prints:11},operations:{native:0,physical:0,query:0}};
}