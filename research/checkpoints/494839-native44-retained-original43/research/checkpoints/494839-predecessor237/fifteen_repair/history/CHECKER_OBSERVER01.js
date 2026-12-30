function auditFifthRepair(P,H){
 const checks=[];const check=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const a=P.api,old=P.oldApi,inv=P.inverse;
 check("three public declarations",a.own.length===3);
 check("two retained audits",a.prints.length===2&&eq(a.prints,old.prints));
 check("twelve unchanged called records",eq(a.called,old.called));
 check("three exact source texts",a.whole_sources.length===3);
 for(const s of a.whole_sources)check("source identity "+s.module,eq(H.pin(s.source_text),s.pin));
 const sources=new Map(a.whole_sources.map(s=>[s.module+"@"+s.pin.git_blob,s]));
 for(const [i,r]of [...a.own,...a.called].entries()){
  const s=sources.get(r.module+"@"+r.source.git_blob),sp=r.span;
  const lo=sp.byte_start??sp.start_byte,hi=sp.byte_end??sp.end_byte;
  const sb=s?H.utf8(s.source_text):[],fb=H.utf8(r.full);
  check("source path "+i,!!s&&s.path===r.source_file);
  check("source span "+i,hi-lo===fb.length&&fb.every((v,j)=>sb[lo+j]===v));
  check("full reconstruction "+i,r.type+r.separator+r.body===r.full);
  check("full pin "+i,eq(H.pin(r.full),r.full_pin));
  check("type pin "+i,eq(H.pin(r.type),r.type_pin));
  check("body pin "+i,eq(H.pin(r.body),r.body_pin));
 }
 for(const r of a.own){const o=old.own.find(q=>q.name===r.name);check("unchanged type "+r.name,!!o&&o.type===r.type);if(r.name!=="one_fifth_arithmetic")check("unchanged complete declaration "+r.name,o.full===r.full);}
 check("one complete inverse region",inv.regions.length===1);
 const q=inv.regions[0];
 check("original region",inv.full_old_source.slice(q.old_start_char,q.old_end_char)===q.old_text);
 check("current region",inv.full_current_source.slice(q.new_start_char,q.new_end_char)===q.new_text);
 check("whole forward inverse",inv.full_old_source.slice(0,q.old_start_char)+q.new_text+inv.full_old_source.slice(q.old_end_char)===inv.full_current_source);
 check("whole reverse inverse",inv.full_current_source.slice(0,q.new_start_char)+q.old_text+inv.full_current_source.slice(q.new_end_char)===inv.full_old_source);
 check("old full pin",eq(H.pin(inv.full_old_source),inv.old));
 check("new full pin",eq(H.pin(inv.full_current_source),inv.current));
 const s=inv.full_current_source;
 check("imports unchanged",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...inv.full_old_source.matchAll(/^import (.+)$/gm)].map(x=>x[1])));
 check("options unchanged",eq([...s.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...inv.full_old_source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])));
 check("prints unchanged",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[...inv.full_old_source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1])));
 check("no bypass",!/(^|\s)(sorry|admit|native_decide|by_contra)(\s|$)|^axiom\s/m.test(s));
 check("left quotient explicit",s.includes("have qa1 : (a+1)/10=1 := by omega"));
 check("right quotient explicit",s.includes("have qc1 : (c+1)/10=1 := by omega"));
 check("first linear conservation equation",s.includes("have beq : b+19=2*a+h := by omega"));
 check("second linear conservation equation",s.includes("have deq : d+19=2*c+l := by omega"));
 check("seven coefficient cases",s.includes("rcases alternatives with a10 | a11 | a12 | a13 | a14 | a15 | a16"));
 check("old bit cross product removed",!s.includes("rcases kbit")&&!s.includes("rcases vbit")&&!s.includes("rcases lbit"));
 check("explicit profile constructors",s.includes("exact Or.inl")&&s.includes("exact Or.inr")&&s.includes("exact False.elim bad"));
 const failure=P.failure;
 check("original failed exact source",failure.source.git_blob===inv.old.git_blob);
 check("single original invocation",failure.compiler_invocations===1&&failure.returncode===1);
 check("original has no audits or object",failure.printed_axioms.length===0&&failure.object===null);
 check("unchanged 1200 second 6 GiB limits",failure.limits.wall_seconds_per_source===1200&&failure.limits.address_space_bytes===6442450944&&failure.limits.threads===1);
 check("stderr exact observed OOM",P.stderr==="INTERNAL PANIC: out of memory\n\n");
 return {schema:"fifth-core-proof-repair-static-comparison-v2",status:checks.every(c=>c.pass)?"PASS":"FAIL",total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,not_performed:["Successor Lean invocation","Physical evaluation","Old predicate/query replay","Accepted source rebuild"]};
}
