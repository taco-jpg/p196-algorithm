function checkFifteenHigh(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact};")();
 const checks=[];function ok(id,v,detail){if(!v)throw Error("FAILED "+id+" "+JSON.stringify(detail));checks.push({id,pass:true,...(detail===undefined?{}:{detail})});}
 function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
 function exact(x,id){const p=pin(x.raw);ok(id,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
 for(const [k,v]of Object.entries(O))exact(v,"output."+k);
 exact(I.original.source,"original.source");exact(I.original.audit,"original.audit");exact(I.foundation,"Foundation");
 let original=O.source.raw;for(const [before,after]of [...I.changes].reverse()){ok("inverse."+checks.length,original.split(after).length===2);original=original.replace(after,before);}
 ok("whole.exact.inverse",original===I.original.source.raw);
 const d=P.decl(O.source.raw,"theorem "+I.endpoint),a=P.decl(O.audit.raw,"example"),old=P.decl(I.original.source.raw,"theorem fifteen_nine_forces_preceding_three");
 ok("full38",d.names.length===38);ok("first37.same",P.compact(d.groups.slice(0,-1).map(g=>g.raw).join("\n"))===P.compact(old.groups.slice(0,-1).map(g=>g.raw).join("\n")));
 ok("high.last.caller",P.compact(d.groups.at(-1).raw)==="(hFHigh:17≤fi)");
 ok("whole.audit.domain",P.compact(d.domain)===P.compact(a.domain));ok("whole.audit.result",P.compact(d.result)===P.compact(a.result));
 ok("full.audit.application",P.compact(a.body)==="byexact@"+I.module+"."+I.endpoint+d.names.join(""));
 ok("one.public",(O.source.raw.match(/^theorem /gm)||[]).length===1);
 ok("Foundation.only",JSON.stringify(O.source.raw.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 ok("no.placeholder",!/\b(sorry|admit|axiom|native_decide)\b/.test(O.source.raw));
 ok("no.suppressed.lint",!/(by_contra|set_option linter|warningAsError false)/.test(O.source.raw));
 ok("all.four.helpers.literal",O.source.raw.includes(I.helpers));
 const suffix="  have hDRange : 10≤d i ∧ d i≤11 := by omega";
 ok("common.proof.suffix.literal",d.body.slice(d.body.indexOf(suffix))===old.body.slice(old.body.indexOf(suffix)));
 for(const name of ["hFA","hAE","hED","hDU","hUR","hDUP","hURP","hRQP","hQSP"])ok("actual.map."+name,d.groups.some(g=>g.names.includes(name))&&new RegExp("rw \\[([^\\]]*,)?"+name+"(,|\\])").test(d.body));
 ok("no.added.guard",!d.groups.some(g=>/Guard|s \(i-1\)/.test(g.type)));
 for(const name of ["hFG","hAG","hEG","hDNg","hUNg","hRNg","hQG"])ok("clock."+name,d.names.includes(name));
 ok("room.original",d.groups.some(g=>g.names.includes("hi2")&&P.compact(g.type)==="2≤i")&&d.groups.some(g=>g.names.includes("hi")&&P.compact(g.type)==="i<L"));
 function cells(prev,cur,lowPrev){
  if(!Number.isInteger(prev)||!Number.isInteger(cur)||prev<0||prev>18||cur<0||cur>18)return[];
  const out=[];for(const lp of lowPrev===undefined?[0,1]:[lowPrev])for(const bn of [0,1]){
   const l=Math.floor((prev+lp)/10),ln=Math.floor((cur+l)/10),b=Math.floor((cur+bn)/10),bp=Math.floor((prev+b)/10);
   if([l,ln,b,bp].every(x=>x===0||x===1))out.push({prev,cur,lp,l,ln,bp,b,bn});
  }return out;
 }
 const grow=c=>(c.cur+c.l)%10+c.prev+c.b-10*c.bp;
 const ng=c=>(c.cur+c.l)%10+(c.cur+c.bn)%10;
 const ngPrev=c=>(c.prev+c.lp)%10+(c.prev+c.b)%10;
 const states=[],stages={};
 for(const high of[17,18]){
  const stage={F:0,A:0,E:0,D:0,U:0,R:0,Q:0};stages[high]=stage;
  for(const f of cells(15,high)){stage.F++;for(const a of cells(8,grow(f))){stage.A++;for(const e of cells(15,grow(a))){stage.E++;for(const d of cells(8,grow(e),0)){stage.D++;for(const u of cells(ngPrev(d),ng(d),1)){stage.U++;for(const r of cells(ngPrev(u),ng(u),1)){stage.R++;for(const q of cells(1,ngPrev(r))){stage.Q++;states.push({f,a,e,d,u,r,q,s:grow(q)});}}}}}}}
 }
 ok("both.high.cases.nonvacuous",states.some(s=>s.f.cur===17)&&states.some(s=>s.f.cur===18),stages);
 const properties=[
  ["S_previous",z=>z.s===3],["A_affine",z=>z.a.cur+3===z.f.cur],["E_affine",z=>z.e.cur+4===z.f.cur],
  ["D_affine",z=>z.d.cur+7===z.f.cur],["U_bound",z=>z.u.cur<=3],["R_bound",z=>z.r.cur<=8],
  ["D_back",z=>z.d.b===1],["U_back",z=>z.u.b===0],["R_back",z=>z.r.b===0],
  ["U_previous",z=>z.u.prev===17],["R_previous",z=>z.r.prev===15],["Q_previous",z=>z.q.cur===11],
  ["F_low",z=>z.f.l===1&&z.f.ln===1&&z.f.bp===1&&z.f.b===1],
  ["A_ports",z=>z.a.l===0&&z.a.ln===1&&z.a.bp===0&&z.a.b===1],
  ["E_ports",z=>z.e.l===1&&z.e.ln===1&&z.e.bp===1&&z.e.b===1],
  ["D_ports",z=>z.d.l===0&&z.d.ln===1&&z.d.bp===0&&z.d.b===1],
  ["U_R_next",z=>z.u.ln===0&&z.u.b===0&&z.r.b===0],
  ["Q_ports",z=>z.q.l===0&&z.q.bp===0&&z.q.ln===1&&z.q.b===1]
 ];
 for(const [name,p]of properties)ok("complete.local."+name,states.every(p),{states:states.length});
 for(const name of["f","a","e","d","u","r","q"])ok("free.after."+name,new Set(states.map(z=>z[name].bn)).size===2);
 const projections=[...new Set(states.map(z=>JSON.stringify([z.f.cur,z.a.cur,z.e.cur,z.d.cur,z.u.cur,z.r.cur,z.s])))].map(JSON.parse);
 const findings=[
 "New Foundation-only full38 high-value leaf; the old nine-value source is preserved as a separate immutable input.",
 "All first37 callers are identical; the final hFNine caller becomes the explicit 17≤F_i hypothesis.",
 "Admissibility supplies F_i≤18 internally; no caller bound or fixed tail is added.",
 "The four complete private declarations are literal donor copies.",
 "The proof suffix from D_i∈[10,11] to S_(i-1)=3 is byte-identical to the saved original proof.",
 "Only the current growing F/A/E carry chain changes: A_i+3=F_i, E_i+4=F_i, D_i+7=F_i.",
 "All seven row clocks and nine point maps remain explicit and use the SAME functions.",
 "Every public result field is checked on complete local carry states for17 and18.",
 "Each row's reflected-after bit remains free in the necessary local system.",
 "No old nine-case calculation, producer, census or supplier proof suite was executed.",
 "No actual196 occurrence or finite symmetric realization follows from these local states.",
 "Native elaboration and actual24 transport remain separate."
 ];
 return{schema:"p196-fifteen-high-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,
 metrics:{checks:checks.length,findings:findings.length,arity:38,local_states:states.length},check_results:checks,findings,
 sources:{source:O.source.pin,audit:O.audit.pin},local:{stages,whole_states:pin(JSON.stringify(states)),projection_headers:["F_i","A_i","E_i","D_i","U_i","R_i","S_previous"],projections},
 qualification:"Static source/API and complete finite local-carry DATA do not certify Lean compilation.",native:0,host:0,old_suite:0};
}