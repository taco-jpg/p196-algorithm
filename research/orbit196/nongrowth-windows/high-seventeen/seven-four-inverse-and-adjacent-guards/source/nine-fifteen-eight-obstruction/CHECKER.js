function checkEight(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact};")(),checks=[];
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 function ok(id,x,detail){if(!x)throw Error("FAILED "+id);checks.push({id,pass:true,...(detail===undefined?{}:{detail})});}
 function exact(x,id){const p=pin(x.raw);ok(id,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
 for(const[k,v]of Object.entries(O))exact(v,"output."+k);
 exact(I.parent.source,"parent.source");exact(I.parent.audit,"parent.audit");exact(I.foundation,"Foundation");
 const delta=JSON.parse(O.delta.raw),end="\nend "+I.module+"\n";
 ok("whole.source.inverse",O.source.raw.replace(delta.sourceInsertion+end,end)===I.parent.source.raw);
 ok("whole.audit.prefix",O.audit.raw===I.parent.audit.raw+delta.auditAppend);
 const old=P.decl(I.parent.source.raw,"theorem fifteen_high_forces_preceding_three"),old2=P.decl(O.source.raw,"theorem fifteen_high_forces_preceding_three"),d=P.decl(O.source.raw,"theorem "+I.endpoint),a=P.decl(O.audit.raw,"example",I.parent.audit.raw.length);
 ok("old38.whole.header",old.header===old2.header);ok("old38.whole.proof",old.body===old2.body);
 ok("new38",d.names.length===38);ok("first37.same",P.compact(d.groups.slice(0,-1).map(g=>g.raw).join(""))===P.compact(old.groups.slice(0,-1).map(g=>g.raw).join("")));
 ok("eight.last.caller",P.compact(d.groups.at(-1).type)==="fi=8");
 ok("new.declaration.exact",d.header+" := "+d.body===I.newDeclaration);
 ok("new.audit.full.domain",P.compact(d.domain)===P.compact(a.domain));ok("new.audit.full.conclusion",P.compact(d.result)===P.compact(a.result));
 ok("new.audit.full.application",P.compact(a.body)==="byexact@"+I.module+"."+I.endpoint+d.names.join(""));
 ok("two.publics",(O.source.raw.match(/^theorem /gm)||[]).length===2);
 ok("no.sorry.native.or.suppression",!/\b(sorry|admit|axiom|native_decide|by_contra)\b|set_option linter/.test(O.source.raw));
 const suffix="  have hDRange : 10≤d i ∧ d i≤11 := by omega";
 ok("downstream.suffix.literal",d.body.slice(d.body.indexOf(suffix))===old.body.slice(old.body.indexOf(suffix)));
 for(const name of["hFA","hAE","hED","hDU","hUR","hDUP","hURP","hRQP","hQSP"])ok("same.map."+name,d.names.includes(name)&&new RegExp("rw \\[([^\\]]*,)?"+name+"(,|\\])").test(d.body));
 function cells(prev,cur,fixed){
  const out=[];if(prev<0||prev>18||cur<0||cur>18)return out;
  for(const lp of fixed===undefined?[0,1]:[fixed])for(const bn of[0,1]){
   const l=Math.floor((prev+lp)/10),ln=Math.floor((cur+l)/10),b=Math.floor((cur+bn)/10),bp=Math.floor((prev+b)/10);
   if([l,ln,b,bp].every(x=>x===0||x===1))out.push({prev,cur,lp,l,ln,bp,b,bn});
  }return out;
 }
 const g=c=>(c.cur+c.l)%10+c.prev+c.b-10*c.bp,ng=c=>(c.cur+c.l)%10+(c.cur+c.bn)%10,ngp=c=>(c.prev+c.lp)%10+(c.prev+c.b)%10;
 const states=[];
 for(const f of cells(15,8))for(const a of cells(8,g(f)))for(const e of cells(15,g(a)))for(const d of cells(8,g(e),0))for(const u of cells(ngp(d),ng(d),1))for(const r of cells(ngp(u),ng(u),1))for(const q of cells(1,ngp(r)))states.push({f,a,e,d,u,r,q,s:g(q)});
 ok("nonempty.local",states.length>0,states.length);
 const assertions=[
 ["S3",x=>x.s===3],["A14",x=>x.a.cur===14],["E13",x=>x.e.cur===13],["D10",x=>x.d.cur===10],
 ["Ubound",x=>x.u.cur<=3],["Rbound",x=>x.r.cur<=8],
 ["Dback1",x=>x.d.b===1],["Uback0",x=>x.u.b===0],["Rback0",x=>x.r.b===0],
 ["Uprev17",x=>x.u.prev===17],["Rprev15",x=>x.r.prev===15],["Qprev11",x=>x.q.cur===11],
 ["Fports",x=>x.f.l===1&&x.f.ln===0&&x.f.bp===1&&x.f.b===0],
 ["Aports",x=>x.a.l===0&&x.a.ln===1&&x.a.bp===0&&x.a.b===1],
 ["Eports",x=>x.e.l===1&&x.e.ln===1&&x.e.bp===1&&x.e.b===1]
 ];for(const[id,f]of assertions)ok("complete.local."+id,states.every(f),{states:states.length});
 for(const k of["f","a","e","d","u","r","q"])ok("free.next.reflected."+k,new Set(states.map(x=>x[k].bn)).size===2);
 const findings=[
 "The earlier full38 high-value endpoint and its entire audit prefix remain literal.",
 "The additive full38 eight-value endpoint has the identical first37 explicit callers.",
 "F_previous15/current8 force current lower1,next lower0,current reflected0; no reflected-after value is fixed.",
 "Three actual growing identities give A14,E13,D10 at the current column.",
 "The literal downstream proof gives SAME S_previous3 through the same D/U/R/Q maps.",
 "All twelve public fields are checked over the complete new local scalar system.",
 "The complete output-domain audit explicitly applies all38 arguments.",
 "No old17/18 or9-case local calculation, old census, supplier suite or native execution was replayed.",
 "Local states are necessary carry assignments only; no finite symmetric realization or actual196 occurrence is claimed.",
 "Independent review and native validation remain pending."
 ];
 return{schema:"p196-fifteen-eight-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",metrics:{checks:checks.length,findings:findings.length,newArity:38,retainedArity:38,localStates:states.length},
 source:O.source.pin,audit:O.audit.pin,checks,findings,
 local:{wholeStateDigest:pin(JSON.stringify(states)),digestOnly:true,projections:[...new Set(states.map(x=>JSON.stringify([x.f.cur,x.a.cur,x.e.cur,x.d.cur,x.u.cur,x.r.cur,x.s])))].map(JSON.parse)},
 qualification:"Source/API and finite local DATA only; no source-level claim of native acceptance."};
}