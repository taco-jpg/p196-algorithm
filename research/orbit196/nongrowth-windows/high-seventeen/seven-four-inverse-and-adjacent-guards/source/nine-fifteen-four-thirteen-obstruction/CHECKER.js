function checkFourThirteen(A){
 const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact,prop,spine};")(),checks=[];
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 function ok(id,x,detail){if(!x)throw Error("FAILED "+id);checks.push({id,pass:true,...(detail===undefined?{}:{detail})});}
 function exact(x,id){const p=pin(x.raw);ok(id,["git_blob","bytes","sha256"].every(k=>p[k]===x.pin[k]));}
 for(const[k,v]of Object.entries(O))exact(v,"output."+k);
 exact(I.parent.source,"parent.source");exact(I.parent.audit,"parent.audit");exact(I.foundation,"Foundation");
 const delta=JSON.parse(O.delta.raw),end="\nend "+I.module+"\n";
 ok("whole.source.inverse",O.source.raw.replace(delta.sourceInsertion+end,end)===I.parent.source.raw);
 ok("whole.audit.prefix",O.audit.raw===I.parent.audit.raw+delta.auditAppend);
 for(const name of["fifteen_high_forces_preceding_three","fifteen_eight_forces_preceding_three"]){const a=P.decl(I.parent.source.raw,"theorem "+name),b=P.decl(O.source.raw,"theorem "+name);ok(name+".whole.header",a.header===b.header);ok(name+".whole.proof",a.body===b.body);}
 const old=P.decl(I.parent.source.raw,"theorem fifteen_eight_forces_preceding_three"),d=P.decl(O.source.raw,"theorem "+I.endpoint),a=P.decl(O.audit.raw,"example",I.parent.audit.raw.length);
 ok("new38",d.names.length===38);
 ok("first37.same",JSON.stringify(d.groups.slice(0,-1))===JSON.stringify(old.groups.slice(0,-1)));
 ok("four.thirteen.last.caller",P.compact(d.groups.at(-1).type)==="fi=4∨fi=13");
 ok("new.declaration.exact",d.header+" := "+d.body===I.newDeclaration);
 ok("new.audit.full.domain",P.compact(d.domain)===P.compact(a.domain));
 ok("new.audit.full.conclusion",P.compact(d.result)===P.compact(a.result));
 ok("new.audit.full.application",P.compact(a.body)==="byexact@"+I.module+"."+I.endpoint+d.names.join(""));
 ok("three.publics",(O.source.raw.match(/^theorem /gm)||[]).length===3);
 ok("no.new.private.proof",(O.source.raw.match(/^private theorem /gm)||[]).length===(I.parent.source.raw.match(/^private theorem /gm)||[]).length);
 ok("no.sorry.native.or.suppression",!/\b(sorry|admit|axiom|native_decide|by_contra)\b|set_option linter/.test(O.source.raw));
 for(const name of["hFA","hAE","hED","hDU","hUR","hDUP","hURP","hRQP","hQSP"])ok("same.map."+name,d.names.includes(name)&&new RegExp("rw \\[([^\\]]*,)?"+name+"(,|\\])").test(d.body));
 ok("all.pred.index.identities",["i-1+1=i","i-1-1=i-2","i-2+1=i-1"].every(s=>d.body.includes(s)));
 ok("full17.result.fields",P.spine(P.prop(d.result)).length===17);
 ok("S.reflect.affine.retained",d.result.includes("s (i-1)=10+backCarry q (L+3) (i-1)"));
 ok("D.reflect.affine.retained",d.result.includes("d i=5+backCarry e (L+2) i"));
 ok("both.F.wraps.retained",d.result.includes("f i=4 ∧ carry f (i+1)=0 ∧ backCarry f L i=0")&&d.result.includes("f i=13 ∧ carry f (i+1)=1 ∧ backCarry f L i=1"));
 ok("no.S.small.or.guard.caller",!d.domain.includes("DoubleLowGuard")&&!d.domain.includes("s (i-1)≤"));
 function cells(prev,cur,fixed){
  const out=[];if(prev<0||prev>18||cur<0||cur>18)return out;
  for(const lp of fixed===undefined?[0,1]:[fixed])for(const bn of[0,1]){
   const l=Math.floor((prev+lp)/10),ln=Math.floor((cur+l)/10),b=Math.floor((cur+bn)/10),bp=Math.floor((prev+b)/10);
   if([l,ln,b,bp].every(x=>x===0||x===1))out.push({prev,cur,lp,l,ln,bp,b,bn});
  }return out;
 }
 const g=c=>(c.cur+c.l)%10+c.prev+c.b-10*c.bp,ng=c=>(c.cur+c.l)%10+(c.cur+c.bn)%10,ngp=c=>(c.prev+c.lp)%10+(c.prev+c.b)%10;
 const states=[];
 for(const value of[4,13])for(const f of cells(15,value))for(const a of cells(8,g(f)))for(const e of cells(15,g(a)))for(const d of cells(8,g(e),0))for(const u of cells(ngp(d),ng(d),1))for(const r of cells(ngp(u),ng(u),1))for(const q of cells(1,ngp(r)))states.push({f,a,e,d,u,r,q,s:g(q)});
 ok("nonempty.local",states.length>0,states.length);
 const assertions=[
 ["Saffine",x=>x.s===10+x.q.b],["S10or11",x=>x.s===10||x.s===11],["A10",x=>x.a.cur===10],["E9",x=>x.e.cur===9],
 ["Daffine",x=>x.d.cur===5+x.e.b],["D5or6",x=>x.d.cur===5||x.d.cur===6],["Ulower",x=>x.u.cur>=10],["Uupper",x=>x.u.cur<=13],["Rupper",x=>x.r.cur<=8],
 ["Dback0",x=>x.d.b===0],["Uback1",x=>x.u.b===1],["Rback0",x=>x.r.b===0],["Uprev16",x=>x.u.prev===16],["Rprev14",x=>x.r.prev===14],["Qprev9",x=>x.q.cur===9],["Qlow0",x=>x.q.ln===0],
 ["Fphases",x=>(x.f.cur===4&&x.f.ln===0&&x.f.b===0)||(x.f.cur===13&&x.f.ln===1&&x.f.b===1)],
 ["Fprevious",x=>x.f.l===1&&x.f.bp===1],
 ["Aports",x=>x.a.l===0&&x.a.ln===1&&x.a.bp===0&&x.a.b===1],
 ["Eports",x=>x.e.l===1&&x.e.ln===1&&x.e.bp===1],
 ["Dports",x=>x.d.l===0&&x.d.ln===0&&x.d.bp===0],
 ["Uports",x=>x.u.l===1&&x.u.ln===1&&x.u.bp===1],
 ["Rprevious",x=>x.r.l===1&&x.r.bp===1],
 ["Qprevious",x=>x.q.l===0&&x.q.bp===0]
 ];for(const[id,f]of assertions)ok("complete.local."+id,states.every(f),{states:states.length});
 for(const value of[4,13])ok("both.caller.values."+value,states.some(x=>x.f.cur===value),states.filter(x=>x.f.cur===value).length);
 for(const value of[5,6])ok("both.current.D."+value,states.some(x=>x.d.cur===value));
 for(const value of[10,11])ok("both.S.values."+value,states.some(x=>x.s===value));
 for(const k of["f","a","e","d","u","r","q"])ok("free.next.reflected."+k,new Set(states.map(x=>x[k].bn)).size===2);
 const findings=[
 "Both earlier full38 endpoints and their complete audit prefix remain byte-identical.",
 "The additive full38 uses the same first37 actual-row premises; only the final coefficient choice is four or thirteen.",
 "Both F carry phases are retained, with no reflected-after bit fixed.",
 "Actual growing equations force A_i10/E_i9 and D_i=5+backE_i in five/six.",
 "Current nongrowing equations give U_i in10..13/R_i<=8 and reflected D/U/R=010.",
 "The preceding nongrowing equations give U_(i-1)16/R_(i-1)14/Q_(i-1)9.",
 "The actual Q growth equation gives S_(i-1)=10+backQ_(i-1), retaining both ten/eleven.",
 "All seventeen result fields and intermediate carry ports pass the complete new local scalar calculation.",
 "The theorem itself has no preceding-small-S or palindrome guard assumption; an actual contradiction would use the separately retained S14<=4.",
 "No previous8/9/17/18 calculation, old graph, census, supplier suite, host or native execution was replayed.",
 "The local states are a necessary carry overapproximation only, not symmetric finite realizations or actual196 occurrences.",
 "Independent613+24 for the retained ba717 parent is recorded separately; the new38 remains author-only/source-only."
 ];
 return{schema:"p196-fifteen-four-thirteen-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",metrics:{checks:checks.length,findings:findings.length,newArity:38,retainedArities:[38,38],localStates:states.length},
 source:O.source.pin,audit:O.audit.pin,checks,findings,prior_review:A.prior_review,
 local:{wholeStateDigest:pin(JSON.stringify(states)),digestOnly:true,projections:[...new Set(states.map(x=>JSON.stringify([x.f.cur,x.a.cur,x.e.cur,x.d.cur,x.u.cur,x.r.cur,x.s])))].map(JSON.parse)},
 qualification:"Source/API and new finite local DATA only; no native or original24 acceptance claim."};
}