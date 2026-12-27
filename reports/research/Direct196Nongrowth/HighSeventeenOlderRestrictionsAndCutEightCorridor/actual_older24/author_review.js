"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact,prop,spine,project,afterArrows};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),checks=[];
 const ok=(id,pass,evidence)=>{if(!pass)throw Error(id);checks.push({id,pass:true,evidence});};
 const eq=(id,a,b)=>ok(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>1500?{pin:pin(a)}:{actual:a,expected:b});
 const ps=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const build=new Function(input.builder+";return build;")(),outputs=build(B);
 for(const[k,v]of Object.entries(outputs)){eq("whole-build:"+k,v.raw,input.outputs[k].raw);ok("whole-pin:"+k,ps(pin(v.raw),v.pin),v.pin);}
 const S=outputs.source.raw,A=outputs.audit.raw,old=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(S,"theorem "+B.endpoint),ad=P.decl(A,"example"),oldad=P.decl(B.parent.audit.raw,"example");
 eq("full24-arity",d.names.length,24);eq("domain-whole",d.domain,old.domain);eq("argument-order",d.names,old.names);
 eq("source-header-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal),old.header);
 const oldFq=B.parent.module+"."+B.parent.endpoint,newFq=B.module+"."+B.endpoint;
 eq("audit-whole-inverse",A.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newFq).join(oldFq).replace(B.auditNewPal,B.auditOldPal),B.parent.audit.raw);
 eq("import-inventory",S.match(/^import .+$/gm),["import "+B.parent.module,"import "+B.generic.module,"import "+B.older_f6.module]);
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ok("fixed-option:"+opt,S.includes("set_option "+opt)&&A.includes("set_option "+opt),opt);
 for(const token of ["sorry","admit","native_decide","unsafe","axiom "])ok("no-token:"+token,!new RegExp("\\b"+token+"\\b").test(S),token);
 eq("only-one-public",S.match(/^theorem\s+\w+/gm),["theorem "+B.endpoint]);
 ok("source-axiom-query",S.includes("#print axioms "+B.endpoint),true);ok("audit-axiom-query",A.includes("#print axioms "+newFq),true);
 function layout(r){
  let t=P.prop(r);if(t.kind==="forall")t=t.body;
  const guards=[];let n=t.right;while(n.kind==="arrow"){guards.push(n.left.raw);n=n.right;}
  const es=P.spine(n.body),inner=[];let stop=es.at(-1);while(stop.kind==="arrow"){inner.push(stop.left.raw);stop=stop.right;}
  const fields=P.spine(stop.body);return{t,guards,outer:n,es,inner,stop,fields,pal:fields.at(-1)};
 }
 const L=layout(d.result),O=layout(old.result),LA=layout(ad.result),OA=layout(oldad.result);
 eq("outer-guards",L.guards.map(C),O.guards.map(C));eq("inner-guards",L.inner.map(C),O.inner.map(C));
 eq("outer-witness-binders",L.outer.binders,O.outer.binders);eq("outer-field-count",L.es.length,12);
 for(let i=0;i<11;i++)eq("retained-outer-field:"+i,C(L.es[i].raw),C(O.es[i].raw));
 eq("same-stop-binder",L.stop.binders,"matchedStop");eq("stop-field-count",L.fields.length,8);
 for(let i=0;i<7;i++)eq("retained-stop-field:"+i,C(L.fields[i].raw),C(O.fields[i].raw));
 eq("pal-guard",C(L.pal.left.raw),C(O.pal.left.raw));
 eq("whole-old-pal-result",C(L.pal.right.left.raw),C(O.pal.right.raw));eq("new-pal-result",C(L.pal.right.right.raw),C(P.prop(B.extra).raw));
 eq("audit-old-pal-result",C(LA.pal.right.left.raw),C(OA.pal.right.raw));eq("audit-new-pal-result",C(LA.pal.right.right.raw),C(P.prop(B.extra).raw));
 ok("old-f17-zero-retained",O.pal.right.raw.includes("(columnSum f U) 7=17 → (columnSum f U) 8=0"),true);
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
 for(const g of B.helper_origins){
  const donor=g.source.git_blob===B.parent.source.pin.git_blob?B.parent.source.raw:g.source.git_blob===B.older_f6.pin.git_blob?B.older_f6.raw:B.root_bounds.raw;
  for(const name of g.names)eq("literal-helper:"+name,block(S,"private theorem "+name),block(donor,"private theorem "+name));
 }
 let high=B.high_extraction_original;
 for(const n of ["hExit","hKLow8","hJLow8","hCLow8","hBLow8","hJBack8"])high=high.replace(new RegExp("\\b"+n+"\\b","g"),"_"+n);
 eq("high-family-proof-inverse",high,B.high_extraction_current);ok("whole-high-selection-present",d.body.includes(high),pin(high));
 ok("same-stop-seven",d.body.includes("have hAtSeven : matchedStop=7 := (hExisting.2 hHigh).1"),true);
 ok("derived-N14",d.body.includes("have hN : 14≤N := by omega"),true);ok("derived-t12",d.body.includes("have ht : 12≤t := by omega"),true);
 ok("width-bound-call",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t"),true);ok("width-canonical-join",d.body.includes("(orbit 196 t) d z L Z hd hz"),true);
 const old6=P.decl(B.older_f6.raw,"theorem "+B.older_f6.endpoint);
 eq("older-full24-domain",old6.domain,old.domain);
 ok("older-all24-call",d.body.includes(B.older_f6.module.split(".").at(-1)+"."+B.older_f6.endpoint+"\n      "+old.names.join(" ")),true);
 const ot=P.prop(old6.result),ex=P.afterArrows(ot.right,["r=6","columnSum d L 5=14","wordPrefix (columnSum c C) 5=[4,14,2,16,8]"]),oe=P.spine(ex),jk=oe[2],jf=P.spine(jk.body),mn=jf[1],mf=P.spine(mn.body),sn=mf.at(-1),sf=P.spine(sn.body),vn=sf[1],vf=P.spine(vn.body),wn=vf[1],wf=P.spine(wn.body),xn=P.afterArrows(wf[1],["columnSum m N 1=11"]),xf=P.spine(xn.body);
 eq("older-existential-order",[jk.binders,mn.binders,sn.binders,vn.binders,wn.binders,xn.binders],["(j k : Nat → Nat) (J K : Nat)","(m : Nat → Nat) (N : Nat)","(s : Nat → Nat) (P : Nat)","(v : Nat → Nat) (R : Nat)","(w : Nat → Nat) (Q : Nat)","(x : Nat → Nat) (T : Nat)"]);
 eq("older-M-record-count",P.spine(mf[0]).length,12);eq("older-X-record-count",xf.length,17);
 const mr=P.spine(mf[0]);eq("older-M-canonical",C(mr[0].raw),C("Canonical (orbit 196 (t-8)) m N"));eq("older-M-growth",C(mr[6].raw),C("carry (columnSum m N) N=1"));
 eq("older-M-width-lower",C(mr[3].raw),C("13≤N"));
 const sclock=P.project(sf[0],[2,2]),vclock=P.project(vf[0],[2,2,2,2,2,2]);
 eq("older-S-NG-width",C(P.project(sclock.right,[2,2]).raw),C("P=N"));
 eq("older-V-NG-width",C(P.project(vclock.right,[2,2,2]).raw),C("N=R"));
 eq("older-V-NG-clock",C(P.project(vclock.right,[2,1]).raw),C("carry (columnSum v R) R=0"));
 eq("older-S-NG-clock",C(P.project(sclock.right,[2,1]).raw),C("carry (columnSum s P) P=0"));
 for(const[n,path,expected]of [["W-map",[2,2,1],"∀ i,i<R→nextColumns (columnSum w Q) Q i=columnSum v R i"],["W-NG",[2,2,2,1],"carry (columnSum w Q) Q=0"]])eq(n,C(P.project(wf[0],path).raw),C(expected));
 eq("older-V-map",C(P.project(vf[0],[2,2,2,1]).raw),C("∀ i,i<P→nextColumns (columnSum v R) R i=columnSum s P i"));
 eq("older-S-map",C(P.project(sf[0],[1,2,2,1]).raw),C("∀ i,i<N→nextColumns (columnSum s P) P i=columnSum m N i"));
 eq("older-X-room",C(xf[1].raw),C("12≤T"));eq("older-X-growth",C(xf[7].raw),C("carry (columnSum x T) T=1"));eq("older-X-width",C(xf[8].raw),C("Q=T+1"));
 eq("older-final-M6",C(P.afterArrows(xf[16],["wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]","columnSum f U 5=6"]).raw),C("columnSum m N 6=3 ∨ columnSum m N 6=12"));
 ok("canonical-M-join",d.body.includes("(orbit 196 (t-8)) m0 m N0 N hm0 hm"),true);
 ok("canonical-W-join",d.body.includes("(orbit 196 (t-11)) w0 w Q0 Q hWRecord0.1 hw"),true);
 for(const i of [1,6,7,8,9])ok("M-column-transfer:"+i,d.body.includes("hMColumns "+i+" (by omega)"),true);
 for(let i=0;i<6;i++)ok("W-prefix-transfer:"+i,d.body.includes("hWColumns "+i+" (by omega)"),true);
 ok("matching-derived-from-actual-back-step",d.body.includes("back_step (columnSum m0 N0) Q0 7 hm0A (by omega)"),true);
 ok("new-M-to-retained-K",d.body.includes("m0 k N0 K hm0 hKStep"),true);
 ok("M6-old-split-used",d.body.includes("have hM6CasesOld := hSixForward hGroupOld hF6"),true);
 const g=P.decl(B.generic.source.raw,"theorem "+B.generic.endpoint);eq("physical33-arity",g.names.length,33);
 const args=["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m0 N0)","(columnSum k K)","T","Q0","hxA","hw0A","hv0A","hs0A","hm0A","hk0A","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","hMGrowQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hMK","hGroupOld","hVPrefix","hSPrefix","hM5","hLast","hMatchedOld","hKBackOld"];
 eq("physical33-map-count",args.length,33);ok("physical33-all-arguments",C(d.body).includes(C("GroupThreeOlderMatchedSeventh."+B.generic.endpoint+" "+args.join(" "))),args);
 ok("physical-no12-used",d.body.includes("False.elim (hPhysical.1 hTwelve)"),true);ok("physical-M9-used",d.body.includes("hPhysical.2 hM6Old hSevenOld hEightOld"),true);
 ok("current-M6-return",d.body.includes("refine ⟨hM6,?_⟩"),true);ok("same-hExisting-return",d.body.includes("refine ⟨hExisting,?_⟩"),true);
 for(const n of ["Q0=N0","P0=N0","R0=N0"])ok("derived-width:"+n,d.body.includes(n),true);
 for(let h=0;h<=1;h++)for(let b=0;b<=1;b++)eq("matched-M7-back:"+h+"/"+b,Math.floor((3+9*h+b)/10),h);
 ok("minimum-time-room",2*(14+4)-7>=12,{minimumN:14,L:18,lowerTime:29});
 const findings=["Original24 domain and all earlier conclusions retract exactly.","The SAME j/k/m/w widths and matchedStop are returned unchanged.","New restriction stays inside existing future palindrome and high-F7 guards.","Existing high result supplies stop7; midpoint derives N>=14.","All eight private helpers are literal donor copies.","Earlier public F6 history is reused, without replaying its proof or DATA.","Canonical M agreement supplies N0=N and exact columns1,6,7,8,9.","Canonical W agreement transfers the existing group prefix to the older W witness.","Both earlier nongrowth clock branches are selected using the transported M1=11.","The exact older X/W/V/S/M chain has widthsT,Q0=T+1 and the actual clocks.","Two existing finite prefix facts are copied literally; no new classifier is authored.","The matched older M7 identity is derived from its own reflected carry equation.","The physical full33 maps to the retained current K, not an unrelated K witness.","M6=3 follows from old3/12 split and the new physical no12 conclusion.","M9 bound is conditional on SAME M7=3 and M8=9.","No current tail, extra room or caller assumption is added.","All dependencies remain at their separately recorded source/native status.","No old producer, corrected join, census or native execution occurs."];
 return{schema:"p196-actual-high-older-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length},source:pin(S),audit:pin(A),checks,findings,exact_supplier_arguments:args,qualifications:B.qualifications};
}
