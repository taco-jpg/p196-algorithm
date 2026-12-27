"use strict";
function review(I){
 const B=I.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact,prop,spine,project,afterArrows};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),checks=[];
 const ok=(id,pass,evidence)=>{if(!pass)throw Error(id);checks.push({id,pass:true,evidence:evidence===undefined?null:evidence});};
 const eq=(id,a,b)=>ok(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>1000?{pin:pin(a)}:{actual:a,expected:b});
 const ps=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const outputs=new Function(I.builder)()(B);
 for(const[k,v]of Object.entries(outputs)){eq("whole-build:"+k,v.raw,I.outputs[k].raw);ok("whole-pin:"+k,ps(pin(v.raw),v.pin),v.pin);}
 const S=outputs.source.raw,A=outputs.audit.raw,old=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(S,"theorem "+B.endpoint),ad=P.decl(A,"example"),oldad=P.decl(B.parent.audit.raw,"example");
 eq("full24-arity",d.names.length,24);eq("domain-whole",d.domain,old.domain);eq("argument-order",d.names,old.names);
 eq("source-header-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal),old.header);
 const oldFq=B.parent.module+"."+B.parent.endpoint,newFq=B.module+"."+B.endpoint;
 eq("audit-whole-inverse",A.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newFq).join(oldFq).replace(B.auditNewPal,B.auditOldPal),B.parent.audit.raw);
 eq("import-inventory",S.match(/^import .+$/gm),["import "+B.parent.module,"import "+B.forward.module,"import "+B.small.module]);
 for(const opt of["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ok("fixed-option:"+opt,S.includes("set_option "+opt)&&A.includes("set_option "+opt));
 for(const token of["sorry","admit","native_decide","unsafe","by_contra"])ok("no-bypass:"+token,!new RegExp("\\b"+token+"\\b").test(S));
 ok("no-double-by",!/:=\s*by\s+by\b/.test(S));
 eq("only-one-public",S.match(/^theorem\s+\w+/gm),["theorem "+B.endpoint]);
 ok("source-axiom-query",S.includes("#print axioms "+B.endpoint));ok("audit-axiom-query",A.includes("#print axioms "+newFq));
 eq("complete-audit-intro-and-call",C(ad.body),C("by intro "+d.names.join(" ")+" exact "+newFq+" "+d.names.join(" ")));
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
 for(const g of B.helper_origins)for(const name of g.names)eq("literal-retained-helper:"+name,block(S,"private theorem "+name),block(B.parent.source.raw,"private theorem "+name));
 ok("same-stop-seven",d.body.includes("have hAtSeven : matchedStop=7 := (hExisting.1.2 hHigh).1"));
 ok("retained-old-high-result",d.body.includes("have hOlder := hExisting.2 hHigh"));
 ok("derived-high-from-seventeen",d.body.includes("have hHigh : 14≤columnSum f U 7 := by omega"));
 ok("derived-N14",d.body.includes("have hN : 14≤N := by omega"));
 ok("derived-t12",d.body.includes("have ht : 12≤t := by omega"));
 ok("width-bound-call",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t"));
 ok("width-canonical-join",d.body.includes("(orbit 196 t) d z L Z hd hz"));
 ok("whole-canonical-frame",d.body.includes(B.fragments.canonicalFrame));
 ok("literal-canonical-frame-origin",I.previous_high.raw.includes(B.fragments.canonicalFrame.replace("have ht : 12≤t","have ht : 8≤t")));
 ok("whole-high-family-phase",d.body.includes(B.fragments.currentHighSelection));
 ok("literal-high-family-phase-origin",I.previous_high.raw.includes(B.fragments.currentHighSelection.trim()));
 const old6=P.decl(B.older_f6.raw,"theorem "+B.older_f6.endpoint);
 eq("older-full24-domain",old6.domain,old.domain);
 ok("older-all24-call",C(d.body).includes(C(B.older_f6.module.split(".").at(-1)+"."+B.older_f6.endpoint+" "+old.names.join(" "))),true);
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

 const calls=[
  [B.forward.source.raw,"high_seventeen_zero_following_profiles",28,"HighSeventeenZeroFollowingProfiles",
   ["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","hMKBelow","hKJ","hJC","hCB","hBF","⟨hKLow8,hJLow8,hCLow8,hBLow8⟩","⟨hKBack8,hJBack8⟩","hMatched","hExit","hSeventeen"]],
  [B.older_profiles.source.raw,"older_matched_seventh_profiles",27,"GroupThreeOlderMatchedSeventh",
   ["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m0 N0)","T","Q0","hxA","hw0A","hv0A","hs0A","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","hGroupOld","hVPrefix","hSPrefix","hM5","hLast","hMSevenOld"]],
  [B.small.source.raw,"older_small_matched_eighth_restrictions",25,"OlderSmallMatchedEighth",
   ["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m0 N0)","T","Q0","hxA","hw0A","hv0A","hs0A","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSM","⟨hWLow8,hVLow8,hSLow8⟩","⟨hWBack8,hVBack8,hSBack8⟩","hX7","hXLow8"]],
  [B.small.source.raw,"nongrowing_zero_low_one_back_output_bound",10,"OlderSmallMatchedEighth",
   ["(columnSum s0 P0)","(columnSum m0 N0)","Q0","8","hs0A","hSZeroQ","(hSM 8 (by omega))","(by omega)","hSLow8","hSBack8"]]
 ];
 for(const[src,name,n,ns,args]of calls){const z=P.decl(src,"theorem "+name);eq("supplier-arity:"+name,z.names.length,n);eq("actual-map-count:"+name,args.length,n);ok("exact-whole-application:"+name,C(d.body).includes(C(ns+"."+name+" "+args.join(" "))),args);}
 const fw=P.prop(P.decl(B.forward.source.raw,"theorem high_seventeen_zero_following_profiles").result);
 const nine=P.spine(fw.right.left),twelve=P.spine(fw.right.right.left),thirteen=P.spine(fw.right.right.right);
 eq("forward-three-arm-field-counts",[nine.length,twelve.length,thirteen.length],[13,12,12]);
 const subst=s=>s.replace(/\b([mkjcbf])\b/g,(_,r)=>"(columnSum "+r+" "+({m:"N",k:"K",j:"J",c:"C",b:"B",f:"U"}[r])+")");
 const appC=s=>C(s.replace(/\(columnSum (\w+) (\w+)\)/g,"columnSum $1 $2"));
 const added=P.prop(B.extra),addFields=P.spine(added.right);
 eq("new-equality-guard",C(added.left.raw),C("columnSum f U 7=17"));
 eq("new-field-count",addFields.length,14);
 eq("new-F8zero",appC(addFields[0].raw),appC(subst(fw.left.raw)));
 for(let i=0;i<13;i++)eq("retained-nine-arm-field:"+i,appC(addFields[i+1].raw),appC(subst(nine[i].raw)));
 const prof=P.prop(P.decl(B.older_profiles.source.raw,"theorem older_matched_seventh_profiles").result);
 const first=P.spine(prof.left.right),ports=first.at(-1),small=P.spine(ports.left),large=P.spine(ports.right);
 eq("older-M6-three-profile-count",first.length,5);eq("both-old-M7-arm-counts",[small.length,large.length],[12,12]);
 for(const[i,want]of[[0,"m 7=3"],[4,"carry w 8=0"],[5,"carry v 8=1"],[6,"carry s 8=0"],[7,"backCarry w Q 8=0"],[8,"backCarry v Q 8=1"],[9,"backCarry s Q 8=0"],[10,"x 7=2+9*backCarry x P 7"],[11,"carry x 8=backCarry x P 7"]])eq("small-profile-port:"+i,C(small[i].raw),C(want));
 for(const[i,want]of[[0,"m 7=12"],[6,"carry s 8=0"],[9,"backCarry s Q 8=1"]])eq("large-profile-port:"+i,C(large[i].raw),C(want));
 eq("forward-twelve-M8",C(twelve[4].raw),C("m 8=9∨m 8=18"));
 eq("forward-twelve-M9",C(twelve[8].raw),C("m 9=0∨m 9=9"));
 eq("forward-twelve-small-correlation",C(twelve[9].raw),C("m 8=9→m 7=3∧m 9=0"));
 for(const[i,want]of[[4,"m 7=3"],[5,"m 8=9"],[6,"m 9=18"]])eq("forward-thirteen-join:"+i,C(thirteen[i].raw),C(want));
 ok("oldM6-from-same-current-result",d.body.includes("(hMColumns 6 (by omega)).trans hOlder.1"));
 ok("small-M8nine-elimination",d.body.includes("exact hRestriction.1 hNineOld"));
 ok("small-M8eighteen-next",d.body.includes("hRestriction.2 hEighteenOld"));
 ok("large-M8nine-M7-conflict",d.body.includes("have hM7Three := (hM8Nine hNineM).1"));
 ok("thirteen-retained-bound",d.body.includes("have hM9Bound := hOlder.2 hM7 hM8"));
 ok("whole-parent-return",d.body.includes("refine ⟨hExisting,?_⟩"));
 ok("complete-nine-arm-return",d.body.includes("· exact hNine"));
 eq("no-new-actual-exists-call",(d.body.match(/canonical_exists/g)||[]).length,0);
 for(const[r,t,w]of[["m","t-8","N"],["k","t-7","K"],["j","t-6","J"],["c","t-5","C"],["b","t-4","B"]])
  ok("actual-canonical-source:"+r,d.body.includes("(orbit 196 ("+t+")) "+r+" "+w));
 for(const[id,t,rows]of[["MK","t-8","m k N K"],["KJ","t-7","k j K J"],["JC","t-6","j c J C"],["CB","t-5","c b C B"],["BF","t-4","b f B U"]])
  ok("exact-canonical-map:"+id,C(d.body).includes(C('same_canonical_next_columns (orbit 196 ('+t+')) '+rows)));
 for(const n of["Q0=N0","P0=N0","R0=N0"])ok("derived-old-width:"+n,d.body.includes(n));
 for(const m8 of[9,18])for(const m9 of[0,9])eq("small-join-no-model:"+m8+"/"+m9,(m8!==9&&(m8!==18||m9===18)),false);
 for(const m8 of[9,18])eq("large-join-no-model:"+m8,(m8<=17&&(m8!==9||12===3)),false);
 ok("thirteen-join-conflict",!(18<=17));
 const findings=["Whole954a full24 domain, result and literal audit retract exactly.","Same j/k/m/w widths and matchedStop are retained; no new canonical witness is selected.","New implication is conclusion-side under the existing future palindrome, M1/Wgroup/F5 guards.","F7=17 supplies the high condition internally; retained high result supplies stop7.","The old M6=3 and conditional M9 bound are reused directly.","All private helpers remain literal retained declarations.","Current M/K/J/C/B/F maps and clocks come from the same canonical times, not a substituted row.","The exact full28 application preserves the full three-arm result before case analysis.","All thirteen ninth-frame fields in the surviving nine arm remain literal.","Earlier F6 history is reused only to expose SAME older X/W/V/S, aligning M and W by canonical equality.","The corrected full27 older profiles supply every low/back/X matched premise of full25.","For old M7=3, full25 excludesM8=9 and forcesM9=18 fromM8=18, against forward0/9.","For old M7=12, full10 givesM8<=17, while forwardM8=9 forcescurrentM7=3.","The K8=13 branch contradicts retained M9<=17 with exactM9=18.","Both M8=6/15 and all existing unrelated branches remain available.","No scalar table, old producer, finite-history search, host, native or ref action is performed.","Sources and audits remain uncompiled; peer and native statuses are separate."];
 return{schema:"p196-actual-seventeen-nine-following-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length},source:pin(S),audit:pin(A),checker_history:{earlier_checker:"430c819ecbfe868f8721cdc09bb94b2c9333a801",failure:"retained-nine-arm-field:5 assertion compared grouped columnSum function applications incorrectly",change:"Normalize only parenthesized columnSum applications in result-field comparison",source_changed:false},checks,findings,supplier_arguments:calls.map(([,name,n,,args])=>({name,arity:n,args})),qualifications:B.qualifications};
}
return review;