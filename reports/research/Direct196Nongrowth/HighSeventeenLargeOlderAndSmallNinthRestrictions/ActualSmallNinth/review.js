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
 eq("import-inventory",S.match(/^import .+$/gm),["import "+B.parent.module,"import "+B.actual7.module,"import "+B.ports.module]);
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
 for(const n of B.helper_names)eq("literal-canonical-helper:"+n,block(S,"private theorem "+n),block(B.parent.source.raw,"private theorem "+n));
 ok("same-matchedStop8-guard",d.body.includes("intro hAtEight hF8Ten"));
 ok("derived-N16",d.body.includes("have hN : 16≤N := by omega"));
 ok("derived-t8",d.body.includes("have ht : 8≤t := by omega"));
 ok("canonical-width-join",d.body.includes("(orbit 196 t) d z L Z hd hz"));
 ok("whole-canonical-frame-retained",d.body.includes(B.canonical_frame));
 ok("canonical-frame-donor-literal",B.dependencies.canonical_frame_donor.raw.includes(B.canonical_frame));
 const eight=P.project(O.pal.right,B.eight_projection);
 eq("same-retained-eight-guard",C(eight.left.raw),C("matchedStop=8"));
 const efields=P.spine(eight.right);
 eq("eight-result-fields",efields.length,4);
 const inlet=P.spine(efields[0]),ten=efields[3];
 eq("eight-inlet-fields",inlet.length,11);
 eq("same-F8-ten-guard",C(ten.left.raw),C("(columnSum f U) 8=10"));
 const tf=P.spine(ten.right);
 eq("ten-result-fields",tf.length,7);
 eq("same-K9five",C(tf[0].raw),C("(columnSum k K) 9=5"));
 eq("same-M9matched",C(tf[2].raw),C("(columnSum m N) 9=5+9*backCarry (columnSum m N) N 9"));
 eq("same-F8exact",C(inlet[4].raw),C("(columnSum f U) 8=10+2*backCarry (columnSum c C) (N+1) 9+backCarry (columnSum b B) (N+1) 9"));
 for(const[i,v]of[[5,"carry (columnSum k K) 9=0"],[6,"carry (columnSum j J) 9=1"],[7,"carry (columnSum c C) 9=0"],[8,"carry (columnSum b B) 9=1"],[9,"backCarry (columnSum k K) (N+1) 9=0"],[10,"backCarry (columnSum j J) (N+1) 9=1"]])eq("retained-nine-port:"+i,C(inlet[i].raw),C(v));
 ok("exact-eight-projection-in-proof",d.body.includes("have hEight := hExisting."+B.eight_projection.join(".")+" hAtEight"));
 let portFragment=B.fragment.raw.slice(B.fragment.raw.indexOf("  have hEight :="),B.fragment.raw.indexOf("  have hSmall :="));
 portFragment=portFragment.replace("hExisting.1.1.1.2.2.2.2","hExisting."+B.eight_projection.join(".")).replace("hOldTight,hOldRemaining,","_hOldTight,_hOldRemaining,");
 eq("saved-port-fragment-exact-adaptation",portFragment,B.ports_fragment);
 ok("full-port-fragment-present",d.body.includes(B.ports_fragment));
 const pt=P.decl(B.ports.source.raw,"theorem "+B.ports.endpoint),act=P.decl(B.actual7.source.raw,"theorem "+B.actual7.endpoint);
 eq("ports-full31-arity",pt.names.length,31);eq("actual-full7-arity",act.names.length,7);
 const args31=["(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)","N","9","hmA","hkA","hjA","hcA","hbA","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 10 (by omega))","hKJ","hJC","hCB","(hBF 9 (by omega))","hLow9","hBack9","hKFive","hMatched","(hBF 10 (by omega))","(by omega)","hMK"];
 eq("ports-argument-map-size",args31.length,31);
 ok("ports-complete-exact-call",C(d.body).includes(C("GroupThreeCutEightMatchedFollowing."+B.ports.endpoint+" "+args31.join(" "))),args31);
 const args7=["t","U","f","(by omega)","hf","(by omega)","hPrefixEight"];
 ok("actual7-complete-exact-call",C(d.body).includes(C("GroupThreeCutEightActualSmallNinthObstruction."+B.actual7.endpoint+" "+args7.join(" "))),args7);
 const aft=P.prop(act.result),eightGuard=P.project(aft,[1,2]),sevenGuard=aft.right;
 eq("actual8-same-pal-guard",C(eightGuard.left.raw),C("Palindrome (orbit 196 (t+7))"));
 eq("actual8-following-conclusion",C(P.afterArrows(eightGuard,["Palindrome (orbit 196 (t+7))","columnSum f W 8=10","columnSum f W 9=8"]).raw),C("columnSum f W 10≠9"));
 eq("actual7-following-conclusion",C(P.afterArrows(sevenGuard,["Palindrome (orbit 196 (t+7))","columnSum f W 8=10","columnSum f W 9=7","columnSum f W 10≤3"]).raw),C("columnSum f W 10=0"));
 const p=P.prop(pt.result),pg8=P.project(p,[2,2,2]),pg7=P.project(p,[2,2,1]);
 eq("ports-eight-guard",C(pg8.left.raw),C("f i=8"));
 eq("ports-eight-Fnext",C(P.project(pg8.right,[2,2,1]).raw),C("f (i+1)=9"));
 eq("ports-seven-guard",C(pg7.left.raw),C("f i=7"));
 eq("ports-seven-large-Fnext",C(P.project(pg7.right.left,[2,2,1]).raw),C("f (i+1)=18"));
 eq("ports-seven-small-Fnext",C(P.project(pg7.right.right,[2,2,2,1]).raw),C("f (i+1)≤3"));
 eq("parent-uniform-prefix-six",C(O.fields[3].raw),C("[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]"));
 eq("parent-uniform-nine-interval",C(O.fields[4].raw),C("∀ i,6≤i→i<matchedStop→columnSum f U i=9"));
 for(let i=0;i<6;i++)ok("literal-prefix-index:"+i,d.body.includes("congrArg (fun xs : List Nat => xs["+i+"]!) hPrefixSix"));
 for(const i of[6,7])ok("same-cut-nine-index:"+i,d.body.includes("hNine "+i+" (by omega) (by omega)"));
 ok("exact-prefix-eight",C(d.body).includes(C("[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5,columnSum f U 6,columnSum f U 7]=[18,16,13,5,17,6,9,9]")));
 ok("derived-both-back-zero",d.body.includes("have hCBack9 :")&&d.body.includes("have hBBack9 :"));
 for(const bc of[0,1])for(const bb of[0,1])if(10===10+2*bc+bb)ok("F8ten-exact-zero-bits:"+bc+"/"+bb,bc===0&&bb===0);
 ok("F9eight-exact-contradiction",d.body.includes("exact (hFuture.1.2 hPal hF8Ten hF9Eight) hF10Nine"));
 ok("F9seven-keeps-large",d.body.includes("exact Or.inr hF10Eighteen"));
 ok("F9seven-small-zero",d.body.includes("exact Or.inl (hFuture.2 hPal hF8Ten hF9Seven hF10Bound)"));
 ok("typed-ten-normalization-nine",d.body.includes("have hF10Nine : columnSum f U 10=9 :="));
 ok("typed-ten-normalization-eighteen",d.body.includes("have hF10Eighteen : columnSum f U 10=18 :="));
 ok("typed-ten-normalization-small",d.body.includes("have hF10Bound : columnSum f U 10≤3 :="));
 ok("no-new-canonical-witness",!d.body.includes("canonical_exists"));
 ok("no-finite-corridor-call",!d.body.includes("small_following_nine_corridor"));
 ok("whole-existing-pal-return",d.body.includes("refine ⟨hExisting,?_⟩"));
 const added=P.afterArrows(P.prop(B.extra),["matchedStop=8","columnSum f U 8=10"]);
 eq("new-F9eight-excluded",C(added.left.raw),C("columnSum f U 9≠8"));
 eq("new-F9seven-keeps-two",C(added.right.raw),C("columnSum f U 9=7→columnSum f U 10=0∨columnSum f U 10=18"));
 const findings=["Entire0f0 high17 successor/domain/audit retract exactly.","SAME original j/k/m/w widths and matchedStop are retained.","New conclusion requires only the existing palindrome/cut8/F8=10 branch guards.","No selected-run premise, new room premise or witness is added.","The exact saved port-entry fragment is reused with its AST-verified parent projection.","All five current canonical maps/clocks remain the literal prior proof frame.","The full31 input uses SAME K9=5 and matched M9, with reflected C/B9=0 derived from F8=10.","The full7 canonical supplier uses original F and time t, with width/time room derived internally.","Actual first8 is supplied from retained first6 and the SAME interval at6/7.","F9=8 yields both F10=9 and F10!=9, eliminating that arm.","F9=7 keeps the older18 branch; the older<=3 branch is forced0 by the actual S8 result.","All imported numeral-index conclusions are normalized through explicitly typed F10 facts.","Every earlier high17, F9 and unrelated cut branch remains literal.","No finite-corridor certificate, scalar reproof, old producer or census is used.","Dependencies retain source-only status; independent supplier reviews remain separate.","No native, host or ref actions occurred."];
 return{schema:"p196-actual-small-ninth-exclusion-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length},source:pin(S),audit:pin(A),checks,findings,supplier_arguments:{ports31:args31,actual7:args7},qualifications:B.qualifications};
}
return review;