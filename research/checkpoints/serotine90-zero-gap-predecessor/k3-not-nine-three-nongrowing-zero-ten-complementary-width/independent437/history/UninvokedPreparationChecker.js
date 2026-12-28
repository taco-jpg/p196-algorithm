function reviewComplementaryWidth437(I,U,P,AP){
 "use strict";
 const observations=[],add=(name,pass,detail=null)=>observations.push({name,pass:!!pass,detail});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),norm=s=>s.replace(/\s+/g," ").trim();
 const id=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const recEq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const get=r=>I.pool[I.roles[r]], J=r=>JSON.parse(get(r).body);
 for(const [key,w] of Object.entries(I.pool)){const actual=id(w);add("whole-body:"+key,actual.computed_git_blob===key&&recEq(actual,w.record));}
 for(const [role,key] of Object.entries(I.roles))add("role:"+role,!!I.pool[key]);
 const M=I.expected,S=get("source").body,A=get("audit").body,D=P(S,M.endpoint),F=P(get("four_source").body,M.four_endpoint),E=P(get("eight_source").body,M.eight_endpoint),aud=AP(A);
 add("selected-source",I.roles.source==="a442f56cfbce818d35a34890ac7d6fc3eb41ef0f");
 add("selected-audit",I.roles.audit==="32132574fba4d629d7e97ad417c482d4e8abc99f");
 add("original8-literal",D.header===F.header&&D.header===E.header&&eq(D.args,["t","ell","W","d","e","g","hCommon","hK3"]));
 add("whole-four-result",D.result.includes(F.result)&&D.result.indexOf(F.result)<5);
 const marker="∀ (p : Nat→Nat)",fourTail=F.result.slice(F.result.lastIndexOf(marker));
 add("same-selected-four-tail",D.result.includes(fourTail));
 const added="(columnSum p L j=8 → 2*j+4≤L) ∧\n        ((columnSum p L j=4 ∨ columnSum p L j=8) → 2*j+4≤L) ∧\n        (L=2*j+3 → columnSum p L j=7)";
 add("only-three-appended-consequences",norm(D.result.slice(D.result.lastIndexOf(marker)))===norm(fourTail+" ∧\n        "+added));
 const tuple=proof=>proof.slice(proof.lastIndexOf("  exact ⟨")+9,proof.lastIndexOf("⟩")).split(",").map(x=>x.trim());
 const obtain=(proof,start)=>{const a=proof.indexOf(start),b=proof.indexOf("⟩ :=",a);return proof.slice(a+"  obtain ⟨".length,b).split(",").map(x=>x.trim());};
 const ft=tuple(F.proof),dt=tuple(D.proof),fo=obtain(D.proof,"  obtain ⟨a,N"),eo=obtain(D.proof,"  obtain ⟨a8,N8");
 add("all61-four-fields",ft.length===61&&eq(fo,ft));
 add("retained61-same-witness",eq(dt.slice(0,ft.length),ft));
 add("three-new-final-fields",eq(dt.slice(ft.length),["hEightBound","hCombined","hMidpointSeven"]));
 const et=tuple(E.proof);
 add("eight-destructuring-arity",eo.length===et.length&&eo.length===61);
 for(const [old,newName] of [["a","a8"],["N","N8"],["j","k"],["hj4","hk4"],["hNot","hkNot"],["hPrefix","hkPrefix"],["hEightBound","hEightBoundK"]]){
  const index=et.indexOf(old);add("eight-used-position:"+old,index>=0&&eo[index]===newName);
 }
 const ops="t ell W d e g hCommon hK3",selected="p L hHistory hEleven hcU hcT hcR hZero hGTen";
 add("four-parent-exact-call",D.proof.includes(M.four_endpoint+"\n    "+ops)&&(D.proof.match(new RegExp(M.four_endpoint,"g"))||[]).length===1);
 add("eight-parent-exact-call",D.proof.includes(M.eight_endpoint+"\n    "+ops)&&(D.proof.match(new RegExp(M.eight_endpoint,"g"))||[]).length===1);
 add("same-history-four",D.proof.includes("hFourParent.2 "+selected));
 add("same-history-eight",D.proof.includes("hEightParent.2 "+selected));
 add("whole-four-first",D.proof.includes("refine ⟨hFourParent,?_⟩"));
 const L=P(S,"least_departure_unique"),W=P(S,"strict_width_not_midpoint");
 add("least-helper-eight-inlets",eq(L.args,["u","j","k","hj","hk","hnj","hnk","hpj","hpk"]));
 add("least-two-directions",L.proof.includes("Nat.le_of_not_gt (fun hlt => hnk (hpj k hk hlt))")&&L.proof.includes("Nat.le_of_not_gt (fun hlt => hnj (hpk j hj hlt))")&&L.proof.includes("apply Nat.le_antisymm"));
 add("least-same-U-call",D.proof.includes("least_departure_unique (columnSum p L) j k hj4 hk4 hNot hkNot\n      (fun i hi hij => (hPrefix i hi hij).1)\n      (fun i hi hik => (hkPrefix i hi hik).1)"));
 add("width-only-transfer",D.proof.includes("have hEightBound : columnSum p L j=8 → 2*j+4≤L")&&D.proof.includes("simpa only [← hSame] using hEightBoundK"));
 add("no-A-witness-identification",!/\b(a8|N8)\b/.test(D.proof.slice(D.proof.indexOf("  have hSame"))));
 add("four-bound-import-projection",D.proof.includes("exact (hFollowing hFour).1"));
 add("union-case-split",D.proof.includes("rcases hCases with hFour | hEight")&&D.proof.includes("exact hEightBound hEight"));
 add("strict-helper-exact",eq(W.args,["L","j","hstrict"])&&norm(W.result)==="L≠2*j+3"&&norm(W.proof)==="by omega");
 add("remaining-three-cases",D.proof.includes("rcases hRemaining with hFour | hSeven | hEight"));
 add("four-midpoint-exclusion",D.proof.includes("strict_width_not_midpoint L j ((hFollowing hFour).1) hMid"));
 add("eight-midpoint-exclusion",D.proof.includes("strict_width_not_midpoint L j (hEightBound hEight) hMid"));
 add("seven-retained",D.proof.includes("· exact hSeven"));
 add("two-imports-only",eq(S.split("\n").filter(x=>x.startsWith("import ")),M.imports));
 add("two-helpers-one-public",(S.match(/^private theorem /gm)||[]).length===2&&(S.match(/^theorem /gm)||[]).length===1);
 add("public-solver-free",!/\b(omega|simp_all|aesop|decide|native_decide|linarith|induction)\b/.test(D.proof));
 const code=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("no-placeholders",!/\b(sorry|admit|axiom|unsafe|partial)\b/.test(code));
 add("full-audit8-17",aud.length===2&&eq(aud.map(x=>x.args.length),[8,17]));
 add("full8-audit-type",norm(aud[0].result)===norm(D.result)&&eq(aud[0].args,D.args));
 add("full8-audit-call",norm(aud[0].proof)===M.endpoint+" "+ops);
 const selectedResult=D.result.slice(D.result.lastIndexOf(marker));const ex=selectedResult.slice(selectedResult.indexOf("∃"));
 add("full17-audit-type",norm(aud[1].result)===norm(ex));
 add("full17-audit-arguments",eq(aud[1].args,[...D.args,"p","L","hHistory","hEleven","hcU","hcT","hcR","hZero","hGTen"]));
 add("full17-audit-call",norm(aud[1].proof)==="("+M.endpoint+" "+ops+").2 "+selected);
 add("source-audit-query",S.includes("#print axioms "+M.endpoint)&&A.includes("#print axioms "+M.endpoint));
 const inv=J("author_inverse"),bodies=inv.bodies;
 for(const [key,w] of Object.entries(bodies))add("inverse-whole:"+key,id(w).computed_git_blob===key&&recEq(id(w),w.record));
 let stageCount=0,spanCount=0;
 for(const pair of inv.pairs){
  const beforeKey=typeof pair.before==="string"?pair.before:pair.before.computed_git_blob,afterKey=typeof pair.after==="string"?pair.after:pair.after.computed_git_blob;
  let text=bodies[beforeKey].body;const history=[];
  for(const stage of pair.stages){
   const sk=typeof stage.before==="string"?stage.before:stage.before.computed_git_blob,tk=typeof stage.after==="string"?stage.after:stage.after.computed_git_blob;
   add("inverse-stage-before:"+stageCount,U.rawIdentity(U.utf8Encode(text,33554432)).computed_git_blob===sk);
   for(const span of stage.spans){add("inverse-position:"+spanCount,text.slice(span.offset_utf16,span.offset_utf16+span.before.length)===span.before);history.push(span);text=text.slice(0,span.offset_utf16)+span.after+text.slice(span.offset_utf16+span.before.length);spanCount++;}
   add("inverse-stage-after:"+stageCount,text===bodies[tk].body);stageCount++;
  }
  add("inverse-pair-final:"+afterKey,text===bodies[afterKey].body);
  for(const span of history.reverse())text=text.slice(0,span.offset_utf16)+span.before+text.slice(span.offset_utf16+span.after.length);
  add("inverse-pair-reverse:"+beforeKey,text===bodies[beforeKey].body);
 }
 add("creation-two-pairs",inv.pairs.length===2&&stageCount===2&&spanCount===2);
 add("manual-helper-count",I.manual.helper_assessments.length===2);
 add("manual-topic-count",I.manual.topics.length===12);
 add("disclosures-explicit",I.manual.independence.includes("four-following parent")&&I.manual.independence.includes("seven-midpoint"));
 return {schema:"p196.complementary-width.independent-comparison.v1",status:observations.every(x=>x.pass)?"PASS":"FAIL",check_count:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),observations,qualification:"Source identities, literal interfaces and reversible construction only. Manual logical review is separate. No author/ancestor gate or Lean/native execution."};
}