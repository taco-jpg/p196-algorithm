function check(A){
 const I=A.build_input,O=A.outputs;
 const H=new Function(A.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(A.parser+";return{decl,prop,project,spine,compact,afterArrows,topAt};")();
 const rows=[];const ok=(id,test,evidence)=>{if(!test)throw Error(id);rows.push({id,pass:true,...(evidence===undefined?{}:{evidence})});};
 const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 const same=(a,b)=>P.compact(a)===P.compact(b);
 const checkpin=(id,x)=>{const p=pin(x.raw);ok(id,JSON.stringify(p)===JSON.stringify({git_blob:x.pin.git_blob,bytes:x.pin.bytes,sha256:x.pin.sha256}),p);};
 for(const[k,x]of Object.entries(O))checkpin("output-pin-"+k,x);
 for(const[k,x]of Object.entries(I.parent))if(x&&x.raw&&x.pin)checkpin("parent-pin-"+k,x);
 for(const[k,x]of Object.entries(I.supplier))if(x&&x.raw&&x.pin)checkpin("supplier-pin-"+k,x);
 checkpin("foundation-pin",I.foundation);
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),now=P.decl(O.source.raw,"theorem "+I.endpoint),audit=P.decl(O.audit.raw,"example");
 ok("domain-all24",now.names.length===24&&JSON.stringify(now.names)===JSON.stringify(old.names),now.names);
 ok("domain-literal",now.domain===old.domain);
 ok("source-result-inverse",now.result.split(I.sourceNewPal).join(I.sourceOldPal)===old.result);
 const bad=s=>"(Palindrome (orbit 196 (t+7)) → ("+P.prop(s).right.raw+" ∧\n    ("+I.extra+")))";
 ok("r0-source-exact-inverse",pin(O.source.raw.replace(I.sourceNewPal,bad(I.sourceOldPal))).git_blob===I.history.original_source.git_blob);
 ok("r0-audit-exact-inverse",pin(O.audit.raw.replace(I.auditNewPal,bad(I.auditOldPal))).git_blob===I.history.original_audit.git_blob);
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 const inverseAudit=O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal);
 ok("whole-expanded-audit-inverse",inverseAudit===I.parent.audit.raw);
 ok("unique-source-delta",now.result.split(I.sourceNewPal).length===2);
 ok("unique-audit-delta",O.audit.raw.split(I.auditNewPal).length===2);
 ok("parent-pal-source-retained",same(P.prop(I.sourceNewPal).right.left.raw,P.prop(I.sourceOldPal).right.raw));
 ok("parent-pal-audit-retained",same(P.prop(I.auditNewPal).right.left.raw,P.prop(I.auditOldPal).right.raw));
 ok("same-source-audit-new-extra",same(P.prop(I.sourceNewPal).right.right.raw,P.prop(I.auditNewPal).right.right.raw));
 ok("extra-literal-source",same(P.prop(I.sourceNewPal).right.right.raw,I.extra));
 ok("extra-literal-audit",same(P.prop(I.auditNewPal).right.right.raw,I.extra));
 ok("source-single-public",(O.source.raw.match(/\ntheorem /g)||[]).length===1);
 ok("literal-full-audit",O.audit.raw.includes("example : ∀ "+now.domain+","));
 ok("audit-complete-application",O.audit.raw.includes("exact "+newfq+" "+now.names.join(" ")));
 ok("source-axiom-query",O.source.raw.includes("#print axioms "+I.endpoint));
 ok("audit-axiom-query",O.audit.raw.includes("#print axioms "+newfq));
 for(const n of ["sorry","admit","native_decide","unsafe","axiom","by_contra"]){
   const body=now.body.replace(/--[^\n]*/g,"");
   ok("no-proof-token-"+n,!new RegExp("\\b"+n+"\\b").test(body));
 }
 ok("three-imports",JSON.stringify(O.source.raw.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))===JSON.stringify(I.imports));
 ok("prefix-obstruction-explicit",I.imports.includes("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"));
 ok("parent-single-call",(now.body.match(new RegExp(I.parent.endpoint,"g"))||[]).length===1);
 ok("parent-call24",now.body.includes(I.parent.endpoint+"\n      "+now.names.join(" ")));
 ok("same-eight-witnesses",now.body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&now.body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
 ok("same-stop",now.body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&now.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
 ok("whole-existing-conclusion",now.body.includes("have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩"));
 ok("no-new-existential",!I.extra.includes("∃"));
 ok("no-new-actual-domain",!I.extra.includes("Canonical"));
 const tree=P.prop(I.sourceOldPal).right;
 const at=d=>P.project(tree,[...Array(d-1).fill(1),2]);
 const oldFree=at(I.paths.old_free_ports),oldF10=at(I.paths.matched_f10);
 const firstGuards=["matchedStop=8","columnSum f U 8=10","columnSum f U 9=7","columnSum f U 11=3","columnSum f U 12=2","columnSum f U 13=15"];
 const freeTail=P.afterArrows(oldFree,firstGuards),newTail=P.afterArrows(P.prop(I.extra),firstGuards);
 const splitLets=s=>{const lets=[];s=s.trim();while(s.startsWith("let ")){const j=s.indexOf("\n");if(j<0)throw Error("let-newline");const line=s.slice(0,j).trim(),m=/^let ([A-Za-z][A-Za-z0-9]*) := (.+)$/.exec(line);if(!m)throw Error("let-line");lets.push({name:m[1],value:m[2]});s=s.slice(j+1).trim();}return{lets,tail:P.prop(s)};};
 const free=splitLets(freeTail.raw),fresh=splitLets(newTail.raw);
 ok("same-eight-future-aliases",free.lets.length===8&&JSON.stringify(free.lets)===JSON.stringify(fresh.lets),fresh.lets);
 const laterGuards=["backCarry cutR (U+3) 13=1","cutS 13=0","columnSum f U 14=4","columnSum f U 15=16"];
 const freeResult=P.afterArrows(free.tail,laterGuards),newResult=P.afterArrows(fresh.tail,[...laterGuards,"columnSum f U 16=0"]);
 const zeroResult=P.afterArrows(freeResult.right.right,["columnSum f U 16=0"]);
 ok("existing-lower9",same(zeroResult.left.raw,"9≤columnSum f U 17"));
 ok("existing-upper16",same(zeroResult.right.left.raw,"columnSum f U 17≤16"));
 ok("existing-full-free-ports-retained",zeroResult.right.right.raw.includes("8+8*backCarry")&&zeroResult.right.right.raw.includes("backCarry (columnSum j J)"));
 ok("new-lower9",same(newResult.left.raw,"9≤columnSum f U 17"));
 ok("new-upper15",same(newResult.right.raw,"columnSum f U 17≤15"));
 const matched=P.afterArrows(oldF10,firstGuards.slice(0,3));
 ok("matched-f10-eighteen",same(matched.right.right.left.raw,"columnSum f U 10=18"));
 const oldPath="hExisting"+".1".repeat(I.paths.old_free_ports-1)+".2";
 const tenPath="hExisting"+".1".repeat(I.paths.matched_f10-1)+".2";
 ok("actual-free-projection",now.body.includes("have hOld := "+oldPath+" hStop hF8 hF9 hF11 hF12 hF13"));
 ok("actual-f10-projection",now.body.includes("("+tenPath+" hStop hF8 hF9).2.2.1"));
 ok("actual-existing-bounds-projection",now.body.includes("have hBounds := hOld.2.2 hF16")&&now.body.includes(":= hBounds.1")&&now.body.includes(":= hBounds.2.1"));
 const supplied=P.decl(I.supplier.source.raw,"theorem "+I.supplier.endpoint);
 ok("supplier-original7",JSON.stringify(supplied.names)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]));
 const srcSup=P.prop(supplied.result).right;
 const preSup=["Palindrome (orbit 196 (t+7))","columnSum f W 8=10","columnSum f W 9=7","columnSum f W 10=18","columnSum f W 11=3","columnSum f W 12=2","columnSum f W 13=15"];
 const sup=splitLets(P.afterArrows(srcSup,preSup).raw);
 ok("supplier-eight-row-aliases",sup.lets.length===8);
 const supTail=P.afterArrows(sup.tail,["backCarry r N 13=1","s 13=0","columnSum f W 14=4","columnSum f W 15=16","columnSum f W 16=0"]);
 ok("supplier-not16",same(supTail.raw,"columnSum f W 17≠16"));
 const expand=(x,defs)=>{for(let k=defs.length-1;k>=0;k--)x=x.replace(new RegExp("\\b"+defs[k].name+"\\b","g"),"("+defs[k].value+")");return P.compact(x).replace(/[()]/g,"");};
 const supDefs=sup.lets.map(x=>({name:x.name,value:x.value.replace(/\bW\b/g,"U")}));
 for(const[a,b]of [["cutA","a"],["cutE","e"],["cutD","d"],["cutU","u"],["cutR","r"],["cutQ","q"],["cutS","s"]])ok("same-future-"+a,expand(a,fresh.lets)===expand(b,supDefs));
 ok("same-width-r-alias",expand("U+3",fresh.lets)===expand("N",supDefs));
 ok("same-r-guard",expand("backCarry cutR (U+3) 13=1",fresh.lets)===expand("backCarry r N 13=1",supDefs));
 ok("same-s-guard",expand("cutS 13=0",fresh.lets)===expand("s 13=0",supDefs));
 ok("supplier-original7-call",now.body.includes(I.supplier.endpoint+"\n      t U f ht hf (by omega) hPrefixEight"));
 ok("supplier-all-conditional-fields",now.body.includes("hFuture.2 hPal hF8 hF9 hF10 hF11 hF12 hF13\n      hRBack hSZero hF14 hF15 hF16"));
 ok("same-canonical-caller",now.domain.includes("(hf : Canonical (orbit 196 (t-3)) f U)"));
 ok("existing-midpoint",old.result.includes("2*matchedStop≤N")&&old.result.includes("2*matchedStop<U"));
 ok("existing-widths",P.compact(old.result).includes("U=N+1")&&P.compact(old.result).includes("L=N+4"));
 ok("internal-room17",now.body.includes("have hURoom : 17≤U := by omega"));
 ok("accepted-current-width-api",I.foundation.raw.includes("theorem numeric196_width_bounds (K : Nat) :")&&I.foundation.raw.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 ok("actual-width-join",now.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&now.body.includes("(orbit 196 t) d z L Z hd hz"));
 ok("internal-age3",now.body.includes("have ht : 3≤t := by omega"));
 ok("literal-prefix8-construction",now.body.includes(I.reuse.prefix_eight_literal.body.trim()));
 ok("same-nine-interval6",now.body.includes("hNine 6 (by decide) (by omega)"));
 ok("same-nine-interval7",now.body.includes("hNine 7 (by decide) (by omega)"));
 ok("prefix8-exact",now.body.includes("[18,16,13,5,17,6,9,9]"));
 ok("final-bound-only",now.body.endsWith("exact ⟨hLower,by omega⟩"));
 ok("zero-remains-conditional",I.extra.includes("columnSum f U 16=0 →")&&!I.extra.includes("16≠0"));
 ok("no-M8-restriction",!I.extra.includes("columnSum m N"));
 ok("no-new-tail",!I.extra.includes("∀"));
 ok("no-rejected198-import",!I.imports.some(x=>x.includes("FollowingEight"))&&!O.source.raw.includes("GrowingZeroZeroSixteenZeroFollowingEight"));
 const arithmetic=[];
 for(let f17=0;f17<=18;f17++){const premise=9<=f17&&f17<=16&&f17!==16;if(premise)arithmetic.push(f17);ok("last-bound-"+f17,!premise||(9<=f17&&f17<=15));}
 ok("exact-retained-seven-values",JSON.stringify(arithmetic)===JSON.stringify([9,10,11,12,13,14,15]),arithmetic);
 const metadata=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw);
 ok("metadata-full24",metadata.endpoints.length===1&&metadata.endpoints[0].arity===24);
 ok("metadata-complete-type",metadata.endpoints[0].complete_type==="∀ "+now.domain+", "+now.result);
 ok("metadata-complete-expanded-audit",metadata.endpoints[0].expanded_audit_type===audit.result);
 ok("ledger-no-new-actual-premise",ledger.new_actual_premises.length===0&&ledger.new_future_guards.length===0);
 ok("ledger-keeps-zero-and-phases",ledger.retained_zero_branch&&ledger.retained_m8_phases&&!ledger.rejected198_imported);
 ok("saved-before-build",A.build_receipt.saved_before_execution.builder.full_readback&&A.build_receipt.saved_before_execution.input.full_readback);
 ok("two-identical-builds",A.build_receipt.whole_builds===2&&A.build_receipt.byte_identical);
 for(const[k,v]of Object.entries(A.readback))ok("genuine-readback-"+k,v.genuine_create&&v.full_readback);
 const findings=[
  "The original 24 caller domain is literal; the complete existing source result and expanded audit retract by one exact Pal-conclusion inverse.",
  "The same j/k/m/w, J/K/N/Q and matchedStop witnesses are returned; no fresh selected row or cut is introduced.",
  "The existing stop8 matched consequence supplies F10=18 and the existing corrected zero branch supplies 9≤F17≤16.",
  "The same F prefix6 and the retained nine interval supply the exact canonical supplier prefix8.",
  "The same midpoint/width/current canonical bound internally derives supplier room9 and age3.",
  "All seven supplied canonical arguments and all twelve conclusion-side arguments are present in the correct order.",
  "Every nested future-row alias agrees definitionally with the supplier; in particular the SAME R-back13 and S13 guards are used.",
  "The sole new arithmetic consequence is upper15 from upper16 and F17≠16; the lower9 is retained.",
  "F16zero remains an open conditional branch, with every original free reflected port and both M8 phases preserved.",
  "Rejected198 is not imported; corrected200 and the existing 199/201/202 restrictions remain in the parent.",
  "The new supplier's AUTHOR145+16 and parent's AUTHOR121+12 are recorded without independent/native promotion.",
  "R0 failed the whole-parent conjunction projection before native; exactly one grouping pair in each source/audit was repaired, with whole inverses bound.",
  "This is a portable source/API/composition author check; no Lean kernel, compiler, native provider, old suite, or census was executed."
 ];
 return{schema:"p196-cut8-sixteen-zero-upper-fifteen-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:rows.length,findings:findings.length,artifacts:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),rows,findings_text:findings,arithmetic_supplement:arithmetic,activity:{host:0,native:0,refs:0,old_suite:0,census:0}};
}