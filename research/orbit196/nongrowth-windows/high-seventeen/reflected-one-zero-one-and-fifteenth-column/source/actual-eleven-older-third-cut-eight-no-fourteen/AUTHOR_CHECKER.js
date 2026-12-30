function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,project,afterArrows};")(),eq=(a,b)=>P.compact(a)===P.compact(b),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const C=[],F=[],add=(id,ok,evidence)=>{C.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
const B=I.build_input,O=I.outputs,s=O.source.raw,a=O.audit.raw;
for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("output-"+k+"-"+f,p[f]===v.pin[f],p[f]);add("custody-"+k,I.output_custody[k].genuine_create&&I.output_custody[k].full_readback,I.output_custody[k]);}
for(const [key,v]of[["parent-source",B.parent.source],["parent-audit",B.parent.audit],["supplier-source",B.supplier.source],["supplier-audit",B.supplier.audit],["supplier-reproduction",B.supplier.reproduction]]){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add(key+"-"+f,p[f]===v.pin[f],p[f]);}
add("builder-saved",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("input-saved",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("whole-input-retained",JSON.stringify(JSON.parse(I.build_input_raw))===JSON.stringify(B),"Complete input bodies match the saved build input.");
add("two-exact-builds",I.build_receipt.runs===2&&I.build_receipt.whole_equal&&I.build_receipt.saved_before_execution,I.build_receipt);
const d=P.decl(s,"theorem "+B.endpoint),p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),aud=P.decl(a,"example");
add("same-24-domain",d.names.length===24&&d.domain===p.domain,d.domain);
add("same-24-argument-order",JSON.stringify(d.names)===JSON.stringify(p.names),d.names);
add("complete-parent-header-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,"Only new theorem name and additive Pal result differ.");
const oldfq=B.parent.module+"."+B.parent.endpoint,newfq=B.module+"."+B.endpoint;
add("whole-audit-inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newfq).join(oldfq).replace(B.auditNewPal,B.auditOldPal)===B.parent.audit.raw,"The entire imported audit is recovered exactly.");
add("whole-proof-input",d.body===B.proof,"Complete saved proof body.");
const np=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),na=P.prop(B.auditNewPal),oa=P.prop(B.auditOldPal);
add("same-Pal-guard",np.kind==="arrow"&&eq(np.left.raw,op.left.raw),np.left.raw);
add("whole-source-parent-result",np.right.kind==="and"&&eq(np.right.left.raw,op.right.raw),pin(np.right.left.raw));
add("whole-audit-parent-result",na.right.kind==="and"&&eq(na.right.left.raw,oa.right.raw),pin(na.right.left.raw));
add("same-literal-new-audit",eq(np.right.right.raw,na.right.right.raw)&&eq(np.right.right.raw,B.extra),B.extra);

const sd=P.decl(B.supplier.source.raw,"theorem "+B.supplier.endpoint),sa=P.decl(B.supplier.audit.raw,"example");
add("supplier-seven-original-callers",sd.names.length===7&&sa.names.length===7,sd.names);
add("supplier-source-audit-domain",eq(sd.domain,sa.domain),sd.domain);
add("supplier-source-audit-whole-result",eq(sd.result,sa.result),"Entire canonical7 result and imported audit match.");
for(const fragment of["t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent","refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird","⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","intro hM11 hGroup hF6","⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"])add("retention-"+fragment,s.includes(fragment),fragment);
const guards=["matchedStop=8","columnSum f U 8=10","columnSum f U 9=7","columnSum f U 10=18","columnSum f U 11=3","columnSum f U 12=2","columnSum f U 13=15"];
const actualTail=P.afterArrows(np.right.right,guards).raw;
const supplierGuards=["Palindrome (orbit 196 (t+7))","columnSum f W 8=10","columnSum f W 9=7","columnSum f W 10=18","columnSum f W 11=3","columnSum f W 12=2","columnSum f W 13=15"];
const supplierResult=P.prop(sd.result),noNine=P.afterArrows(P.project(supplierResult,[1,1,2]),supplierGuards).raw,noFourteen=P.afterArrows(P.project(supplierResult,[2]),supplierGuards).raw;
function splitLets(x){const lines=x.trim().split("\n"),defs=[];while(lines.length&&lines[0].trim().startsWith("let ")){const m=lines.shift().trim().match(/^let ([A-Za-z0-9_]+) := (.*)$/);if(!m)throw Error("let form");defs.push({name:m[1],value:m[2]});}return{defs,body:lines.join("\n").trim()};}
const AN=splitLets(actualTail),SN=splitLets(noNine),SF=splitLets(noFourteen);
add("same-supplier-let-context",JSON.stringify(SN.defs)===JSON.stringify(SF.defs),SN.defs);

const expectedSupplier=[["N","W+3"],["a","nextColumns (columnSum f W) W"],["e","nextColumns a (W+1)"],["d","nextColumns e (W+2)"],["u","nextColumns d N"],["r","nextColumns u N"],["q","nextColumns r N"],["s","nextColumns q N"]];
add("complete-supplier-future-chain",JSON.stringify(SN.defs.map(x=>[x.name,P.compact(x.value)]))===JSON.stringify(expectedSupplier.map(x=>[x[0],P.compact(x[1])])),SN.defs);
const expectedActual=[["cutF","columnSum f U"],["cutA","nextColumns cutF U"],["cutE","nextColumns cutA (U+1)"],["cutD","nextColumns cutE (U+2)"],["cutU","nextColumns cutD (U+3)"],["cutR","nextColumns cutU (U+3)"],["cutQ","nextColumns cutR (U+3)"],["cutS","nextColumns cutQ (U+3)"]];
add("complete-actual-future-chain",JSON.stringify(AN.defs.map(x=>[x.name,P.compact(x.value)]))===JSON.stringify(expectedActual.map(x=>[x[0],P.compact(x[1])])),AN.defs);
const subst=x=>x.replace(/\b(W|N|r|s)\b/g,k=>({W:"U",N:"(U+3)",r:"cutR",s:"cutS"}[k]));
const inlet=["backCarry cutR (U+3) 13=1","cutS 13=0"],at=P.afterArrows(P.prop(AN.body),inlet),nt=P.afterArrows(P.prop(subst(SN.body)),inlet),ft=P.afterArrows(P.prop(subst(SF.body)),inlet);
add("same-no-nine-conclusion",at.kind==="and"&&eq(at.left.raw,nt.raw),{actual:at.left.raw,supplier:nt.raw});
add("same-no-fourteen-conclusion",eq(at.right.raw,ft.raw),{actual:at.right.raw,supplier:ft.raw});
add("SAME-stop-eight",s.includes("intro hStop")&&guards[0]==="matchedStop=8","The existing stop witness is used.");
add("room-nine-internal",s.includes("have hURoom : 9≤U := by omega")&&2*8+1>=9,"Retained strict2stop<U gives U≥17.");
add("time-three-internal",s.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&s.includes("have hLZ : L=Z :=")&&s.includes("have ht : 3≤t := by omega"),"Retained widths give L=U+3≥20;2L≤t+7 gives t≥33.");
add("time-arithmetic",2*20-7>=3,{minimum_U:17,minimum_L:20,minimum_t:33});
add("prefix-six-unchanged",s.includes("xs ++ [columnSum f U 6,columnSum f U 7]) hPrefixSix"),"The original supplied F-prefix6 is used.");
add("prefix-sixth-nine",s.includes("have hSix : columnSum f U 6=9 := hNine 6 (by decide) (by omega)"),"Retained interval at6.");
add("prefix-seventh-nine",s.includes("have hSeven : columnSum f U 7=9 := hNine 7 (by decide) (by omega)"),"Retained interval at7 with stop8.");
add("prefix-eight-exact",s.includes("[18,16,13,5,17,6,9,9] := by")&&s.includes("by rw [hSix,hSeven]"),"All eight literal coefficients retained.");
add("canonical-seven-call",s.includes(B.supplier.endpoint+"\n      t U f ht hf hURoom hPrefix8"),"SAME canonical caller F@(t-3), exact original7 arguments.");
add("no-nine-projection",s.includes("hSupplier.1.1.2 hPal hF8 hF9 hF10 hF11 hF12 hF13 hRBack hSZero"),"Exact existing no-nine endpoint under all supplied guards.");
add("no-fourteen-projection",s.includes("hSupplier.2 hPal hF8 hF9 hF10 hF11 hF12 hF13 hRBack hSZero"),"Exact newest no-fourteen endpoint, leaving the F14four implication open until applied.");
add("same-final-return",s.includes("exact ⟨hNoNine,hNoFourteen⟩"),"Both useful exclusions returned together.");

const meta=JSON.parse(O.metadata.raw),ledger=JSON.parse(O.ledger.raw);
add("metadata-full24",meta.endpoints.length===1&&meta.endpoints[0].arity===24&&eq(meta.endpoints[0].complete_type,"∀ "+d.domain+", "+d.result)&&meta.endpoints[0].expanded_audit_type===aud.result,meta.source);
add("ledger-domain",ledger.domain===d.domain,ledger.domain);
add("ledger-same-witnesses",JSON.stringify(ledger.same_witnesses)===JSON.stringify(["j","k","m","w","J","K","N","Q","matchedStop"]),ledger.same_witnesses);
add("ledger-projections",JSON.stringify(ledger.supplier_projections)===JSON.stringify({no_nine:[1,1,2],no_fourteen:[2]}),ledger.supplier_projections);
add("exact-imports",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(B.imports.map(x=>"import "+x)),B.imports);
add("explicit-prefix-import",B.imports.includes("P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"),"The canonical agreement declaration has an explicit import.");
for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("option-"+option,s.includes(option)&&a.includes(option),option);
add("no-admission-or-contra",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(d.body),"Only ordinary actual composition.");
add("source-audit-axioms",s.includes("#print axioms "+B.endpoint)&&a.includes("#print axioms "+newfq),"Complete imported audit and axiom suffix.");
add("no-new-caller-guard",d.domain===p.domain&&!d.domain.includes("Palindrome")&&!d.domain.includes("DoubleLowGuard"),"No future guard, branch coefficient, or age premise enters the original24 domain.");
add("source-only-supplier",B.supplier.status.includes("peer pending"),"The exact canonical7 supplier is applied without a new independent/native status claim.");
add("no-supplier-replay",I.executed_supplier_builder===false&&I.executed_supplier_checker===false,"No supplier mathematics, producer, or independent suite rerun.");
add("no-native-or-ref",B.native===0&&I.build_receipt.native===0,{native:0,host:0,ref_changes:0,original_provider:0});
F.push(
 "The entire ddc19 parent and original24 domain are retained exactly.",
 "SAME actual rows, widths and matchedStop remain in the original existential.",
 "The stop8 interval supplies F6=F7=9 and the exact canonical prefix8.",
 "The retained strict room derives U≥17; actual width/time bounds derive3≤t.",
 "The original seven canonical arguments are supplied internally.",
 "Both exclusions refer to exactly the same seven-step future R and S.",
 "All coefficients and Rback13/S13 branch guards remain conclusion-side.",
 "The earlier no-nine result and newest no-fourteen result use exact1.1.2/2 projections.",
 "The proof returns F14≠9 and F14four⇒F15≠14 without using older187/188 room lemmas.",
 "No M8 phase is selected or discarded.",
 "The canonical supplier derives its needed future guards internally; no S16 premise is added here.",
 "Supplier author408 status remains peer/native pending in this binding.",
 "The author check is DATA-only; no host, compiler, original provider, ref, or census action occurred.");
return{schema:"p196-cut8-no-fourteen-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:F.length,check_results:C,finding_results:F,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),builder:I.builder.pin,build_input:I.build_input_pin,native:0};
}
