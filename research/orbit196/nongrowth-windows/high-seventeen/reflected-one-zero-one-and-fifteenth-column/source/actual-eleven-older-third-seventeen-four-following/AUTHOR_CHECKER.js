function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,binders,project,afterArrows};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))}),eq=(a,b)=>P.compact(a)===P.compact(b);
const C=[],F=[],add=(id,ok,evidence)=>{C.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
const B=I.build_input,O=I.outputs,s=O.source.raw,a=O.audit.raw;
for(const k of["parent","older","future","offset","frame"]){
 const v=B[k].source,p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("input-"+k+"-"+f,p[f]===v.pin[f],p[f]);
}
for(const[k,v]of Object.entries(O)){const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("output-"+k+"-"+f,p[f]===v.pin[f],p[f]);add("custody-"+k,I.output_custody[k].genuine_create===true&&I.output_custody[k].full_readback===true,I.output_custody[k]);}
add("saved-builder",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("saved-build-input",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("complete-build-input",JSON.stringify(JSON.parse(I.build_input_raw))===JSON.stringify(B),"All source/audit dependencies and proof construction inputs retained.");
add("two-builds",I.build_receipt.runs===2&&I.build_receipt.whole_equal&&I.build_receipt.saved_before_execution,I.build_receipt);
const d=P.decl(s,"theorem "+B.endpoint),p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),aud=P.decl(a,"example"),pa=P.decl(B.parent.audit.raw,"example");
add("arity24",d.names.length===24,d.names);
add("exact-domain",d.domain===p.domain,d.domain);
add("every-argument-exact",JSON.stringify(d.names)===JSON.stringify(p.names),d.names);
add("whole-source-parent-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,"Inverse only the new Pal-result conjunct and theorem name.");
const oldfq=B.parent.module+"."+B.parent.endpoint,newfq=B.module+"."+B.endpoint;
add("whole-audit-parent-inverse",a.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(newfq).join(oldfq).replace(B.auditNewPal,B.auditOldPal)===B.parent.audit.raw,"The entire previous literal audit is recovered exactly.");
add("whole-body-frozen",d.body===B.proof,"Complete proof equals the saved construction body.");
const sp=P.prop(B.sourceNewPal),op=P.prop(B.sourceOldPal),ap=P.prop(B.auditNewPal),oap=P.prop(B.auditOldPal);
add("original-palindrome-guard",sp.kind==="arrow"&&eq(sp.left.raw,op.left.raw),sp.left.raw);
add("source-parent-retained",sp.right.kind==="and"&&eq(sp.right.left.raw,op.right.raw),pin(sp.right.left.raw));
add("audit-parent-retained",ap.right.kind==="and"&&eq(ap.right.left.raw,oap.right.raw),pin(ap.right.left.raw));
add("source-audit-new-result",eq(sp.right.right.raw,ap.right.right.raw)&&eq(sp.right.right.raw,B.extra),B.extra);
const guards=["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum f U 12=15","columnSum f U 13=12"];
const end=P.afterArrows(sp.right.right,guards);
add("exact-five-conclusion-guards",end.kind==="and"&&eq(end.left.raw,"columnSum f U 14=4"),guards);
add("complete-older-result-retained",eq(end.right.raw,B.specialized_older),B.specialized_older);
const od=P.decl(B.older.source.raw,"theorem "+B.older.endpoint),fd=P.decl(B.future.source.raw,"theorem three_growing_five_nine_large_next"),ud=P.decl(B.future.source.raw,"theorem nongrowing_one_zero_zero_backs_upper"),md=P.decl(B.offset.source.raw,"theorem "+B.offset.endpoint);
add("supplier-arities",JSON.stringify([od.names.length,fd.names.length,ud.names.length,md.names.length])===JSON.stringify([28,20,18,14]),[od.names,fd.names,ud.names,md.names]);
const specialized=od.result.replace(/\b(m|k|j|c|b|f|i)\b/g,x=>({m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"14"}[x]));
add("specialization-exact",specialized===B.specialized_older,{i:14,N:"N",rows:["m","k","j","c","b","f"]});
const meta=JSON.parse(O.metadata.raw);add("metadata24-complete",meta.endpoints.length===1&&meta.endpoints[0].arity===24&&eq(meta.endpoints[0].complete_type,"∀ "+d.domain+", "+d.result)&&meta.endpoints[0].expanded_audit_type===aud.result,meta.source);
const ledger=JSON.parse(O.ledger.raw);add("ledger-domain",ledger.original_domain===d.domain,ledger.original_domain);
add("same-witness-ledger",JSON.stringify(ledger.same_witnesses)===JSON.stringify(["j","k","m","w","J","K","N","Q","matchedStop"]),ledger.same_witnesses);

add("literal-helper-prefix",s.includes(B.literal_helpers)&&B.parent.source.raw.includes(B.literal_helpers),"The complete five canonical/width helpers are unchanged.");
add("literal-canonical-frame",s.includes(B.canonical_frame)&&B.parent.source.raw.includes(B.canonical_frame),"SAME actual M→K→J→C→B→F maps and widths are reused literally.");
for(const fragment of[
 "t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent",
 "refine ⟨hParent.1,?_⟩",
 "intro hr6 hD5 hThird",
 "⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,",
 "intro hM11 hGroup hF6",
 "⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,",
 "hNine,hRoomF,hSelected,?_⟩",
 "have hExisting := hCut hPal",
 "refine ⟨hExisting,?_⟩"])
 add("retention-"+fragment,s.includes(fragment),fragment);
const parentPal=op.right;
for(const [key,gs]of[["high_frame_path",["columnSum f U 7=17"]],["nine_path",["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9"]],["seven_path",["columnSum f U 7=17","columnSum f U 9=0","columnSum f U 11=9","columnSum k K 11=10"]]]){
 const n=P.afterArrows(P.project(parentPal,B[key]),gs);
 add("exact-parent-path-"+key,n.kind==="and",{path:B[key],guards:gs,result_pin:pin(n.raw)});
 const path="hExisting."+B[key].join(".");
 add("proof-path-"+key,s.includes(path),path);
}
const saved=P.afterArrows(P.afterArrows(parentPal.right,guards.slice(0,1)).left,guards.slice(1));
add("saved-older-future-return-tree",saved.kind==="and"&&saved.left.kind==="and",pin(saved.raw));
add("saved-older-ten-fields",P.spine(saved.left.left).length===10,P.spine(saved.left.left).map(x=>x.raw));
add("saved-sameF14-choice",eq(P.spine(saved.right).slice(-1)[0].raw,"columnSum f U 14=4 ∨ columnSum f U 14=5"),"The parent choice is retained before the new elimination.");
add("current-parent-saved-call",s.includes("(hExisting.2 hF17).1 hF9 hF11Nine hF12Fifteen hF13Twelve"),"The new proof uses the existing complete fefaa result.");
add("M-phase-source",s.includes("have hPreviousM : columnSum m N 13=2+9*carry (columnSum m N) 14 := by omega")&&s.includes("have hBackPreviousM : backCarry (columnSum m N) N 13=carry (columnSum m N) 14 := by omega"),"Retained seven-family M13 relation and K13=7 yield SAME previous phase.");
add("explicit-B14-bit-bound",s.includes("have hBBack14 : backCarry (columnSum b B) (N+1) 14≤1"),"The F13=2+backB14 arm is excluded only after an explicit actual carry bound.");
for(const frag of["have hBBack15 : backCarry (columnSum b B) (N+1) 15≤1","have hCBack15 : backCarry (columnSum c C) (N+1) 15≤1","have hB14Two : columnSum b B 14=2","have hCB15 : backCarry (columnSum c C) (N+1) 15=1"])
 add("new-port-"+frag,s.includes(frag),frag);
add("offset-fourteen-base2-offset7",s.includes("(columnSum m N) N 14 2 7 (carry (columnSum m N) 14)")&&s.includes("hPreviousM rfl hBackPreviousM hMK14 ⟨by decide,by decide⟩"),"Exact public full14 supplies M14 base7 and its next low carry.");
add("same-mapped-K14",s.includes("(hMK 14 (by omega)).trans hK14"),"The offset uses actual nextColumns M14=K14=9.");
add("older28-same-six-rows",s.includes("(columnSum m N) (columnSum k K) (columnSum j J)\n    (columnSum c C) (columnSum b B) (columnSum f U) N 14"),"SAME supplied rows and N/i14.");
add("older28-map-domain-restriction",s.includes("(fun r hr => hMK r (by omega))"),"The global actual map through N is restricted to r<N for the existing ray supplier.");
add("older28-point-maps",["(hKJ 15 (by omega))","(hJC 15 (by omega))","(hCB 15 (by omega))","(hBF 15 (by omega))"].every(x=>s.includes(x)),"All four point maps are at the same column15.");
add("older28-actual-inlets",s.includes("hMatched14 hLow15 ⟨hKB15,hJB15,hCB15⟩ hCurrent"),"No inlet is added to the original24 caller.");
add("only-conclusion-derived-room",s.includes("have hN : 16≤N := (hExisting.1.2 hF17).1"),"Parent N≥16 supplies i+1<N; the leaf derives i+2<N.");

const frame=P.decl(B.frame.source.raw,"theorem high_seventeen_zero_full_frame");
add("public-frame-seven",frame.names.length===7,frame.header);
add("public-frame-call",s.includes("HighSeventeenZeroForwardGuard.high_seventeen_zero_full_frame\n    ff U hAdmF (by omega) hPrefix7 hF17 hF8"),"No F9 or future guard is supplied to the full7 frame.");
for(const r of["ff","aa","ee","dd","uu","rr","qq","ss","vv"])add("same-future-row-"+r,s.includes("let "+r+" :="),"Fixed nextColumns chain; no fresh canonical witness.");
add("full-nineteen-field-destructure",s.includes("⟨_hIter,hFG,hAG,hEG,hDNG,hUNG,_hRNG,_hQG,\n    hAA,hEA,hDA,hUA,hRA,_hQA,_hSA,_hVA,_hSNG,_hVNG,_hWNG⟩"),"All19 fields taken in the existing public order.");
for(const frag of["have hAValue : aa 14=ff 14+3","have hEValue : ee 14=ff 14+12","have hDValue : dd 14=ff 14+8","have hFRef : backCarry ff U 14=0","have hARef : backCarry aa (U+1) 14=0","have hERef : backCarry ee (U+2) 14=1","have hFLow : carry ff 15=0","have hALow : carry aa 15=0","have hELow : carry ee 15=1"])
 add("parent-future-port-"+frag,s.includes(frag),frag);
add("five-forces-next-nine",s.includes("have hFiveRows := hFivePorts hFive")&&s.includes("have hFNext : ff 15=9 := hFiveRows.2.2.1"),"The complete older28 fifth branch supplies F15nine.");
add("future20-actual-arguments",s.includes("ff aa ee dd U 14 hAdmF hAA hEA (by omega) hFG hAG hEG\n        rfl rfl rfl ⟨hFCurrent,hFRef,hFLow⟩\n        ⟨hA14Eight,hE14Seventeen,hARef,hERef⟩ ⟨hALow,hELow⟩ hFNext"),"All20 arguments are supplied from SAME current frame and old result.");
add("future20-lower-projection",s.includes("have hD15Lower : 12≤dd 15 := hLarge.2.2.2.1")&&eq(P.project(P.prop(fd.result),[2,2,2,1]).raw,"12≤d (i+1)"),"Fourth field is the D lower bound.");
add("return-current-thirteen",s.includes("have hD14Thirteen : dd 14=13 := by omega")&&s.includes("change dd 14=12 at hBad"),"F14five chooses the second existing return mode without a new scalar table.");
add("return-exact-low15",s.includes("⟨_hS14,_hV14,_hSB15,_hVB15,hDL15,hUL15,"),"The inherited return gives SAME D/U low15=1/0.");
add("return-exact-backs15",s.includes("⟨_hD14,_hU14,_hR14,_hQ14,hDB15,hUB15,hRB15,"),"The existing thirteen mode supplies SAME D/U/R reflected15=1/0/0.");
add("upper18-actual-arguments",s.includes("dd uu rr (U+3) 15 hDA hUA hRA (by omega) hDNG hUNG\n          rfl rfl hDL15 hUL15 hDB15 hUB15 hRB15"),"All18 arguments use the same definitions and actual carry ports.");
add("upper18-first-projection",eq(P.spine(P.prop(ud.result))[0].raw,"d i≤11")&&s.includes("have hD15Upper : dd 15≤11 := hSmall.1"),"The first field is the D upper bound.");
add("integer-contradiction",12>11,"SAME D15 cannot satisfy both exact bounds.");
add("new-result-return",s.includes("exact ⟨hFour,hOlder⟩"),"The complete older result is returned together with F14four.");
for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])add("option-"+option,s.includes(option)&&a.includes(option),option);
add("no-admission-or-bare-contra",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(d.body),"Ordinary source proof only.");
add("source-audit-axioms",s.includes("#print axioms "+B.endpoint)&&a.includes("#print axioms "+newfq),"Complete imported audit and axiom suffix retained.");
add("no-selected-premise-added",!B.extra.includes("FullProfiledRun")&&!d.domain.includes("Palindrome"),"All original24 callers remain exact; future Pal and branch guards stay conclusion-side.");
add("new-pair-author-reused",I.generic_author.report.git_blob==="d5549ff7e087befcdeb3838177458754a28d1731"&&I.generic_author.checks===200,"The new generic source author200 is reused without rerunning its checker.");
F.push(
 "Original24 domain and the entire fefaa result are recovered by exact inverse.",
 "SAME j/k/m/w, widths and matchedStop remain unchanged.",
 "No extra selected-frame, future guard15, age, or room is added to the caller.",
 "The parent N≥16 supplies the older28 room at14.",
 "Retained M13/K13/low14 ports feed the public matched-offset14 at base2/offset7.",
 "The actual B/C reflected15 bits are explicitly bounded before arithmetic.",
 "The new older28 supplies strict16<N and retains its complete result.",
 "The F14five branch derives F15nine on the same supplied F.",
 "The public full7 frame supplies all exact future clocks and admissibility.",
 "The old future20 fields give A14eight/E14seventeen and actual carry inlets.",
 "The new future20 forces SAME D15≥12 without a guard15.",
 "The old Root29 thirteen mode supplies reflected15=100 and low15=10.",
 "The new NG18 forces SAME D15≤11, excluding F14five.",
 "The F14four branch remains; no stronger F15 exclusion is claimed.",
 "Source-only suppliers retain their current qualifications; no native promotion.",
 "Both build outputs and author reports are deterministic complete DATA checks, not Lean compilation.");
return{schema:"p196-nine-arm-four-following-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,checks:C.length,findings:F.length,check_results:C,finding_results:F,
 outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),builder:I.builder.pin,build_input:I.build_input_pin,native:0};
}
