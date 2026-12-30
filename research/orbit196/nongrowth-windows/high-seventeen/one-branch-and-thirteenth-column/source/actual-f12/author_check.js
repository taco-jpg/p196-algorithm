function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,binders,project};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
function layout(r){let w=P.prop(r);if(w.kind==="forall")w=w.body;let e=w.right;while(e.kind==="arrow")e=e.right;const f=P.spine(e.body);let st=f.at(-1);while(st.kind==="arrow")st=st.right;const sf=P.spine(st.body);return{whole:w,exists:e,fields:f,stop:st,stopFields:sf,pal:sf.at(-1)};}
const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),pa=P.decl(B.parent.audit.raw,"example"),da=P.decl(O.audit.raw,"example");
for(const[n,f]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(f.raw)[k]===f.pin[k]),f.pin);
ok("original24-domain",d.names.length===24&&P.compact(d.domain)===P.compact(p.domain),d.names);
const oldAB=P.prop(pa.result),newAB=P.prop(da.result),auditNames=P.binders(newAB.binders).names;
ok("audit24-domain",auditNames.length===24&&P.compact(newAB.binders)===P.compact(oldAB.binders),auditNames);
ok("source-header-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,{old:pin(p.header),current:pin(d.header)});
const inv=O.audit.raw.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(B.module+"."+B.endpoint).join(B.parent.module+"."+B.parent.endpoint).replace(B.auditNewPal,B.auditOldPal);
ok("whole-audit-inverse",inv===B.parent.audit.raw,pin(inv));
ok("source-proof-exact",P.compact(d.body)===P.compact(B.proof),pin(d.body));
const old=layout(p.result),cur=layout(d.result),oldA=layout(pa.result),curA=layout(da.result);
ok("whole-old-left",cur.whole.left.raw===old.whole.left.raw,pin(old.whole.left.raw));
ok("same-eight-witnesses",cur.exists.binders===old.exists.binders,old.exists.binders);
for(let k=0;k<11;k++)ok("same-original-field-"+k,cur.fields[k].raw===old.fields[k].raw,pin(old.fields[k].raw));
ok("same-stop-binder",cur.stop.binders===old.stop.binders,old.stop.binders);
for(let k=0;k<7;k++)ok("same-stop-field-"+k,cur.stopFields[k].raw===old.stopFields[k].raw,pin(old.stopFields[k].raw));
ok("same-palindrome-antecedent",cur.pal.left.raw===old.pal.left.raw,cur.pal.left.raw);
ok("whole-old-palindrome-result",P.compact(cur.pal.right.left.raw)===P.compact(old.pal.right.raw),pin(old.pal.right.raw));
ok("new-source-conclusion",P.compact(cur.pal.right.right.raw)===P.compact(B.extra),B.extra);
ok("new-expanded-audit-conclusion",P.compact(curA.pal.right.right.raw)===P.compact(B.extra),pin(curA.pal.right.right.raw));

const args=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
ok("whole-parent-call",P.compact(d.body).includes(P.compact(B.parent.endpoint+" "+args.join(" "))),args);
ok("same-constructor-fields",d.body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩")&&d.body.includes("hNine,hRoomF,hSelected,?_⟩"),"all original witnesses and cut");
const high=P.project(old.pal.right,B.high_frame_path);
ok("same-high17-projection",d.body.includes("hExisting"+B.high_frame_path.map(x=>"."+x).join("")+" hF17"),B.high_frame_path);
ok("old-high17-guard",high.kind==="arrow"&&P.compact(high.left.raw)==="columnSumfU7=17",high.left.raw);
ok("old-F8-zero",P.compact(P.spine(high.right)[0].raw)==="columnSumfU8=0",P.spine(high.right)[0].raw);
let third=P.project(old.pal.right,B.third_path);const tg=[];while(third.kind==="arrow"){tg.push(P.compact(third.left.raw));third=third.right;}
ok("same-third-two-guards",JSON.stringify(tg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0"]),tg);
ok("same-third-projection",d.body.includes("hExisting"+B.third_path.map(x=>"."+x).join("")+" hF17 hF9"),B.third_path);
const mf=P.spine(third.right);
ok("retained-F10-nine",P.compact(mf[0].raw)==="(columnSumfU)(9+1)=9",mf[0].raw);
ok("retained-F11-one-nine",P.compact(mf[1].raw)==="(columnSumfU)(9+2)=1∨(columnSumfU)(9+2)=9",mf[1].raw);
ok("typed-matched-projections",d.body.includes("hOldThird.2.1")&&d.body.includes("hOldThird.2.2.1"),"Definitional numeral reduction9+1/9+2; SAME folded F.");

const highFields=P.spine(high.right),highExpected=[
"columnSum f U 8=0","columnSum k K 8=9","columnSum j J 8=9","columnSum c C 8=9","columnSum b B 8=9",
"(columnSum m N 8=6 ∨ columnSum m N 8=15)",
"carry (columnSum k K) 9=0","carry (columnSum j J) 9=1","carry (columnSum c C) 9=0","carry (columnSum b B) 9=1",
"backCarry (columnSum k K) (N+1) 9=1","backCarry (columnSum j J) (N+1) 9=0","backCarry (columnSum c C) (N+1) 9=1","backCarry (columnSum b B) (N+1) 9=1"];
ok("whole-fourteen-field-high-frame",highFields.length===14,highFields.length);
for(let n=0;n<14;n++)ok("retained-high-field-"+n,P.compact(highFields[n].raw)===P.compact(P.prop(highExpected[n]).raw),highFields[n].raw);
const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint);
ok("canonical-full7",cd.names.length===7,cd.names);
let cr=P.prop(cd.result);const guards=[];while(cr.kind==="arrow"){guards.push(P.compact(cr.left.raw));cr=cr.right;}
ok("all-six-canonical-conclusion-guards",JSON.stringify(guards)===JSON.stringify(["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9","columnSumfW11=1∨columnSumfW11=9"]),guards);
const inst=cr.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>B.renaming[k]);
ok("whole-canonical-result-renaming",P.compact(inst)===P.compact(B.canonical_instantiated),{renaming:B.renaming,whole_result:pin(inst)});
ok("future-width-capture-avoidance",B.renaming.N==="futureWidth"&&inst.includes("let futureWidth := U+3")&&!/\blet N\b/.test(inst),"The older N is never reused for the future width.");
ok("future-row-capture-avoidance",["a","e","d","u","r","q","s","v"].every(n=>B.renaming[n].startsWith("future")),"All local future rows retain distinct names.");
let ex=P.prop(B.extra);const exg=[];while(ex.kind==="arrow"){exg.push(P.compact(ex.left.raw));ex=ex.right;}
ok("new-two-branch-guards-only",JSON.stringify(exg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0"]),exg);
ok("complete-canonical-result-exposed",P.compact(ex.left.raw)===P.compact(inst),pin(ex.left.raw));
const ca=P.decl(B.canonical.audit.raw.slice(B.canonical.audit.raw.lastIndexOf("\nexample")+1),"example");
ok("canonical-literal-full7-audit",P.compact(ca.domain)===P.compact(cd.domain)&&P.compact(ca.result)===P.compact(cd.result),pin(ca.header));
ok("canonical-audit-seven-applied",ca.body.includes(B.canonical.module+"."+B.canonical.endpoint+" "+cd.names.join(" ")),cd.names);
ok("canonical-all7-and6guards",P.compact(d.body).includes(P.compact(B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10 hF11")),cd.names);
const cf=P.spine(cr);
ok("canonical-ten-result-fields",cf.length===10,cf.length);
ok("canonical-F11nine-F12fourteen-fifteen",P.compact(cf[9].raw)==="ff11=9→ff12=14∨ff12=15",cf[9].raw);
ok("canonical-ninth-right-projection",d.body.includes("hFuture"+".2".repeat(9)+" hF11Nine"),"Last field of the ten-part right-associated result.");
ok("F12-choice-exposed-without-domain-promotion",ex.right.kind==="arrow"&&P.compact(ex.right.left.raw)==="columnSumfU11=9"&&P.compact(ex.right.right.left.raw)==="columnSumfU12=14∨columnSumfU12=15",ex.right.left.raw);
ok("both-original-F11-arms-survive",cf[8].raw.includes("ff 11=1")&&cf[9].raw.includes("ff 11=9")&&ex.left.raw.includes("futureF 11=1"),"Only the new older classification is conditional on F11=9.");

const gd=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint),ga=P.decl(B.matched.audit.raw,"example");
ok("generic-full32",gd.names.length===32,gd.names);
ok("generic-literal-full32-audit",P.compact(ga.domain)===P.compact(gd.domain)&&P.compact(ga.result)===P.compact(gd.result),pin(ga.header));
ok("generic-audit-all32-applied",P.compact(ga.body).includes(P.compact(B.matched.module+"."+B.matched.endpoint+" "+gd.names.join(" "))),gd.names);
const gr=P.prop(gd.result);let gn=gr.right;const gg=[];while(gn.kind==="arrow"){gg.push(gn.left.raw);gn=gn.right;}
ok("generic-three-conclusion-guards",JSON.stringify(gg)===JSON.stringify(["f (i+2)=9","13≤f (i+3)","f (i+3)≤16"]),gg);
const substitutions={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const gi=gn.raw.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,x=>Object.prototype.hasOwnProperty.call(substitutions,x)?substitutions[x]:x);
ok("complete-new-older-result-instantiation",P.compact(gi)===P.compact(B.generic_instantiated),{substitutions,result:pin(gi)});
ok("complete-new-older-result-exposed",P.compact(ex.right.right.right.raw)===P.compact(gi),pin(ex.right.right.right.raw));
const call=`HighSeventeenNineTwelfthMatched.high_seventeen_nine_twelfth_matched
    (columnSum m N) (columnSum k K) (columnSum j J)
    (columnSum c C) (columnSum b B) (columnSum f U) N 9
    hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG
    hMKBelow hKJ hJC hCB hBF hM8
    ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩
    hF9 (Or.inl hF10) (Or.inr hF11) (by omega)`;
ok("complete-generic32-call",P.compact(d.body).includes(P.compact(call)),{parameters:gd.names,instantiation:"i=9; M/K/J/C/B/F are the original columnSum rows."});
ok("generic-room-next-is-original32last",gd.groups.at(-1).raw==="(hRoomNext : i+3<N)",gd.groups.at(-1).raw);
ok("room-derived-from-same-stop",d.body.includes("have hStopLower : 7≤matchedStop := hRich.1.1")&&d.body.includes("have hN : 14≤N := by omega"),"7≤matchedStop and retained2*matchedStop≤N imply14≤N, hence12<N.");
ok("age-derived-from-current-canonical",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have hLZ : L=Z")&&d.body.includes("have ht : 8≤t := by omega"),"No actual-time hypothesis added.");
ok("generic-lower-upper-solved-internally",d.body.includes("have hF12Lower : 13≤columnSum f U 12")&&d.body.includes("have hF12Upper : columnSum f U 12≤16")&&(d.body.match(/rcases hF12Choice with hFourteen \| hFifteen/g)||[]).length===2,"Both F12=14/15 choices discharge the generic guard.");
ok("generic-final-implication-used-exactly",d.body.includes("exact ⟨hF12Choice,hMatched.2 hF11Nine hF12Lower hF12Upper⟩"),"No change to the complete older classification.");
ok("canonical-frame-literal",d.body.includes(B.canonical_frame),pin(B.canonical_frame));
for(const name of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])
 ok("literal-private-helper-"+name,block(O.source.raw,"private theorem "+name)===block(B.literal_helpers,"private theorem "+name),pin(block(B.literal_helpers,"private theorem "+name)));
ok("five-helper-inventory",(O.source.raw.match(/private theorem /g)||[]).length===5,"Exactly the five old canonical helpers.");
ok("same-M-map-below-width",d.body.includes("have hMKBelow : ∀ i, i<N")&&d.body.includes("exact hMK i (by omega)"),"No reflected or new hypothetical row is substituted.");
ok("prefix-seven-from-original-six",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"Original SAME F prefix and nine interval.");
for(const tag of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"])
 ok("actual-frame-supplies-"+tag,B.canonical_frame.includes("have "+tag+" ")||B.canonical_frame.includes("have "+tag+" :"),tag);
const cls=P.spine(gn);ok("generic-fixed-K9-fourteen",P.compact(cls[0].raw)==="ki=14",cls[0].raw);
ok("generic-exact-two-surviving-profiles",cls[1].kind==="or"&&P.compact(cls[1].left.raw).startsWith("k(i+2)=10∧")&&P.compact(cls[1].right.raw).startsWith("k(i+2)=11∧"),"K11=9 is absent; K11=10/11 remain.");
for(const [n,s] of [["small-M-both","m (i+3)=5 ∨ m (i+3)=14"],["large-M-both","m (i+3)=9 ∨ m (i+3)=18"],["large-M-nine-correlation","m (i+3)=9 → m (i+2)=6"],["small-after-back-complement","backCarry c (N+1) (i+4)+backCarry b (N+1) (i+4)=1"],["large-after-back-complement","backCarry j (N+1) (i+4)+backCarry b (N+1) (i+4)=1"]])
 ok("retained-correlation-"+n,gn.raw.includes(s),s);
ok("whole-lower-eleven-eighteen-preserved",cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →"),"The latest lower11 attachment remains in the exact parent.");
ok("whole-cut8-three-four-preserved",cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"The unrelated cut8 result remains.");
ok("whole-canonical-previous-declarations",B.canonical.source.raw.includes(I.previous_canonical.raw.slice(I.previous_canonical.raw.indexOf("theorem actual_high_seventeen_zero_guard_profiles"),I.previous_canonical.raw.lastIndexOf("\nend "))),"The canonical extension preserves all earlier public bodies in order.");
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit,generic_source:B.matched.source,generic_audit:B.matched.audit,previous_canonical:I.previous_canonical}))
 ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-settings",O.source.raw.includes(B.settings),pin(B.settings));
ok("ordinary-source-proof",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No placeholder, unsupported tactic or native evaluation.");
for(const text of [
"Author composition checks only; source-only and uncompiled.",
"The entire latest actual24 source and expanded audit retract to the exact parent.",
"All24 original callers, the eight older witnesses and matchedStop remain identical.",
"The new result is inside the retained future-palindrome implication and preserves the explicit F7=17/F9=0 guards.",
"Existing high history supplies the same F8=0,M8=6/15 and all eight K/J/C/B ninth carry ports.",
"Existing third-column history supplies F10=9 and both F11=1/9 alternatives.",
"The new canonical seven-caller theorem is applied only to the original f,U,t and returns its entire S11/S12/F12 record.",
"Future local aliases are renamed to avoid capturing older N or current actual rows.",
"F11=9 gives F12=14/15; the interval13..16 is derived internally.",
"The full32 older supplier is applied at i=9 to the same original M/K/J/C/B/F rows, preserving both M phases and every outgoing carry.",
"The original matchedStop lower bound and midpoint imply14≤N and the new12<N room without a caller assumption.",
"Only the five literal canonical helper declarations and existing adjacent-frame proof are reused.",
"The new classification excludes the inherited K11=9 profile and retains exact K11=10/11 profiles; it does not assert actual occurrence.",
"Both actual source-only suppliers remain pending their designated independent/native stages; no admission is promoted here.",
"No saved arithmetic producer, graph, census or supplier proof was rerun.",
"No host/native/original-provider/ref action occurred."
])findings.push({text});
return{schema:"p196-high17-twelfth-matched-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,canonical:B.canonical.source.pin,matched:B.matched.source.pin,native:0};
}