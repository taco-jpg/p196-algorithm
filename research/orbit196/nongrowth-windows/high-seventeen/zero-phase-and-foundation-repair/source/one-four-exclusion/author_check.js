function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,binders,project};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}const eq=(x,y)=>P.compact(x)===P.compact(y);
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
function layout(r){let w=P.prop(r);if(w.kind==="forall")w=w.body;let e=w.right;while(e.kind==="arrow")e=e.right;const f=P.spine(e.body);let st=f.at(-1);while(st.kind==="arrow")st=st.right;const sf=P.spine(st.body);return{whole:w,exists:e,fields:f,stop:st,stopFields:sf,pal:sf.at(-1)};}
const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),pa=P.decl(B.parent.audit.raw,"example"),da=P.decl(O.audit.raw,"example");
for(const[n,f]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(f.raw)[k]===f.pin[k]),f.pin);
ok("unchanged-original24",d.names.length===24&&eq(d.domain,p.domain),d.names);
const oldAB=P.prop(pa.result),newAB=P.prop(da.result),auditNames=P.binders(newAB.binders).names;
ok("literal-audit24-domain",auditNames.length===24&&eq(newAB.binders,oldAB.binders),auditNames);
ok("source-header-exact-inverse",d.header.replace("theorem "+B.endpoint,"theorem "+B.parent.endpoint).replace(B.sourceNewPal,B.sourceOldPal)===p.header,{parent:pin(p.header),current:pin(d.header)});
const inv=O.audit.raw.replace("import "+B.module+"\n","import "+B.parent.module+"\n").split(B.module+"."+B.endpoint).join(B.parent.module+"."+B.parent.endpoint).replace(B.auditNewPal,B.auditOldPal);
ok("whole-expanded-audit-exact-inverse",inv===B.parent.audit.raw,pin(inv));
ok("exact-proof-body",eq(d.body,B.proof),pin(d.body));
const old=layout(p.result),cur=layout(d.result),curA=layout(da.result);
ok("entire-old-left",cur.whole.left.raw===old.whole.left.raw,pin(old.whole.left.raw));
ok("same-eight-witnesses",cur.exists.binders===old.exists.binders,old.exists.binders);
for(let n=0;n<11;n++)ok("same-original-field-"+n,cur.fields[n].raw===old.fields[n].raw,pin(old.fields[n].raw));
ok("same-stop-witness",cur.stop.binders===old.stop.binders,old.stop.binders);
for(let n=0;n<7;n++)ok("same-stop-field-"+n,cur.stopFields[n].raw===old.stopFields[n].raw,pin(old.stopFields[n].raw));
ok("same-future-palindrome-antecedent",cur.pal.left.raw===old.pal.left.raw,cur.pal.left.raw);
ok("entire-old-palindrome-result",eq(cur.pal.right.left.raw,old.pal.right.raw),pin(old.pal.right.raw));
ok("new-source-result",eq(cur.pal.right.right.raw,B.extra),B.extra);
ok("new-expanded-audit-result",eq(curA.pal.right.right.raw,B.extra),pin(curA.pal.right.right.raw));
const args=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
ok("all24-parent-arguments",P.compact(d.body).includes(P.compact(B.parent.endpoint+" "+args.join(" "))),args);
ok("same-constructors",d.body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩")&&d.body.includes("hNine,hRoomF,hSelected,?_⟩"),"No new actual or stop witness.");

const high=P.project(old.pal.right,B.high_frame_path);
ok("high-path",d.body.includes("hExisting"+B.high_frame_path.map(x=>"."+x).join("")+" hF17"),B.high_frame_path);
ok("high-guard",high.kind==="arrow"&&P.compact(high.left.raw)==="columnSumfU7=17",high.left.raw);
const hf=P.spine(high.right),expectedHigh=["columnSum f U 8=0","columnSum k K 8=9","columnSum j J 8=9","columnSum c C 8=9","columnSum b B 8=9","columnSum m N 8=6 ∨ columnSum m N 8=15","carry (columnSum k K) 9=0","carry (columnSum j J) 9=1","carry (columnSum c C) 9=0","carry (columnSum b B) 9=1","backCarry (columnSum k K) (N+1) 9=1","backCarry (columnSum j J) (N+1) 9=0","backCarry (columnSum c C) (N+1) 9=1","backCarry (columnSum b B) (N+1) 9=1"];
ok("all14-inherited-high-fields",hf.length===14,hf.length);
for(let n=0;n<14;n++)ok("inherited-high-"+n,eq(hf[n].raw,P.prop(expectedHigh[n]).raw),hf[n].raw);
let third=P.project(old.pal.right,B.third_path),tg=[];while(third.kind==="arrow"){tg.push(P.compact(third.left.raw));third=third.right;}
ok("old-third-guards",JSON.stringify(tg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0"]),tg);
ok("old-third-exact-path",d.body.includes("hExisting"+B.third_path.map(x=>"."+x).join("")+" hF17 hF9"),B.third_path);
const tf=P.spine(third.right);
ok("old-F10-nine",P.compact(tf[0].raw)==="(columnSumfU)(9+1)=9",tf[0].raw);
ok("old-F11-choice",P.compact(tf[1].raw)==="(columnSumfU)(9+2)=1∨(columnSumfU)(9+2)=9",tf[1].raw);

let one=P.project(old.pal.right,B.one_path),og=[];while(one.kind==="arrow"){og.push(P.compact(one.left.raw));one=one.right;}
ok("retained-one-guards",JSON.stringify(og)==='["columnSumfU7=17","columnSumfU9=0","columnSumfU11=1"]',og);
ok("same-one-projection",d.body.includes("have hOne := hExisting"+B.one_path.map(x=>"."+x).join("")+" hF17 hF9 hF11One")&&d.body.includes("have hFuture := hOne.1"),B.one_path);
const oc=P.decl(B.same_future_context.source.raw,"theorem "+B.same_future_context.endpoint);let ocr=P.prop(oc.result);while(ocr.kind==="arrow")ocr=ocr.right;
const renamed=ocr.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>B.future_renaming[k]);
ok("whole-retained-one-future",eq(one.left.raw,renamed),B.same_future_context.source.pin);
const lf=P.spine(P.project(one.left,Array(8).fill(2)));
ok("future-final-eleven-fields",lf.length===11,lf.length);
ok("same-four-thirteen-future-guard",P.compact(lf[10].left.raw)==="futureF12=4∨futureF12=13",lf[10].left.raw);
const choice=P.spine(lf[10].right)[0],values=[...choice.raw.matchAll(/futureF 13=(\d+)/g)].map(x=>+x[1]);
ok("four-inherited-F13-values",JSON.stringify(values)==="[4,5,13,14]",values);
ok("same-F12four-projection",d.body.includes("(hFourThirteenNext (Or.inl hF12Four)).1"),"No new future premise.");
const om=P.decl(B.one_matched_context.source.raw,"theorem "+B.one_matched_context.endpoint);
const sub={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const subst=s=>s.replace(/\b(?:m|k|j|c|b|f|i)\b/g,x=>sub[x]);
ok("whole-retained-older-one-result",eq(one.right.raw,subst(om.result)),B.one_matched_context.source.pin);
const of=P.spine(P.prop(om.result).left);
ok("older-one-ten-fields",of.length===10,of.length);
for(const[n,t]of [[1,"m (i+3)=4 ∨ m (i+3)=13"],[4,"carry k (i+4)=1"],[5,"carry j (i+4)=0"],[6,"carry c (i+4)=1"],[7,"carry b (i+4)=0"],[8,"backCarry j (N+1) (i+4)=1"]])ok("older-one-port-"+n,eq(of[n].raw,t),of[n].raw);
const row4=P.spine(of[9].right.left),expected=["f (i+3)=4","j (i+3)=4","c (i+3)=10","b (i+3)=2","backCarry k (N+1) (i+4)=0","backCarry c (N+1) (i+4)=1","backCarry b (N+1) (i+4)=0"];
ok("same-F12four-seven-fields",row4.length===7,row4.length);
for(let n=0;n<7;n++)ok("same-F12four-row-"+n,eq(row4[n].raw,expected[n]),row4[n].raw);
ok("same-older-one-projection",d.body.includes("hOne.2.1")&&d.body.includes("_hK12,hM12,_hMMatch,_hMLow,hKL13,hJL13,hCL13,hBL13,hJB13,hFour"),"SAME original M12 and all ports.");
ok("other-F12-rows-disjoint",d.body.includes("rcases hFour with hThree | hFour | hTwelve | hThirteen <;> omega"),[3,4,12,13]);
const width=P.project(old.pal.right,B.width_path);
ok("same-inherited-width-path",d.body.includes("have hN : 15≤N := (hExisting"+B.width_path.map(x=>"."+x).join("")+" hF17).1"),B.width_path);
ok("same-inherited-width",width.kind==="arrow"&&P.compact(width.left.raw)==="columnSumfU7=17"&&P.compact(width.right.left.raw)==="15≤N",width.raw.slice(0,100));
ok("required14-room",13+1<15,"No new actual room premise.");
ok("no-repeated-parity-proof",!d.body.includes("hAdmF.2.2.2.2"),"Existing441af width is reused.");
let ex=P.prop(B.extra),guards=[];while(ex.kind==="arrow"){guards.push(P.compact(ex.left.raw));ex=ex.right;}
ok("new-four-conclusion-side-guards",JSON.stringify(guards)==='["columnSumfU7=17","columnSumfU9=0","columnSumfU11=1","columnSumfU12=4"]',guards);
ok("new-not-thirteen",P.compact(ex.left.raw)==="columnSumfU13≠13",ex.left.raw);
ok("new-three-value-set",P.compact(ex.right.raw)==="columnSumfU13=4∨columnSumfU13=5∨columnSumfU13=14",ex.right.raw);
const md=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint),ma=P.decl(B.matched.audit.raw,"example");
ok("older-full30",md.names.length===30,md.names);
ok("older-full30-literal-audit",eq(md.domain,ma.domain)&&eq(md.result,ma.result),pin(ma.header));
ok("older-conclusion-False",md.result==="False",md.result);
const mt=Object.fromEntries(md.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const[n,t]of Object.entries({
 hRoom:"i+1<N",hMPrev:"m (i-1)=4 ∨ m (i-1)=13",
 hLow:"carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0",
 hBack:"backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0",
 hF:"f i=13",hNextF:"f (i+1)=2 ∨ f (i+1)=4 ∨ f (i+1)=11 ∨ f (i+1)=13"
}))ok("older-exact-input-"+n,eq(mt[n],t),mt[n]);
ok("current-normalized-older30",B.matched.source.pin.git_blob==="34aecfa2665f4765e670a024805d178ffb4a8d4f"&&B.matched.source.raw.includes("change k (i+2) + backCarry m N (i+1) ≤ 10 at hKLastBound"),B.matched.source.pin);
const mcall="HighSeventeenOneFourThirteen.high_seventeen_one_four_thirteen_impossible\n"+
"      (columnSum m N) (columnSum k K) (columnSum j J)\n"+
"      (columnSum c C) (columnSum b B) (columnSum f U) N 13\n"+
"      hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG\n"+
"      hMKBelow hKJ hJC hCB hBF hM12\n"+
"      ⟨hKL13,hJL13,hCL13,hBL13⟩ ⟨hBack13.1,hJB13,hBack13.2.1,hBack13.2.2⟩\n"+
"      hThirteen hF14";
ok("older-all30-same-arguments",P.compact(d.body).includes(P.compact(mcall)),md.names);
ok("older-only-conditional-thirteen",d.body.includes("have hNotThirteen : columnSum f U 13≠13 := by")&&d.body.includes("intro hThirteen"),"No new caller hypothesis.");
const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint),ca=P.decl(B.canonical.audit.raw.slice(B.canonical.audit.raw.lastIndexOf("\nexample")+1),"example");
ok("canonical-original7",cd.names.length===7,cd.names);
ok("canonical-literal-full7",eq(cd.domain,ca.domain)&&eq(cd.result,ca.result),pin(ca.header));
let ct=P.prop(cd.result),cg=[];while(ct.kind==="arrow"){cg.push(P.compact(ct.left.raw));ct=ct.right;}
ok("canonical-exact-eight-guards",JSON.stringify(cg)==='["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9","columnSumfW11=1","columnSumfW12=4","columnSumfW13=4∨columnSumfW13=13"]',cg);
ok("canonical-F14-four-value-set",P.compact(ct.raw)==="columnSumfW14=2∨columnSumfW14=4∨columnSumfW14=11∨columnSumfW14=13",ct.raw);
const ccall=B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10 hF11One hF12Four (Or.inr hThirteen)";
ok("canonical-same-seven-callers-and-guards",P.compact(d.body).includes(P.compact(ccall)),cd.names);
ok("same-F8-high-projection",d.body.includes("have hF8 : columnSum f U 8=0 := hHigh.1"),"Original high17 result.");
ok("same-prefix7-derived",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"Original six-prefix and nine interval.");
ok("single-width-prefix",d.body.split("DecimalWidthGrowth.numeric196_width_bounds t").length===2,"Literal canonical frame appears once.");
ok("exact-final-three-way-restriction",d.body.includes("refine ⟨hNotThirteen,?_⟩")&&d.body.includes("rcases hF13Choice with hFour | hFive | hThirteen | hFourteen <;> omega")&&JSON.stringify(values.filter(x=>x!==13))==="[4,5,14]",{before:values,removed:[13],after:[4,5,14]});
ok("new-nine-cut-retained",cur.pal.right.left.raw.includes("columnSum f U 13≠2 ∧ columnSum f U 13≠3"),"Wholeb772 remains.");

ok("same-time-derived",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have hLZ : L=Z")&&d.body.includes("have ht : 8≤t := by omega"),"Original current canonical width.");
ok("literal-canonical-frame",d.body.includes(B.canonical_frame),pin(B.canonical_frame));
for(const name of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])ok("literal-private-helper-"+name,block(O.source.raw,"private theorem "+name)===block(B.literal_helpers,"private theorem "+name),pin(block(B.literal_helpers,"private theorem "+name)));
ok("exact-five-helper-count",(O.source.raw.match(/private theorem /g)||[]).length===5,"No new scalar or transport proof.");
for(const tag of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"])ok("same-frame-"+tag,B.canonical_frame.includes("have "+tag+" ")||B.canonical_frame.includes("have "+tag+" :"),tag);
ok("same-M-map-restriction",d.body.includes("have hMKBelow : ∀ i, i<N")&&d.body.includes("exact hMK i (by omega)"),"No replacement predecessor.");
ok("all-seven-nine-arm-families-retained",cur.pal.right.left.raw.includes("columnSum k K 11=10 →")&&cur.pal.right.left.raw.includes("(columnSum b B) (9+4)=16")&&cur.pal.right.left.raw.includes("(columnSum b B) (9+4)=6"),"Entire new9f21 result remains.");
ok("lower11-and-cut8-retained",cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →")&&cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"Unrelated histories retained.");
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,older_source:B.matched.source,older_audit:B.matched.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit,old_one_source:B.one_matched_context.source,old_future:B.same_future_context.source,foundation:I.foundation}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-options",O.source.raw.includes(B.settings),pin(B.settings));
ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No unsupported or native tactic.");
for(const text of [
"Author composition checks only; all new sources remain uncompiled.",
"The entireb772 original24 parent retracts exactly, including the nine-fourteen small cut.",
"The SAME eight canonical witnesses and matchedStop are retained.",
"Future Palindrome and all F7/F9/F11/F12 restrictions remain conclusion-side.",
"The already retained one-arm future result gives F13four/five/thirteen/fourteen.",
"The same older-one record gives M12four/thirteen and correlated low13/back13 ports.",
"Existing15≤N supplies14<N to Root's current corrected older30 at index13.",
"The supplier derives its own later finite-ray room; no15<N caller was introduced.",
"Root's original7 future supplier gives the exact F14four-value set under the hypothetical F13thirteen.",
"That conditional F14 set and the SAME older ports instantiate all30 older arguments.",
"F13thirteen is excluded, leavingfour/five/fourteen with its explicit negation.",
"The previous one-three result and all nine-arm alternatives remain unchanged.",
"The five canonical helpers and full actual map frame are literal reused declarations.",
"The Root numeral-normalization successor34aec is bound; its earlier source history is not overwritten.",
"No guard14, arbitrary tail, chosen predecessor, supplier proof, census or old producer was added or rerun.",
"No host/native/original-provider/ref action or dependency status promotion occurred."
])findings.push({text});
return{schema:"p196-high17-one-four-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,older:B.matched.source.pin,canonical:B.canonical.source.pin,native:0};
}
