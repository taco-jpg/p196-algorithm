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
ok("retained-one-three-guards",JSON.stringify(og)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0","columnSumfU11=1"]),og);
ok("same-one-projection",d.body.includes("have hOne := hExisting.1.2 hF17 hF9 hF11One")&&d.body.includes("have hFuture := hOne.1"),B.one_path);
const oc=P.decl(B.same_future_context.source.raw,"theorem "+B.same_future_context.endpoint);let ocResult=P.prop(oc.result);while(ocResult.kind==="arrow")ocResult=ocResult.right;
const renamed=ocResult.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>B.future_renaming[k]);
ok("whole-retained-one-future",eq(one.left.raw,renamed),B.same_future_context.source.pin);
const last=P.project(one.left,Array(8).fill(2)),lf=P.spine(last);
ok("future-last-eleven-fields",lf.length===11,lf.length);
ok("same-one-F12-three-twelve-guard",P.compact(lf[9].left.raw)==="futureF12=3∨futureF12=12",lf[9].left.raw);
const six=P.spine(lf[9].right)[0],sixValues=[...six.raw.matchAll(/futureF 13=(\d+)/g)].map(x=>+x[1]);
ok("exact-six-future-values",JSON.stringify(sixValues)==="[4,5,6,13,14,15]",sixValues);
ok("same-F12three-six-way-projection",d.body.includes("(hThreeTwelveNext (Or.inl hF12Three)).1"),"No extra future coefficient premise.");
const om=P.decl(B.one_matched_context.source.raw,"theorem "+B.one_matched_context.endpoint);
const sub={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const subst=s=>s.replace(/\b(?:m|k|j|c|b|f|i)\b/g,x=>sub[x]);
ok("whole-retained-older-one-result",eq(one.right.raw,subst(om.result)),B.one_matched_context.source.pin);
const of=P.spine(P.prop(om.result).left);
ok("older-one-ten-fields",of.length===10,of.length);
for(const[n,text]of [[1,"m (i+3)=4 ∨ m (i+3)=13"],[4,"carry k (i+4)=1"],[5,"carry j (i+4)=0"],[6,"carry c (i+4)=1"],[7,"carry b (i+4)=0"],[8,"backCarry j (N+1) (i+4)=1"]])ok("retained-older-one-port-"+n,eq(of[n].raw,text),of[n].raw);
const row3=P.spine(of[9].left),row3Expected=["f (i+3)=3","j (i+3)=4","c (i+3)=10","b (i+3)=1","backCarry k (N+1) (i+4)=0","backCarry c (N+1) (i+4)=0","backCarry b (N+1) (i+4)=1"];
ok("same-F12three-seven-row-fields",row3.length===7,row3.length);
for(let n=0;n<7;n++)ok("same-F12three-row-"+n,eq(row3[n].raw,row3Expected[n]),row3[n].raw);
ok("exact-old-one-projection",d.body.includes("hOne.2.1")&&d.body.includes("_hK12,hM12,_hMMatch,_hMLow,hKL13,hJL13,hCL13,hBL13,hJB13,hFour"),"Whole original correlated branch.");
ok("other-F12-branches-disjoint",d.body.includes("rcases hFour with hThree | hFour | hTwelve | hThirteen <;> omega"),[3,4,12,13]);
let ex=P.prop(B.extra);
ok("new-high17-guard",ex.kind==="arrow"&&P.compact(ex.left.raw)==="columnSumfU7=17",ex.left.raw);
ok("new-shared-width15",ex.right.kind==="and"&&P.compact(ex.right.left.raw)==="15≤N",ex.right.left.raw);
let narrow=ex.right.right,ng=[];while(narrow.kind==="arrow"){ng.push(P.compact(narrow.left.raw));narrow=narrow.right;}
ok("new-narrow-three-guards",JSON.stringify(ng)===JSON.stringify(["columnSumfU9=0","columnSumfU11=1","columnSumfU12=3"]),ng);
ok("exact-F13-thirteen-fourteen",P.compact(narrow.raw)==="columnSumfU13=13∨columnSumfU13=14",narrow.raw);
ok("original-stop-width14",d.body.includes("have hStopLower : 7≤matchedStop := hRich.1.1")&&d.body.includes("have hN14 : 14≤N := by omega"),"Original midpoint retained.");
ok("center-width15-derived",d.body.includes("by_cases hEqual : N=14")&&d.body.includes("have hU : U=15 := by omega"),"N14/U15 uses old U=N+1.");
ok("admissible-center-parity-call",d.body.includes("have hEven := hAdmF.2.2.2.2 7 (by omega) (by omega)")&&d.body.includes("rw [hF17] at hEven"),"The original SAME F admissibility supplies center parity.");
ok("center-arithmetic",15-1-7===7&&17%2===1,{width:15,index:7,reflection:15-1-7,coefficient:17,residue:17%2});
ok("Foundation-admissible-center-field",I.foundation.raw.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"),I.foundation.pin);
ok("old-F-admissibility-retained",cur.stopFields.some(x=>x.raw.includes("Admissible U (columnSum f U)")),"No new even-center premise.");

const md=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint),ma=P.decl(B.matched.audit.raw,"example");
ok("older-full29",md.names.length===29,md.names);
ok("older-full29-literal-audit",eq(ma.domain,md.domain)&&eq(ma.result,md.result),pin(ma.header));
ok("older-public-False",md.result==="False",md.result);
const types=Object.fromEntries(md.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const[n,t]of Object.entries({hRoom:"i+1<N",hMPrev:"m (i-1)=4 ∨ m (i-1)=13",hLow:"carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0",hBack:"backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=0 ∧ backCarry b (N+1) i=1",hF:"f i=4 ∨ f i=5"}))ok("older-exact-input-"+n,eq(types[n],t),types[n]);
ok("room14-strict-derived",13+1<15&&d.body.includes("have hN : 15≤N := by"),{index:13,successor:14,min_N:15});
const mcall="HighSeventeenOneThreeSmallNext.high_seventeen_one_three_four_five_impossible\n"+
"      (columnSum m N) (columnSum k K) (columnSum j J)\n"+
"      (columnSum c C) (columnSum b B) (columnSum f U) N 13\n"+
"      hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG\n"+
"      hMKBelow hKJ hJC hCB hBF hM12\n"+
"      ⟨hKL13,hJL13,hCL13,hBL13⟩ ⟨hBack13.1,hJB13,hBack13.2.1,hBack13.2.2⟩ hBad";
ok("older-all29-same-arguments",P.compact(d.body).includes(P.compact(mcall)),md.names);
ok("older-F13-four-five-conditional",d.body.includes("have hSmallImpossible : columnSum f U 13=4 ∨ columnSum f U 13=5 → False"),"No extra actual assumption.");
const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint),ca=P.decl(B.canonical.audit.raw.slice(B.canonical.audit.raw.lastIndexOf("\nexample")+1),"example");
ok("canonical-original7",cd.names.length===7,cd.names);
ok("canonical-full7-literal-audit",eq(ca.domain,cd.domain)&&eq(ca.result,cd.result),pin(ca.header));
let ct=P.prop(cd.result),cg=[];while(ct.kind==="arrow"){cg.push(P.compact(ct.left.raw));ct=ct.right;}
ok("canonical-exact-seven-guards",JSON.stringify(cg)===JSON.stringify(["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9","columnSumfW11=1","columnSumfW12=3"]),cg);
ok("canonical-exact-two-exclusions",P.compact(ct.raw)==="columnSumfW13≠6∧columnSumfW13≠15",ct.raw);
ok("canonical-same-row-call",P.compact(d.body).includes(P.compact(B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10 hF11One hF12Three")),cd.names);
ok("same-prefix7-derived",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"Original six-prefix and nine interval.");
ok("four-five-exclusions-constructed",d.body.includes("exact hSmallImpossible (Or.inl hFour)")&&d.body.includes("exact hSmallImpossible (Or.inr hFive)"),"No supplier proof repeated.");
ok("complete-six-way-final-elimination",d.body.includes("rcases hF13Choice with hFour | hFive | hSix | hThirteen | hFourteen | hFifteen <;> omega")&&JSON.stringify(sixValues.filter(x=>![4,5,6,15].includes(x)))==="[13,14]",{old:sixValues,removed:[4,5,6,15],retained:[13,14]});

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
ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No new native or unsupported tactic.");
for(const text of [
 "Author composition checks only; every new source remains uncompiled.",
 "All24 original caller hypotheses and the complete9f21 parent retract exactly.",
 "The SAME eight canonical witnesses and matchedStop remain unchanged.",
 "The shared high17 conclusion now exposes15≤N without a new actual caller.",
 "At N14 the inherited F width is15 and coefficientF7=17 is an odd center, contradicting the original admissibility parity.",
 "This extra interior room supplies14<N to Root's older29 at index13.",
 "The retained one-arm generic gives M12four/thirteen and exact low/back13 ports under F12three.",
 "The older29 supplier excludes F13four/five without redoing its growing/three-nongrowing argument.",
 "The canonical original7 supplier excludes F13six/fifteen from the SAME future palindrome and current F witness.",
 "Both exclusions are composed with the already retained six-value future set.",
 "The resulting one-three branch retains precisely F13thirteen/fourteen.",
 "The shared width conclusion is outside the finer F9/F11/F12 guards for later SAME-frame reuse.",
 "All seven disjoint F11nine/K11ten successor families remain in the whole parent.",
 "No guard14, chosen tail, alternate predecessor or extra selected-frame premise is introduced.",
 "No old supplier proof, graph, census, DATA producer or native job was rerun.",
 "No host/native/original-provider/ref action occurred; dependency review statuses are not promoted."
])findings.push({text});
return{schema:"p196-high17-one-three-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,older:B.matched.source.pin,canonical:B.canonical.source.pin,native:0};
}