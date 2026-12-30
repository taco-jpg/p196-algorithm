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

const width=P.project(old.pal.right,B.width_path);
ok("retained-width-path",JSON.stringify(B.width_path)==="[2]"&&d.body.includes("have hN : 15≤N := (hExisting.2 hF17).1"),B.width_path);
ok("retained-width-guard",width.kind==="arrow"&&P.compact(width.left.raw)==="columnSumfU7=17",width.left.raw);
ok("retained-width15",width.right.kind==="and"&&P.compact(width.right.left.raw)==="15≤N",width.right.left.raw);
ok("strict-room-from-parent-width",9+5<15,"The generic14<N premise follows from the existing15≤N.");
let future=P.project(old.pal.right,B.future_path),fg=[];
while(future.kind==="arrow"){fg.push(P.compact(future.left.raw));future=future.right;}
ok("retained-nine-future-guards",JSON.stringify(fg)==='["columnSumfU7=17","columnSumfU9=0","columnSumfU11=9"]',fg);
ok("exact-nine-future-path",d.body.includes("hExisting"+B.future_path.map(x=>"."+x).join("")+" hF17 hF9 hF11Nine")&&d.body.includes("have hFuture := hNinePrevious.1"),B.future_path);
const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint);let cresult=P.prop(cd.result);while(cresult.kind==="arrow")cresult=cresult.right;
const renamed=cresult.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,x=>B.future_renaming[x]);
ok("whole-retained-nine-future",eq(future.left.raw,renamed),B.canonical.source.pin);
ok("no-new-canonical-call",!d.body.includes(B.canonical.endpoint),"The existing same-row result is projected.");
const last=P.project(future.left,Array(8).fill(2)),lf=P.spine(last);
ok("future-final-eleven-fields",lf.length===11,lf.length);
ok("fourteen-future-guard",P.compact(lf[9].left.raw)==="futureF12=14",lf[9].left.raw);
const choice=P.spine(lf[9].right)[0],values=[...choice.raw.matchAll(/futureF 13=(\d+)/g)].map(x=>+x[1]);
ok("inherited-six-value-set",JSON.stringify(values)==="[2,3,4,11,12,13]",values);
ok("exact-six-value-projection",d.body.includes("(hFourteenNext hF12Fourteen).1"),"No new future coefficient assumption.");
let ex=P.prop(B.extra),guards=[];while(ex.kind==="arrow"){guards.push(P.compact(ex.left.raw));ex=ex.right;}
ok("new-four-conclusion-side-guards",JSON.stringify(guards)==='["columnSumfU7=17","columnSumfU9=0","columnSumfU11=9","columnSumfU12=14"]',guards);
const out=P.spine(ex);
ok("new-three-result-fields",out.length===3,out.length);
ok("new-not-two",P.compact(out[0].raw)==="columnSumfU13≠2",out[0].raw);
ok("new-not-three",P.compact(out[1].raw)==="columnSumfU13≠3",out[1].raw);
ok("new-four-value-set",P.compact(out[2].raw)==="columnSumfU13=4∨columnSumfU13=11∨columnSumfU13=12∨columnSumfU13=13",out[2].raw);
const md=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint),ma=P.decl(B.matched.audit.raw,"example");
ok("generic-full34",md.names.length===34,md.names);
ok("generic-full34-literal-audit",eq(md.domain,ma.domain)&&eq(md.result,ma.result),pin(ma.header));
const mt=Object.fromEntries(md.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const[n,t]of Object.entries({
 hRoom:"i+2<N",hRoomNext:"i+3<N",hRoomAfter:"i+4<N",hRoomFar:"i+5<N",
 hMPrev:"m (i-1)=6 ∨ m (i-1)=15",
 hLow:"carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1",
 hBack:"backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1",
 hF:"f i=0",hNext:"f (i+1)=9 ∨ f (i+1)=18",hThird:"f (i+2)=0 ∨ f (i+2)=1 ∨ f (i+2)=9"
}))ok("generic-exact-input-"+n,eq(mt[n],t),mt[n]);
const conclusion=P.prop(md.result).right;
ok("generic-new-conclusion",eq(conclusion.raw,"f (i+2)=9 → f (i+3)=14 → f (i+4)≠2 ∧ f (i+4)≠3"),conclusion.raw);
const call="HighSeventeenFourteenSmallThirteenth.high_seventeen_fourteen_thirteenth_not_two_three\n"+
"    (columnSum m N) (columnSum k K) (columnSum j J)\n"+
"    (columnSum c C) (columnSum b B) (columnSum f U) N 9\n"+
"    hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG\n"+
"    hMKBelow hKJ hJC hCB hBF hM8\n"+
"    ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩\n"+
"    hF9 (Or.inl hF10) (Or.inr hF11) (by omega) (by omega) (by omega)";
ok("all34-same-row-arguments",P.compact(d.body).includes(P.compact(call)),md.names);
ok("exact-generic-conclusion-use",d.body.includes("have hNotSmall := hNew.2 hF11Nine hF12Fourteen"),"No extra K11 hypothesis.");
ok("both-negations-retained",d.body.includes("refine ⟨hNotSmall.1,hNotSmall.2,?_⟩"),"Complete supplier exclusions.");
ok("complete-six-value-elimination",d.body.includes("rcases hF13Choice with hTwo | hThree | hFour | hEleven | hTwelve | hThirteen <;> omega")&&JSON.stringify(values.filter(x=>![2,3].includes(x)))==="[4,11,12,13]",{before:values,removed:[2,3],after:[4,11,12,13]});
ok("no-new-width-parity-proof",!d.body.includes("hAdmF.2.2.2.2"),"The existing15≤N is reused.");

ok("same-time-derived",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have hLZ : L=Z")&&d.body.includes("have ht : 8≤t := by omega"),"Original current canonical width.");
ok("literal-canonical-frame",d.body.includes(B.canonical_frame),pin(B.canonical_frame));
for(const name of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])ok("literal-private-helper-"+name,block(O.source.raw,"private theorem "+name)===block(B.literal_helpers,"private theorem "+name),pin(block(B.literal_helpers,"private theorem "+name)));
ok("exact-five-helper-count",(O.source.raw.match(/private theorem /g)||[]).length===5,"No new scalar or transport proof.");
for(const tag of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"])ok("same-frame-"+tag,B.canonical_frame.includes("have "+tag+" ")||B.canonical_frame.includes("have "+tag+" :"),tag);
ok("same-M-map-restriction",d.body.includes("have hMKBelow : ∀ i, i<N")&&d.body.includes("exact hMK i (by omega)"),"No replacement predecessor.");
ok("all-seven-nine-arm-families-retained",cur.pal.right.left.raw.includes("columnSum k K 11=10 →")&&cur.pal.right.left.raw.includes("(columnSum b B) (9+4)=16")&&cur.pal.right.left.raw.includes("(columnSum b B) (9+4)=6"),"Entire new9f21 result remains.");
ok("lower11-and-cut8-retained",cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →")&&cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"Unrelated histories retained.");
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,generic_source:B.matched.source,generic_audit:B.matched.audit,context_source:B.canonical.source,context_audit:B.canonical.audit,foundation:I.foundation}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-options",O.source.raw.includes(B.settings),pin(B.settings));
ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No unproved or native tactic.");
ok("single-width-prefix",d.body.split("DecimalWidthGrowth.numeric196_width_bounds t").length===2,"Duplicate setup removed before author execution.");
const history=I.correction;
ok("proof-prefix-history",history.inverse_exact&&history.types_unchanged&&history.native===0,"Original draft source/input pins retained.");
ok("audit-unchanged-by-prefix-correction",history.prior.outputs.audit.git_blob===O.audit.pin.git_blob,O.audit.pin);
ok("generic-author-only-status",I.generic_author.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&I.generic_author.source.git_blob===B.matched.source.pin.git_blob,{checks:I.generic_author.checks_passed,independent:false,native:0});
for(const text of [
"Author composition checks only; all new sources remain uncompiled.",
"The entire441af original24 parent retracts exactly, including its shared15≤N conclusion.",
"The SAME eight canonical witnesses and matchedStop remain unchanged.",
"Future Palindrome and the F7/F9/F11/F12 restrictions remain conclusion-side.",
"The already retained nine-arm future result gives the complete six-value F13 set.",
"The new full34 generic result uses the same M/K/J/C/B/F maps and existing carry ports.",
"Its only stronger generic room is14<N, supplied by the parent's15≤N without a new actual caller.",
"No K11 branch selection or replacement predecessor is assumed.",
"The full generic result retains both F13 exclusions; the actual conclusion retains4,11,12,13.",
"Both M wrap phases and all F12fifteen and one-arm alternatives remain in the complete parent.",
"The five private canonical helpers and all five actual maps are literal retained bodies.",
"One duplicated width/time setup block was removed; the unchanged audit and complete draft pins are recorded.",
"The separate generic34 author report is an author source check, not independent approval or native evidence.",
"No old proof, census, graph, DATA producer, host/native/original-provider/ref action was rerun.",
"Unrelated lower11 and cut8 histories remain available through the exact parent.",
"The source and complete expanded audit are byte-bound and separately retained."
])findings.push({text});
return{schema:"p196-high17-fourteen-small-thirteenth-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,generic:B.matched.source.pin,native:0};
}
