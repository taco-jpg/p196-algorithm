function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,binders,project};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}const eq=(x,y)=>P.compact(x)===P.compact(y);
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
function layout(r){let w=P.prop(r);if(w.kind==="forall")w=w.body;let e=w.right;while(e.kind==="arrow")e=e.right;const f=P.spine(e.body);let st=f.at(-1);while(st.kind==="arrow")st=st.right;const sf=P.spine(st.body);return{whole:w,exists:e,fields:f,stop:st,stopFields:sf,pal:sf.at(-1)};}
function arrows(n){const g=[];while(n.kind==="arrow"){g.push(n.left.raw);n=n.right;}return{guards:g,result:n};}
function aud(s,name){const starts=[...s.matchAll(/(?:^|\n)example\b/g)].map(m=>m.index+(m[0][0]==="\n"?1:0));for(const n of starts){const d=P.decl(s.slice(n),"example");if(d.body.includes(name))return d;}throw Error("missing audit "+name);}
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
const third=arrows(P.project(old.pal.right,B.third_path));
ok("old-third-guards",JSON.stringify(third.guards.map(P.compact))==='["columnSumfU7=17","columnSumfU9=0"]',third.guards);
ok("old-third-exact-path",d.body.includes("hExisting"+B.third_path.map(x=>"."+x).join("")+" hF17 hF9"),B.third_path);
const tf=P.spine(third.result.right);
ok("old-F10-nine",P.compact(tf[0].raw)==="(columnSumfU)(9+1)=9",tf[0].raw);
ok("old-F11-choice",P.compact(tf[1].raw)==="(columnSumfU)(9+2)=1∨(columnSumfU)(9+2)=9",tf[1].raw);
const width=P.project(old.pal.right,B.width_path);
ok("same-inherited-width-path",d.body.includes("have hN15 : 15≤N := (hExisting"+B.width_path.map(x=>"."+x).join("")+" hF17).1"),B.width_path);
ok("same-inherited-width15",width.kind==="arrow"&&eq(width.left.raw,"columnSum f U 7=17")&&eq(width.right.left.raw,"15≤N"),width.raw.slice(0,100));
ok("new16-room-from-reflection",d.body.includes("by_cases hEqual : N=15")&&d.body.includes("have hU : U=16 := by omega")&&d.body.includes("hAdmF.2.2.2.1 7 (by omega)")&&d.body.includes("have hIndex : U-1-7=8 := by omega")&&d.body.includes("rw [hIndex,hF17,hF8] at hSym"),"N15 implies Fwidth16 and mirror7=8; F7seventeen contradicts F8zero.");
ok("strict-room-arithmetic",9+6<16&&13+2<16&&13+1<17,{N_min:16,U_min:17,nine_room:15,one_room:15,future_point:14});
const ex=P.prop(B.extra),ef=P.spine(ex.right);
ok("new-width-conclusion",eq(ex.left.raw,"columnSum f U 7=17")&&eq(ef[0].raw,"16≤N"),ef[0].raw);
const nx=arrows(ef[1]),ox=arrows(ef[2]);
ok("nine-conclusion-only-guards",JSON.stringify(nx.guards.map(P.compact))==='["columnSumfU9=0","columnSumfU11=9","columnSumfU12=14"]',nx.guards);
ok("nine-exact-new-result",eq(nx.result.raw,"columnSum f U 13≠4 ∧ (columnSum f U 13=11 ∨ columnSum f U 13=12 ∨ columnSum f U 13=13)"),nx.result.raw);
ok("one-conclusion-only-guards",JSON.stringify(ox.guards.map(P.compact))==='["columnSumfU9=0","columnSumfU11=1","columnSumfU12=4","columnSumfU13=4"]',ox.guards);
ok("one-exact-new-result",eq(ox.result.raw,"columnSum f U 14≠2 ∧ columnSum f U 14≠4 ∧ (columnSum f U 14=11 ∨ columnSum f U 14=13)"),ox.result.raw);
const oldCut=arrows(P.project(old.pal.right,B.nine_cut_path)),oldCutFields=P.spine(oldCut.result);
ok("retained-nine-cut-path",d.body.includes("hExisting"+B.nine_cut_path.map(x=>"."+x).join("")+" hF17 hF9 hF11Nine hF12Fourteen"),B.nine_cut_path);
ok("retained-nine-four-value-set",eq(oldCutFields[2].raw,"columnSum f U 13=4 ∨ columnSum f U 13=11 ∨ columnSum f U 13=12 ∨ columnSum f U 13=13"),oldCutFields[2].raw);
const nr=arrows(P.project(old.pal.right,B.nine_path)),nd=P.decl(B.nine_future_context.source.raw,"theorem "+B.nine_future_context.endpoint),nres=arrows(P.prop(nd.result)).result;
const rename=s=>s.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>B.future_renaming[k]);
ok("nine-future-exact-retained-result",eq(nr.result.left.raw,rename(nres.raw)),B.nine_future_context.source.pin);
ok("nine-future-same-path",d.body.includes("hExisting"+B.nine_path.map(x=>"."+x).join("")+" hF17 hF9 hF11Nine")&&d.body.includes("have hFuture := hFutureRecord.1"),B.nine_path);
const nf=P.spine(nres),last=P.spine(P.project(nres,Array(8).fill(2)));
ok("future-all19-fields",nf.length===19,nf.length);
ok("future-last-eleven",last.length===11,last.length);
const lExpected=["7≤a 13","a 13≤9","11≤e 13","e 13≤14","backCarry a (W+1) 13=0","backCarry e (W+2) 13=1","carry a 14=0","carry e 14=1","carry ff 14=backCarry ff W 13"];
for(let n=0;n<lExpected.length;n++)ok("future-last-port-"+n,eq(last[n].raw,lExpected[n]),last[n].raw);
ok("future-fourteen-equations",eq(last[9].left.raw,"ff 12=14")&&eq(last[9].right.right.raw,"a 13=d 13 ∧ e 13=d 13+4 ∧ ff 13+5=d 13+9*backCarry ff W 13"),last[9].right.right.raw);
ok("same-fourteenth-result-projection",d.body.includes("(hFourteenNext hF12Fourteen).2")&&d.body.includes("have hD13 : dd 13=9 := by omega")&&d.body.includes("have hFBack13 : backCarry ff U 13=0 := by omega"),"F13four and7<=A13=D13<=9 force D13nine/backF13zero.");
const ret=P.project(nf[6],[2,2,1]),retFields=P.spine(ret),modes=retFields[9];
ok("nine-return-ten-fields",retFields.length===10,retFields.length);
ok("five-mode-Q12three",eq(P.spine(modes.left)[3].raw,"q 12=3"),P.spine(modes.left)[3].raw);
ok("six-mode-Q12twelve",eq(P.spine(modes.right)[3].raw,"q 12=12"),P.spine(modes.right)[3].raw);
const phase=P.spine(nf[7]);
ok("future-phase-seven-fields",phase.length===7,phase.length);
ok("phase-three-guard",eq(phase[5].left.raw,"q 12=3"),phase[5].left.raw);
ok("phase-twelve-guard",eq(phase[6].left.raw,"q 12=12"),phase[6].left.raw);
function disj(n){return n.kind==="or"?[...disj(n.left),...disj(n.right)]:[n];}
const p3=P.spine(phase[5].right),p12=P.spine(phase[6].right),r3=disj(p3[2]),r12=disj(p12[2]);
ok("phase-four-three-case-count",r3.length===4&&r12.length===3,{three:r3.length,twelve:r12.length});
const dValues3=[7,8,8,9],back3=[0,0,1,0],dValues12=[10,11,11];
for(let n=0;n<r3.length;n++){const f=P.spine(r3[n]);ok("phase-three-D13-"+n,eq(f[0].raw,"d 13="+dValues3[n]),f[0].raw);ok("phase-three-Dback14-"+n,eq(f[5].raw,"backCarry d N 14="+back3[n]),f[5].raw);}
for(let n=0;n<r12.length;n++)ok("phase-twelve-D13-"+n,eq(P.spine(r12[n])[0].raw,"d 13="+dValues12[n]),P.spine(r12[n])[0].raw);
ok("unique-D13nine-backzero",dValues3.map((x,i)=>[x,back3[i]]).filter(x=>x[0]===9).every(x=>x[1]===0)&&dValues12.every(x=>x>9),"Exact seven retained profiles, not a new census.");
ok("correct-five-six-mode-projection",d.body.includes("hThree hFive.2.2.2.1")&&d.body.includes("hTwelve hSix.2.2.2.1")&&d.body.includes("exact hD.2.2.2.2.2.1"),"The fourth profile has Dback14 as field6.");
for(const n of [7,8])ok("explicit-D13-index-"+n,d.body.includes("change dd 13="+n+" at hValue"),"Typed normalization before omega.");
ok("explicit-D13-lower-index",d.body.includes("change 10≤dd 13 at hLower"),"No unnormalized arithmetic atom.");
ok("D14-bound-from-actual-back",d.body.includes("back_column_equation dd (U+3) 14 hDAdm.2.2.2.1 (by omega)")&&d.body.includes("backOutput dd (U+3) 14≤9")&&d.body.includes("have hD14 : dd 14≤9 := by omega"),"Dback14zero and nonnegative back15 bound the SAME D14.");

const initName="actual_high_seventeen_double_zero_initial_growth",init=P.decl(B.canonical.source.raw,"theorem "+initName),ia=aud(B.canonical.audit.raw,initName),initR=arrows(P.prop(init.result));
ok("initial-original-seven",init.names.length===7,init.names);
ok("initial-full-literal-audit",eq(init.domain,ia.domain)&&eq(init.result,ia.result),pin(ia.header));
ok("initial-three-conditional-guards",JSON.stringify(initR.guards.map(P.compact))==='["columnSumfW7=17","columnSumfW8=0","columnSumfW9=0"]',initR.guards);
const iff=P.spine(initR.result);
ok("initial-fourteen-fields",iff.length===14,iff.length);
for(const[n,t]of [[1,"carry ff W=1"],[2,"carry a (W+1)=1"],[3,"carry e (W+2)=1"],[4,"Admissible (W+1) a"],[5,"Admissible (W+2) e"],[6,"Admissible (W+3) d"]])ok("initial-exact-growth-field-"+n,eq(iff[n].raw,t),iff[n].raw);
ok("initial-same-canonical-call",P.compact(d.body).includes(P.compact(initName+" t U f (by omega) hf (by omega) hPrefix7 hF17 hF8 hF9")),init.names);
const future=P.decl(B.nine_future.source.raw,"theorem "+B.nine_future.endpoint),fa=P.decl(B.nine_future.audit.raw,"example");
ok("future-full20",future.names.length===20,future.names);
ok("future-full20-audit",eq(future.domain,fa.domain)&&eq(future.result,fa.result),pin(fa.header));
const futureTypes=Object.fromEntries(future.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const[n,t]of Object.entries({hRoom:"i+1<L",hCurrent:"f i=4 ∧ backCarry f L i=0 ∧ carry f (i+1)=0",hAEPrevious:"a i=9 ∧ e i=13 ∧ backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1",hNextLow:"carry a (i+1)=0 ∧ carry e (i+1)=1",hDNext:"d (i+1)≤9"}))ok("future20-input-"+n,eq(futureTypes[n],t),futureTypes[n]);
const fcall=B.nine_future.endpoint+" ff aa ee dd U 13 hAdmF hAA hEA (by omega) hFG hAG hEG rfl rfl rfl ⟨hFourValue,hFBack13,hFL14⟩ ⟨hA13,hE13,hARef,hERef⟩ ⟨hAL,hEL⟩ hD14";
ok("future20-complete-same-arguments",P.compact(d.body).includes(P.compact(fcall)),future.names);
ok("future-next-choice",eq(P.prop(future.result).left.raw,"f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=10"),P.prop(future.result).left.raw);
const older=P.decl(B.nine_older.source.raw,"theorem "+B.nine_older.endpoint),oa=P.decl(B.nine_older.audit.raw,"example");
ok("older-full35",older.names.length===35,older.names);
ok("older-full35-literal-audit",eq(older.domain,oa.domain)&&eq(older.result,oa.result),pin(oa.header));
const olderTypes=Object.fromEntries(older.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
ok("older-last-room",eq(olderTypes.hRoomLast,"i+6<N"),olderTypes.hRoomLast);
ok("older-final-conditional-cut",eq(P.prop(older.result).right.raw,"f (i+2)=9 → f (i+3)=14 → f (i+4)=4 → 5≤f (i+5) ∧ f (i+5)≠10"),P.prop(older.result).right.raw);
const ncall=B.nine_older.endpoint+" (columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) N 9 hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG hMKBelow hKJ hJC hCB hBF hM8 ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩ hF9 (Or.inl hF10) (Or.inr hF11) (by omega) (by omega) (by omega) (by omega)";
ok("older35-all-same-arguments",P.compact(d.body).includes(P.compact(ncall)),older.names);
ok("nine4-final-complement",d.body.includes("have hOlderCut := hOlder.2 hF11Nine hF12Fourteen hFour")&&d.body.includes("rcases hF14Choice with hZero | hOne | hTen <;> omega")&&d.body.includes("rcases hFourValues with hFour | hEleven | hTwelve | hThirteen <;> omega"),{future:[0,1,10],older_min:5,older_ne:10,remaining:[11,12,13]});

const one=arrows(P.project(old.pal.right,B.one_path));
ok("retained-one-guards",JSON.stringify(one.guards.map(P.compact))==='["columnSumfU7=17","columnSumfU9=0","columnSumfU11=1"]',one.guards);
ok("same-one-projection",d.body.includes("have hOne := hExisting"+B.one_path.map(x=>"."+x).join("")+" hF17 hF9 hF11One"),B.one_path);
const om=P.decl(B.one_matched_context.source.raw,"theorem "+B.one_matched_context.endpoint);
const sub={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"},subst=s=>s.replace(/\b(?:m|k|j|c|b|f|i)\b/g,x=>sub[x]);
ok("whole-retained-older-one-result",eq(one.result.right.raw,subst(om.result)),B.one_matched_context.source.pin);
const of=P.spine(P.prop(om.result).left);
ok("older-one-ten-fields",of.length===10,of.length);
for(const[n,t]of [[1,"m (i+3)=4 ∨ m (i+3)=13"],[4,"carry k (i+4)=1"],[5,"carry j (i+4)=0"],[6,"carry c (i+4)=1"],[7,"carry b (i+4)=0"],[8,"backCarry j (N+1) (i+4)=1"]])ok("older-one-port-"+n,eq(of[n].raw,t),of[n].raw);
const row4=P.spine(of[9].right.left),expected=["f (i+3)=4","j (i+3)=4","c (i+3)=10","b (i+3)=2","backCarry k (N+1) (i+4)=0","backCarry c (N+1) (i+4)=1","backCarry b (N+1) (i+4)=0"];
ok("same-F12four-seven-fields",row4.length===7,row4.length);
for(let n=0;n<7;n++)ok("same-F12four-row-"+n,eq(row4[n].raw,expected[n]),row4[n].raw);
ok("same-older-one-projection",d.body.includes("hOne.2.1")&&d.body.includes("_hK12,hM12,_hMMatch,_hMLow,hKL13,hJL13,hCL13,hBL13,hJB13,hFour"),"SAME original M12 and all ports.");
const oneOld=P.decl(B.one_older.source.raw,"theorem "+B.one_older.endpoint),oneAudit=P.decl(B.one_older.audit.raw,"example");
ok("one-older-full30",oneOld.names.length===30,oneOld.names);
ok("one-older-full30-literal-audit",eq(oneOld.domain,oneAudit.domain)&&eq(oneOld.result,oneAudit.result),pin(oneAudit.header));
const ot=Object.fromEntries(oneOld.groups.flatMap(g=>g.names.map(n=>[n,g.type])));
for(const[n,t]of Object.entries({hRoom:"i+2<N",hMK:"∀ r, r<N+1 → nextColumns m N r=k r",hMPrev:"m (i-1)=4 ∨ m (i-1)=13",hLow:"carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0",hBack:"backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0",hF:"f i=4",hNextF:"f (i+1)=2 ∨ f (i+1)=4"}))ok("one30-exact-input-"+n,eq(ot[n],t),ot[n]);
ok("one30-conclusion",oneOld.result==="False",oneOld.result);
const ocall=B.one_older.endpoint+" (columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) N 13 hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hM12 ⟨hKL13,hJL13,hCL13,hBL13⟩ ⟨hBack13.1,hJB13,hBack13.2.1,hBack13.2.2⟩ hF13Four hSmall";
ok("one30-all-same-arguments-inclusive-map",P.compact(d.body).includes(P.compact(ocall)),oneOld.names);
const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint),ca=aud(B.canonical.audit.raw,B.canonical.endpoint),cr=arrows(P.prop(cd.result));
ok("canonical-original7",cd.names.length===7,cd.names);
ok("canonical-literal-full7",eq(cd.domain,ca.domain)&&eq(cd.result,ca.result),pin(ca.header));
ok("canonical-exact-eight-guards",JSON.stringify(cr.guards.map(P.compact))==='["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9","columnSumfW11=1","columnSumfW12=4","columnSumfW13=4∨columnSumfW13=13"]',cr.guards);
ok("canonical-F14-four-value-set",eq(cr.result.raw,"columnSum f W 14=2 ∨ columnSum f W 14=4 ∨ columnSum f W 14=11 ∨ columnSum f W 14=13"),cr.result.raw);
const ccall=B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10 hF11One hF12Four (Or.inl hF13Four)";
ok("canonical-same-seven-callers-and-guards",P.compact(d.body).includes(P.compact(ccall)),cd.names);
ok("one-four-exact-final-restriction",d.body.includes("refine ⟨hNotTwo,hNotFour,?_⟩")&&d.body.includes("rcases hF14 with hTwo | hFour | hEleven | hThirteen <;> omega"),{before:[2,4,11,13],removed:[2,4],after:[11,13]});
ok("same-prefix7-derived",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"Original six-prefix and nine interval.");
ok("single-width-time-prefix",d.body.split("DecimalWidthGrowth.numeric196_width_bounds t").length===2,"Literal canonical frame appears once.");
ok("same-time-derived",d.body.includes("have hLZ : L=Z")&&d.body.includes("have ht : 8≤t := by omega"),"Original current canonical width.");
ok("literal-canonical-frame",d.body.includes(B.canonical_frame),pin(B.canonical_frame));
for(const name of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])ok("literal-private-helper-"+name,block(O.source.raw,"private theorem "+name)===block(B.literal_helpers,"private theorem "+name),pin(block(B.literal_helpers,"private theorem "+name)));
ok("exact-five-helper-count",(O.source.raw.match(/private theorem /g)||[]).length===5,"No new scalar or transport proof.");
for(const tag of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"])ok("same-frame-"+tag,B.canonical_frame.includes("have "+tag+" ")||B.canonical_frame.includes("have "+tag+" :"),tag);
ok("inclusive-actual-M-map",B.canonical_frame.includes("have hMK : ∀ i, i<N+1")&&d.body.includes("hMK hKJ hJC hCB hBF hM12"),"Root30 includes r=N.");
ok("interior-restriction-only-for35",d.body.includes("have hMKBelow : ∀ i, i<N")&&d.body.includes("exact hMK i (by omega)")&&d.body.includes("hMKBelow hKJ hJC hCB hBF hM8"),"No substitute predecessor.");
ok("all-seven-nine-families-retained",cur.pal.right.left.raw.includes("columnSum k K 11=10 →")&&cur.pal.right.left.raw.includes("(columnSum b B) (9+4)=16")&&cur.pal.right.left.raw.includes("(columnSum b B) (9+4)=6"),"Whole inherited result remains.");
ok("one-and-unrelated-cuts-retained",cur.pal.right.left.raw.includes("columnSum f U 13≠13")&&cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →")&&cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"Previous one13 exclusion, lower11 and cut8 stay.");
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,nine_older_source:B.nine_older.source,nine_older_audit:B.nine_older.audit,nine_future_source:B.nine_future.source,nine_future_audit:B.nine_future.audit,one_older_source:B.one_older.source,one_older_audit:B.one_older.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit,old_nine_source:B.nine_future_context.source,old_one_source:B.one_matched_context.source,foundation:I.foundation}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
const peer=JSON.parse(B.one_older.independent_review.raw);
ok("one30-peer-current-pins",peer.current.source.git_blob===B.one_older.source.pin.git_blob&&peer.current.audit.git_blob===B.one_older.audit.pin.git_blob&&peer.check_count===699,peer.current);
ok("zero-ray-qualified-pending",peer.provenance.zero_ray_native_status==="PENDING_FROZEN177_NOT_ADMITTED",peer.provenance.zero_ray_native_status);
ok("fixed-options",O.source.raw.includes(B.settings),pin(B.settings));
ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No unsupported or native tactic.");
for(const text of [
"Author composition checks only; all new sources remain uncompiled.",
"The complete f0ce original24 parent and expanded audit retract exactly.",
"The SAME eight canonical witnesses and matchedStop are retained.",
"Future Palindrome and F7/F9/F11/F12/F13 restrictions remain conclusion-side.",
"Existing15<=N and actual width16 symmetry yield the new internal16<=N.",
"The exact older35 at index9 receives every original map and phase, with internal15<N.",
"The retained nineteen-field future record is reused without regenerating its seven profiles.",
"F13four implies A13=D13nine,E13thirteen,backF13zero and lowF14zero.",
"The retained Q12three/twelve cases force Dback14zero when D13nine.",
"Foundation's actual reflected column equation bounds D14 by nine.",
"New future20 gives F14zero/one/ten; older35 gives at leastfive and notten, excluding F13four.",
"The remaining nine-arm F13 values are eleven,twelve,thirteen.",
"The one-arm SAME older M12four/thirteen and all low13/back13 bits are preserved.",
"Root's exact original7 supplies F14two/four/eleven/thirteen under F13four.",
"The new Root30 receives the boundary-inclusive actual M-to-K map, including r=N.",
"That conditional contradiction removes F14two/four, leavingeleven/thirteen.",
"The five local canonical helpers and complete adjacent-row frame are literal reuse.",
"Zero-rayad3d remains source-reviewed/pendingnative177; no dependency is promoted.",
"No extra guard14, arbitrary tail, alternate witness, census or old producer is introduced.",
"No host/native/original-provider/ref action occurred."
])findings.push({text});
return{schema:"p196-high17-next-cuts-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,nine_older:B.nine_older.source.pin,nine_future:B.nine_future.source.pin,one_older:B.one_older.source.pin,canonical:B.canonical.source.pin,native:0};
}