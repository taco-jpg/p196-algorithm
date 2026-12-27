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
ok("typed-matched-F10-projection",d.body.includes("hOldThird.2.1")&&d.body.includes("intro hF17 hF9 hF11One"),"SAME F10 projection; F11one is an explicit conclusion-side guard.");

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
ok("canonical-six-guards",JSON.stringify(guards)===JSON.stringify(["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9","columnSumfW11=1"]),guards);
const inst=cr.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>B.renaming[k]);
ok("canonical-whole-result-renaming",P.compact(inst)===P.compact(B.canonical_instantiated),{renaming:B.renaming,result:pin(inst)});
ok("future-width-no-capture",B.renaming.N==="futureWidth"&&inst.includes("let futureWidth := U+3")&&!/\blet N\b/.test(inst),"Actual older N remains distinct.");
ok("future-rows-no-capture",["a","e","d","u","r","q","s","v"].every(n=>B.renaming[n].startsWith("future")),"All local future names are distinct from the original callers.");
let ex=P.prop(B.extra);const eg=[];while(ex.kind==="arrow"){eg.push(P.compact(ex.left.raw));ex=ex.right;}
ok("actual-three-conclusion-guards",JSON.stringify(eg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0","columnSumfU11=1"]),eg);
ok("whole-future-result-exposed",P.compact(ex.left.raw)===P.compact(inst),pin(ex.left.raw));
const ca=P.decl(B.canonical.audit.raw.slice(B.canonical.audit.raw.lastIndexOf("\nexample")+1),"example");
ok("canonical-literal-audit",P.compact(ca.domain)===P.compact(cd.domain)&&P.compact(ca.result)===P.compact(cd.result),pin(ca.header));
ok("canonical-audit-all7",P.compact(ca.body).includes(P.compact(B.canonical.module+"."+B.canonical.endpoint+" "+cd.names.join(" "))),cd.names);
ok("canonical-same-seven-and-six-guards",P.compact(d.body).includes(P.compact(B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10 hF11One")),cd.names);
const previous=P.project(cr,[2,2,2,2,2,2,1]),pf=P.spine(previous),last=P.project(cr,Array(8).fill(2)),lf=P.spine(last);
ok("previous-group-five-fields",pf.length===5,pf.map(x=>x.raw));
ok("previous-F11one-four-F12-values",P.compact(pf[3].raw)==="ff11=1→ff12=3∨ff12=4∨ff12=12∨ff12=13",pf[3].raw);
ok("previous-group-exact-projection",d.body.includes("have hFuturePrevious := hFuture.2.2.2.2.2.2.1")&&d.body.includes("_hWidth,_hOldPorts,_hNinePorts,hF12One,_hF12Nine"),"The same canonical result supplies F12.");
ok("F12-choice-no-new-caller",d.body.includes("columnSum f U 12=12 ∨ columnSum f U 12=13 := hF12One hF11One"),"All four initial candidates are derived.");
ok("future-last-eleven-fields",lf.length===11,lf.map(x=>x.raw));
ok("future-last-exact-projection",d.body.includes("have hFutureLast := hFuture"+".2".repeat(8)),"Eight right projections.");
ok("future-three-twelve-guard",P.compact(lf[9].left.raw)==="ff12=3∨ff12=12",lf[9].left.raw);
ok("future-four-thirteen-guard",P.compact(lf[10].left.raw)==="ff12=4∨ff12=13",lf[10].left.raw);
const valsA=[...P.spine(lf[9].right)[0].raw.matchAll(/ff 13=(\d+)/g)].map(x=>+x[1]),valsB=[...P.spine(lf[10].right)[0].raw.matchAll(/ff 13=(\d+)/g)].map(x=>+x[1]);
ok("future-first-six-values",JSON.stringify(valsA)===JSON.stringify([4,5,6,13,14,15]),valsA);
ok("future-second-four-values",JSON.stringify(valsB)===JSON.stringify([4,5,13,14]),valsB);
ok("every-future-value-at-least-four",[...valsA,...valsB].every(x=>4<=x),{first:valsA,second:valsB});
for(const [name,call]of [["three","hThreeTwelveNext (Or.inl hThree)"],["four","hFourThirteenNext (Or.inl hFour)"],["twelve","hThreeTwelveNext (Or.inr hTwelve)"],["thirteen","hFourThirteenNext (Or.inr hThirteen)"]])
 ok("same-F12-case-to-F13-lower-"+name,d.body.includes("have hValues := ("+call+").1"),call);
ok("F13-lower-derived",d.body.includes("have hF13Lower : 4≤columnSum f U 13 := by"),"No additional actual premise or tail.");
const gd=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint),ga=P.decl(B.matched.audit.raw,"example");
ok("matched-full33",gd.names.length===33,gd.names);
ok("matched-literal-audit",P.compact(ga.domain)===P.compact(gd.domain)&&P.compact(ga.result)===P.compact(gd.result),pin(ga.header));
ok("matched-audit-all33",P.compact(ga.body).includes(P.compact(B.matched.module+"."+B.matched.endpoint+" "+gd.names.join(" "))),gd.names);
ok("matched-room-thirteen",gd.groups.find(x=>x.names.includes("hRoom")).type==="i+4<N","No extra width beyond the supplied actual midpoint.");
ok("matched-F11one-guard",gd.groups.find(x=>x.names.includes("hThird")).type==="f (i+2)=1",gd.groups.find(x=>x.names.includes("hThird")).raw);
ok("matched-four-F12-candidates",P.compact(gd.groups.find(x=>x.names.includes("hFourth")).type)==="f(i+3)=3∨f(i+3)=4∨f(i+3)=12∨f(i+3)=13",gd.groups.find(x=>x.names.includes("hFourth")).raw);
ok("matched-F13-lower-input",P.compact(gd.groups.at(-1).type)==="4≤f(i+4)",gd.groups.at(-1).raw);
const substitutions={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const gi=gd.result.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,x=>Object.prototype.hasOwnProperty.call(substitutions,x)?substitutions[x]:x);
ok("complete-generic-result-instantiation",P.compact(gi)===P.compact(B.generic_instantiated),{substitutions,result:pin(gi)});
ok("complete-generic-result-exposed",P.compact(ex.right.raw)===P.compact(gi),pin(ex.right.raw));
const call=`HighSeventeenOneTwelfthSmall.high_seventeen_one_twelfth_small
    (columnSum m N) (columnSum k K) (columnSum j J)
    (columnSum c C) (columnSum b B) (columnSum f U) N 9
    hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG
    hMKBelow hKJ hJC hCB hBF hM8
    ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩
    hF9 (Or.inl hF10) hF11One hF12Choice hF13Lower`;
ok("all33-same-actual-arguments",P.compact(d.body).includes(P.compact(call)),gd.names);
ok("same-stop-derived-room",d.body.includes("have hStopLower : 7≤matchedStop := hRich.1.1")&&d.body.includes("have hN : 14≤N := by omega"),"At i=9,13<N follows directly; no additional width symmetry lemma is needed here.");
ok("same-time-derived",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have hLZ : L=Z")&&d.body.includes("have ht : 8≤t := by omega"),"Original current canonical width.");
ok("same-canonical-frame-copy",d.body.includes(B.canonical_frame),pin(B.canonical_frame));
for(const name of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])
 ok("literal-private-helper-"+name,block(O.source.raw,"private theorem "+name)===block(B.literal_helpers,"private theorem "+name),pin(block(B.literal_helpers,"private theorem "+name)));
ok("exact-five-helper-count",(O.source.raw.match(/private theorem /g)||[]).length===5,"No new scalar helper.");
for(const tag of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"])
 ok("original-actual-frame-"+tag,B.canonical_frame.includes("have "+tag+" ")||B.canonical_frame.includes("have "+tag+" :"),tag);
ok("same-growing-map-restriction",d.body.includes("have hMKBelow : ∀ i, i<N")&&d.body.includes("exact hMK i (by omega)"),"No new predecessor witness.");
ok("same-prefix-from-nine-interval",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"Original SAME F first six and retained interval.");
const result=P.prop(gd.result);
ok("whole-older-ports-retained",result.kind==="and"&&result.left.raw.includes("m (i+3)=4 ∨ m (i+3)=13")&&result.left.raw.includes("backCarry j (N+1) (i+4)=1"),pin(result.left.raw));
ok("F12-three-or-four-exposed",P.compact(result.right.raw)==="f(i+3)=3∨f(i+3)=4",result.right.raw);
ok("whole-F11nine-thirteenth-parent-retained",cur.pal.right.left.raw.includes("columnSum f U 12=14 → columnSum k K 11=10")&&cur.pal.right.left.raw.includes("(columnSum m N) (9+4)=0 ∨ (columnSum m N) (9+4)=9"),"The immediately preceding exclusive nine-arm result remains.");
ok("whole-lower11-parent-retained",cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →"),"Unrelated lower11 history retained.");
ok("whole-cut8-parent-retained",cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"Cut8 history retained.");
ok("previous-canonical-public-sequence",B.canonical.source.raw.includes(I.previous_canonical.raw.slice(I.previous_canonical.raw.indexOf("theorem actual_high_seventeen_zero_guard_profiles"),I.previous_canonical.raw.lastIndexOf("\nend "))),"All prior canonical declarations are byte-identical.");
for(const [n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit,generic_source:B.matched.source,generic_audit:B.matched.audit,previous_canonical:I.previous_canonical}))
 ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-settings",O.source.raw.includes(B.settings),pin(B.settings));
ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No unsupported tactic or native evaluation.");
for(const text of [
"Author composition checks only; all new sources remain uncompiled.",
"The entire latest1982 actual24 result and expanded audit retract exactly.",
"All24 caller hypotheses, original eight witnesses and matchedStop are unchanged.",
"The new implication is confined to retained Pal/F7=17/F9=0/F11=1; the completed F11=9 branch remains intact.",
"Same high history supplies F8=0,F10=9,M8=6/15 and the eight ninth K/J/C/B carry ports.",
"Root's canonical seven-caller source supplies the entire future corridor, initial F12four-way choice and exact F13 sets.",
"Every listed future F13 value is at least4, so the matched generic's lower-bound premise is derived internally.",
"Root's full33 matched source is called at original i=9 with the same actual five row maps.",
"The original stop lower bound and midpoint imply14≤N and13<N without a new actual assumption.",
"The new result retains all older K12/M12 and carry fields, while F12 narrows to3/4.",
"Both M12=4/13 and all inherited M8 phases survive.",
"Future local aliases avoid capture of the current d/e/a rows and older N.",
"The prior F11nine thirteenth intersection, lower11 corner and cut8 reductions remain available unchanged.",
"No Root scalar supplier proof, graph, census or saved DATA producer was replayed.",
"New dependency statuses are not promoted to independently verified or native-admitted.",
"No host/native/original-provider/ref action occurred."
])findings.push({text});
return{schema:"p196-high17-one-small-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,canonical:B.canonical.source.pin,matched:B.matched.source.pin,native:0};
}