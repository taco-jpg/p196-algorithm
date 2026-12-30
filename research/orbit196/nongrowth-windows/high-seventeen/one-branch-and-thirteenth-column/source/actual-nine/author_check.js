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
let cr=P.prop(cd.result);const cg=[];while(cr.kind==="arrow"){cg.push(P.compact(cr.left.raw));cr=cr.right;}
ok("canonical-six-conclusion-guards",JSON.stringify(cg)===JSON.stringify(["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9","columnSumfW11=9"]),cg);
const inst=cr.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>B.renaming[k]);
ok("complete-future-renaming",P.compact(inst)===P.compact(B.canonical_instantiated),{renaming:B.renaming,result:pin(inst)});
ok("future-width-not-older-width",B.renaming.N==="futureWidth"&&inst.includes("let futureWidth := U+3")&&!/\blet N\b/.test(inst),"Distinct same-row clock widths.");
ok("future-rows-no-capture",["a","e","d","u","r","q","s","v"].every(n=>B.renaming[n].startsWith("future")),"Original a/e/d and r callers remain untouched.");
let ex=P.prop(B.extra);const eg=[];while(ex.kind==="arrow"){eg.push(P.compact(ex.left.raw));ex=ex.right;}
ok("actual-three-guards-only",JSON.stringify(eg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0","columnSumfU11=9"]),eg);
ok("whole-new-canonical-result",P.compact(ex.left.raw)===P.compact(inst),pin(ex.left.raw));
const ca=P.decl(B.canonical.audit.raw.slice(B.canonical.audit.raw.lastIndexOf("\nexample")+1),"example");
ok("literal-current-canonical-audit",P.compact(ca.domain)===P.compact(cd.domain)&&P.compact(ca.result)===P.compact(cd.result),pin(ca.header));
ok("canonical-audit-all7",P.compact(ca.body).includes(P.compact(B.canonical.module+"."+B.canonical.endpoint+" "+cd.names.join(" "))),cd.names);
ok("actual-canonical-all7-and6guards",P.compact(d.body).includes(P.compact(B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10 hF11Nine")),cd.names);
const final=P.project(cr,Array(8).fill(2)),ff=P.spine(final);
ok("future-last-group-eleven-fields",ff.length===11,ff.map(x=>x.raw));
ok("future-last-group-projection",d.body.includes("have hFutureLast := hFuture"+".2".repeat(8)),"Eight right projections reach the final coefficient group.");
ok("future-fourteen-exact-six-values",P.compact(P.spine(ff[9].right)[0].raw)==="ff13=2∨ff13=3∨ff13=4∨ff13=11∨ff13=12∨ff13=13",ff[9].raw);
ok("future-fifteen-exact-four-values",P.compact(P.spine(ff[10].right)[0].raw)==="ff13=2∨ff13=3∨ff13=11∨ff13=12",ff[10].raw);
ok("future-last-two-guards",P.compact(ff[9].left.raw)==="ff12=14"&&P.compact(ff[10].left.raw)==="ff12=15",[ff[9].left.raw,ff[10].left.raw]);
let previous=old.pal.right.right;const pg=[];while(previous.kind==="arrow"){pg.push(P.compact(previous.left.raw));previous=previous.right;}
ok("immediate-parent-extra-two-guards",JSON.stringify(pg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0"]),pg);
ok("same-parent-F12-choice",P.compact(previous.right.left.raw)==="columnSumfU11=9"&&P.compact(previous.right.right.left.raw)==="columnSumfU12=14∨columnSumfU12=15",previous.right.left.raw);
ok("same-parent-extra-projection",d.body.includes("have hPrevious := hExisting.2 hF17 hF9")&&d.body.includes("(hPrevious.2 hF11Nine).1"),"SAME retained F12 choice; no alternate current row.");
ok("fourteen-union-direct",d.body.includes("exact (hFourteenNext hFourteen).1"),"The exact Root six-value branch is used unchanged.");
ok("fifteen-union-explicit-injections",d.body.includes("rcases (hFifteenNext hFifteen).1 with hTwo | hThree | hEleven | hTwelve")&&d.body.includes("Or.inr (Or.inr (Or.inr (Or.inl hEleven)))")&&d.body.includes("Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hTwelve))))"),"Four-value branch injected into the weaker union; no tail assumption.");
const gd=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint),ga=P.decl(B.matched.audit.raw,"example");
ok("generic-full33",gd.names.length===33,gd.names);
ok("generic-literal-full33-audit",P.compact(ga.domain)===P.compact(gd.domain)&&P.compact(ga.result)===P.compact(gd.result),pin(ga.header));
ok("generic-audit-all33",P.compact(ga.body).includes(P.compact(B.matched.module+"."+B.matched.endpoint+" "+gd.names.join(" "))),gd.names);
let gn=P.prop(gd.result).right;const gg=[];while(gn.kind==="arrow"){gg.push(gn.left.raw);gn=gn.right;}
ok("generic-three-guards-exact",JSON.stringify(gg)===JSON.stringify(B.generic_guards),gg);
const substitutions={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const gi=gn.raw.replace(/\b[A-Za-z_][A-Za-z_0-9]*\b/g,x=>Object.prototype.hasOwnProperty.call(substitutions,x)?substitutions[x]:x);
ok("generic-full-result-instantiated",P.compact(gi)===P.compact(B.generic_instantiated),{substitutions,result:pin(gi)});
ok("generic-full-result-exposed",P.compact(ex.right.left.raw)===P.compact(gi),pin(ex.right.left.raw));
ok("flat-fourteen-K11-ten",P.compact(ex.right.right.raw)==="columnSumfU12=14→columnSumkK11=10",ex.right.right.raw);
const call=`HighSeventeenNineThirteenthMatched.high_seventeen_nine_thirteenth_matched
    (columnSum m N) (columnSum k K) (columnSum j J)
    (columnSum c C) (columnSum b B) (columnSum f U) N 9
    hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG
    hMKBelow hKJ hJC hCB hBF hM8
    ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩
    hF9 (Or.inl hF10) (Or.inr hF11) (by omega) (by omega)`;
ok("complete-generic33-call",P.compact(d.body).includes(P.compact(call)),gd.names);
ok("both-generic-rooms-derived",gd.groups.at(-1).raw==="(hRoomAfter : i+4<N)"&&d.body.includes("have hN : 14≤N := by omega"),"At i=9, both12<N and13<N follow from original N≥14.");
ok("same-stop-lower-bound",d.body.includes("have hStopLower : 7≤matchedStop := hRich.1.1"),"Existing matchedStop and midpoint only.");
ok("same-current-time-derived",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have hLZ : L=Z")&&d.body.includes("have ht : 8≤t := by omega"),"No new actual age premise.");
ok("generic-result-three-guards-discharged",d.body.includes("have hClass := hMatched.2 hF11Nine hF12Choice hF13Choice"),"All guards are supplied by the retained current/canonical results.");
ok("flat-consequence-keeps-entire-classification",d.body.includes("refine ⟨hFuture,hClass,?_⟩")&&d.body.includes("have hF12Fifteen : columnSum f U 12=15 := hLarge.2.1"),"The flat bound is appended rather than replacing either generic arm.");
ok("same-canonical-frame-literal",d.body.includes(B.canonical_frame),pin(B.canonical_frame));
for(const name of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])
 ok("literal-private-helper-"+name,block(O.source.raw,"private theorem "+name)===block(B.literal_helpers,"private theorem "+name),pin(block(B.literal_helpers,"private theorem "+name)));
ok("five-helper-inventory",(O.source.raw.match(/private theorem /g)||[]).length===5,"Only the exact five previous canonical helpers.");
for(const tag of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"])
 ok("actual-frame-supplies-"+tag,B.canonical_frame.includes("have "+tag+" ")||B.canonical_frame.includes("have "+tag+" :"),tag);
ok("restricted-growing-map",d.body.includes("have hMKBelow : ∀ i, i<N")&&d.body.includes("exact hMK i (by omega)"),"SAME M/K map restricted to required interior.");
ok("prefix-from-original-seven",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"No new prefix assumption.");
ok("K11ten-remains",gn.kind==="or"&&P.compact(gn.left.raw)==="k(i+2)=10",gn.left.raw);
for(const [n,s]of [["F12fifteen","f (i+3)=15"],["M13both","m (i+4)=0 ∨ m (i+4)=9"],["M13nine-correlation","m (i+4)=9 → m (i+3)=18 ∧ backCarry m N (i+5)=1"],["mixed-reflected-K","backCarry k (N+1) (i+5)=0"]])
 ok("new-older-correlation-"+n,gn.raw.includes(s),s);
ok("no-ray-application",!d.body.includes("ray_impossible"),"Mixed reflected phase has no ray inference.");
ok("whole-F11one-parent-retained",cur.pal.right.left.raw.includes("futureF 11=1")||cur.pal.right.left.raw.includes("columnSum f U 11=1"),"No F11one branch is discarded.");
ok("whole-lower11-parent-retained",cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →"),"Latest lower11 conclusions remain.");
ok("whole-cut8-parent-retained",cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"Cut8 reduction remains.");
ok("previous-canonical-public-sequence-retained",B.canonical.source.raw.includes(I.previous_canonical.raw.slice(I.previous_canonical.raw.indexOf("theorem actual_high_seventeen_zero_guard_profiles"),I.previous_canonical.raw.lastIndexOf("\nend "))),"Exact entire old canonical public sequence.");
for(const [n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit,generic_source:B.matched.source,generic_audit:B.matched.audit,previous_canonical:I.previous_canonical}))
 ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-options",O.source.raw.includes(B.settings),pin(B.settings));
ok("ordinary-Lean",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No placeholder or native evaluation.");
for(const text of [
"Author actual-composition checks only; source-only and uncompiled.",
"The whole latest actual24 source and expanded audit retract exactly to96bb.",
"All24 original callers, original eight witnesses and matchedStop are unchanged.",
"The new implication is guarded by the retained future palindrome, F7=17,F9=0 and F11=9.",
"Existing SAME high and third-column records supply F8=0,F10=9,M8=6/15 and all ninth carry ports.",
"The current parent directly supplies F12=14/15 under the same F11=9 guard.",
"Root's complete canonical F13 corridor is retained without re-proving its future scalar calculations.",
"The exact F12fourteen six-value set and F12fifteen four-value set each imply the generic weak F13 union.",
"The public33 older theorem is instantiated at i=9 on the original canonical M/K/J/C/B/F rows.",
"Both required rooms12<N and13<N follow from the original7≤stop and2*stop≤N.",
"K11=10 remains; K11=11 forces F12=15 with exact thirteenth row/carry correlations and both M13 phases.",
"The useful flat F12=14→K11=10 consequence is appended without discarding the full classification.",
"Old F11one, lower11 and cut8 branches remain available unchanged.",
"No growing matched-nine ray is applied to the mixed reflected phase.",
"No producer, census, graph or supplier proof was replayed.",
"All newly imported suppliers retain their source-only status; no native/host/original-provider/ref action occurred."
])findings.push({text});
return{schema:"p196-high17-thirteenth-matched-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,canonical:B.canonical.source.pin,matched:B.matched.source.pin,native:0};
}