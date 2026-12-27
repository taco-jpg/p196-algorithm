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
let prev=P.project(old.pal.right,B.future_path),fg=[];while(prev.kind==="arrow"){fg.push(P.compact(prev.left.raw));prev=prev.right;}
ok("existing-future-three-guards",JSON.stringify(fg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0","columnSumfU11=9"]),fg);
ok("existing-future-exact-path",d.body.includes("have hPrior := hExisting.1.2 hF17 hF9 hF11Nine")&&d.body.includes("have hFuture := hPrior.1"),B.future_path);
const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint);let cr=P.prop(cd.result);while(cr.kind==="arrow")cr=cr.right;
const renamed=cr.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>I.future_renaming[k]);
ok("existing-whole-future-equals-canonical",eq(prev.left.raw,renamed),{canonical:B.canonical.source.pin,renaming:I.future_renaming});
ok("no-new-canonical-supplier-call",!d.body.includes(B.canonical.endpoint),"The exact retained future result is projected, not rebuilt.");
const before=P.project(prev.left,[2,2,2,2,2,2,1]),bf=P.spine(before),last=P.project(prev.left,Array(8).fill(2)),lf=P.spine(last);
ok("previous-group-five-fields",bf.length===5,bf.length);
ok("previous-F11nine-F12-choice",P.compact(bf[4].raw)==="futureF11=9→futureF12=14∨futureF12=15",bf[4].raw);
ok("derived-F12-choice",d.body.includes("hF12Nine hF11Nine")&&d.body.includes("_hWidth,_hOldPorts,_hNinePorts,_hF12One,hF12Nine"),"Both fourteen and fifteen retained.");
ok("last-future-eleven-fields",lf.length===11,lf.length);
ok("last-future-exact-path",d.body.includes("have hFutureLast := hFuture"+".2".repeat(8)),"Eight right projections of the SAME retained future.");
const n14=P.spine(lf[9].right)[0],n15=P.spine(lf[10].right)[0];
ok("F14-next-exact-six-set",P.compact(n14.raw)==="futureF13=2∨futureF13=3∨futureF13=4∨futureF13=11∨futureF13=12∨futureF13=13",n14.raw);
ok("F15-next-exact-four-set",P.compact(n15.raw)==="futureF13=2∨futureF13=3∨futureF13=11∨futureF13=12",n15.raw);
ok("two-conditional-guards-derived",d.body.includes("exact (hFourteenNext hFourteen).1")&&d.body.includes("exact (hFifteenNext hFifteen).1"),"No tail or unproved future value promoted.");
let ex=P.prop(B.extra),eg=[];while(ex.kind==="arrow"){eg.push(P.compact(ex.left.raw));ex=ex.right;}
ok("four-new-conclusion-side-guards",JSON.stringify(eg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0","columnSumfU11=9","columnSumkK11=10"]),eg);

const gd=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint),ga=P.decl(B.matched.audit.raw,"example");
ok("generic-full33",gd.names.length===33,gd.names);
ok("generic-literal-audit",eq(ga.domain,gd.domain)&&eq(ga.result,gd.result),pin(ga.header));
ok("generic-audit-all33",P.compact(ga.body).includes(P.compact(B.matched.module+"."+B.matched.endpoint+" "+gd.names.join(" "))),gd.names);
let gt=P.prop(gd.result).right,gg=[];while(gt.kind==="arrow"){gg.push(gt.left.raw);gt=gt.right;}
const sub=B.substitution,subst=s=>s.replace(/\b(?:m|k|j|c|b|f|i)\b/g,x=>sub[x]);
ok("generic-five-guards-instantiated",JSON.stringify(gg.map(x=>P.compact(subst(x))))===JSON.stringify(B.generic_guards.map(P.compact)),B.generic_guards);
ok("entire-generic-new-result-instantiated",eq(subst(gt.raw),B.generic_instantiated)&&eq(ex.raw,B.generic_instantiated),{substitution:sub,result:pin(B.generic_instantiated)});
const resultFields=P.spine(gt);
ok("generic-four-complete-fields",resultFields.length===4,resultFields.length);
ok("all-seven-correlated-families-retained",["k (i+4)=5","k (i+4)=6","k (i+4)=7","b (i+4)=11","b (i+4)=12","b (i+4)=15","b (i+4)=16","b (i+4)=1","b (i+4)=5","b (i+4)=6"].every(x=>gt.raw.includes(x)),pin(gt.raw));
ok("M-wrap-and-low-port-retained",eq(resultFields[0].raw,"carry m (i+5)=backCarry m N (i+4)")&&eq(resultFields[1].raw,"m (i+4)+5=k (i+4)+9*backCarry m N (i+4)")&&eq(resultFields[2].raw,"m (i+4)=9 → m (i+3)=14 ∧ backCarry m N (i+5)=1"),"Both M12five/fourteen phases remain.");
const call="HighSeventeenNineThirteenthSmall.high_seventeen_nine_thirteenth_small\n"+
"    (columnSum m N) (columnSum k K) (columnSum j J)\n"+
"    (columnSum c C) (columnSum b B) (columnSum f U) N 9\n"+
"    hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG\n"+
"    hMKBelow hKJ hJC hCB hBF hM8\n"+
"    ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩\n"+
"    hF9 (Or.inl hF10) (Or.inr hF11) (by omega) (by omega)";
ok("same33-actual-arguments",P.compact(d.body).includes(P.compact(call)),gd.names);
ok("complete-new-generic-application",d.body.includes("exact hMatched.2 hF11Nine hF12Choice hFourteenChoice hFifteenChoice hKTen"),"All five guards derived or explicit conclusion-side.");
ok("room-from-original-stop",d.body.includes("have hStopLower : 7≤matchedStop := hRich.1.1")&&d.body.includes("have hN : 14≤N := by omega"),"13<N follows from the original midpoint.");
ok("age-from-original-current-width",d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have hLZ : L=Z")&&d.body.includes("have ht : 8≤t := by omega"),"No added late-time premise.");
ok("literal-canonical-frame",d.body.includes(B.canonical_frame),pin(B.canonical_frame));
for(const name of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])
 ok("literal-private-helper-"+name,block(O.source.raw,"private theorem "+name)===block(B.literal_helpers,"private theorem "+name),pin(block(B.literal_helpers,"private theorem "+name)));
ok("exact-five-helper-inventory",(O.source.raw.match(/private theorem /g)||[]).length===5,"No new scalar or transport proof.");
for(const tag of ["hmA","hkA","hjA","hcA","hbA","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF"])ok("same-frame-"+tag,B.canonical_frame.includes("have "+tag+" ")||B.canonical_frame.includes("have "+tag+" :"),tag);
ok("same-M-map-room-restriction",d.body.includes("have hMKBelow : ∀ i, i<N")&&d.body.includes("exact hMK i (by omega)"),"Original M→K map restricted internally.");
ok("one-arm-parent-retained",cur.pal.right.left.raw.includes("columnSum f U 11=1 →")&&cur.pal.right.left.raw.includes("(columnSum f U) (9+3)=3 ∨ (columnSum f U) (9+3)=4"),"Root's disjoint F11one reduction remains intact.");
ok("large-nine-arm-parent-retained",cur.pal.right.left.raw.includes("columnSum f U 12=14 → columnSum k K 11=10")&&cur.pal.right.left.raw.includes("(columnSum m N) (9+4)=0 ∨ (columnSum m N) (9+4)=9"),"The K11eleven branch is preserved.");
ok("lower11-and-cut8-retained",cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →")&&cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"Unrelated old branches remain.");
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,generic_source:B.matched.source,generic_audit:B.matched.audit,canonical_context:B.canonical.source,canonical_audit:B.canonical.audit}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-options",O.source.raw.includes(B.settings),pin(B.settings));
ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"Source-only ordinary proof.");
for(const text of [
 "Author composition verification only; independent review and native compilation remain pending.",
 "All24 original caller hypotheses and the whole44bab parent conclusion are retained.",
 "The SAME eight canonical witnesses and matchedStop are reconstructed without replacement.",
 "The new result is conditional only on the retained palindrome and F7seventeen/F9zero/F11nine/K11ten.",
 "Both exact future F13 sets are projected from the already retained1982 result; no future scalar or canonical theorem is rerun.",
 "The same high history supplies M8six/fifteen and all eight ninth carry ports.",
 "All five actual older maps are the literal inherited canonical frame.",
 "The original stop midpoint yields14≤N and the required13<N internally.",
 "The new full33 generic is applied at original i=9 with every argument supplied.",
 "All seven correlated families, low/reflected ports and the common M wrap identity are exposed.",
 "M12five/fourteen and M13zero/nine,one/ten,two/eleven remain correlated.",
 "The completed K11eleven nine-arm and Root's F11one F12three/four reduction remain intact.",
 "The lower11 corner and cut8 restrictions are preserved as whole parent history.",
 "No arbitrary tail, selected new witness, or mixed-phase finite ray is introduced.",
 "No old supplier proof, census, graph or DATA producer was replayed.",
 "No host/native/original-provider/ref action occurred."
])findings.push({text});
return{schema:"p196-high17-small-thirteenth-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,matched:B.matched.source.pin,canonical_context:B.canonical.source.pin,native:0};
}