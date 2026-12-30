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
const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint);
ok("canonical-full7",cd.names.length===7,cd.names);
let cr=P.prop(cd.result);const guards=[];while(cr.kind==="arrow"){guards.push(P.compact(cr.left.raw));cr=cr.right;}
ok("all-six-canonical-conclusion-guards",JSON.stringify(guards)===JSON.stringify(["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9","columnSumfW11=1∨columnSumfW11=9"]),guards);
const inst=cr.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,k=>B.renaming[k]);
ok("whole-canonical-result-renaming",P.compact(inst)===P.compact(B.canonical_instantiated),{renaming:B.renaming,whole_result:pin(inst)});
ok("no-original-N-capture",B.renaming.N==="futureWidth"&&inst.includes("let futureWidth := U+3")&&!/\blet N\b/.test(inst),"Actual older N and future width are distinct.");
ok("no-original-row-capture",["a","e","d","u","r","q","s","v"].every(n=>B.renaming[n].startsWith("future")),"All canonical local rows are renamed, while actual f/t remain unchanged.");
let ex=P.prop(B.extra);const exg=[];while(ex.kind==="arrow"){exg.push(P.compact(ex.left.raw));ex=ex.right;}
ok("new-two-guards-only",JSON.stringify(exg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0"]),exg);
ok("complete-new-result-exposed",P.compact(ex.raw)===P.compact(inst),pin(ex.raw));
const ca=P.decl(B.canonical.audit.raw.slice(B.canonical.audit.raw.lastIndexOf("\nexample")+1),"example");
ok("supplier-literal-full7-audit",P.compact(ca.domain)===P.compact(cd.domain)&&P.compact(ca.result)===P.compact(cd.result),pin(ca.header));
ok("supplier-audit-seven-applied",ca.body.includes(B.canonical.module+"."+B.canonical.endpoint+" "+cd.names.join(" ")),cd.names);
ok("canonical-all7-and6guards",P.compact(d.body).includes(P.compact(B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10 hF11")),cd.names);
ok("room-and-age-internal",d.body.includes("have hN : 14≤N := by omega")&&d.body.includes("have ht : 8≤t := by omega")&&d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t"),"Original midpoint and same current canonical width; no extra actual room/time.");
ok("prefix-seven-from-original-six",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"Same actual F prefix and interval.");

for(const n of ["actual_high_seventeen_zero_guard_profiles","actual_high_seventeen_double_zero_restrictions","actual_high_seventeen_double_zero_initial_growth","actual_high_seventeen_double_zero_next_profiles"])
 ok("previous-canonical-public-exact-"+n,block(B.canonical.source.raw,"theorem "+n)===block(B.previous_canonical.raw,"theorem "+n),pin(block(B.canonical.source.raw,"theorem "+n)));
const oldThird=P.decl(B.canonical.source.raw,"theorem actual_high_seventeen_double_zero_third_future_profiles");
ok("S11-result-retained-in-corridor",cr.raw.includes("u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9")&&oldThird.result.includes("u 11=3 ∧ r 11=7 ∧ q 11=15 ∧ s 11=14 ∧ v 11=9"),"same exact S11 values");
for(const v of ["4≤d 12","d 12≤7","9≤u 12","u 12≤14","3≤a 12","a 12≤6","a 12+1=d 12","carry ff 13=backCarry ff W 12"])
 ok("retained-corridor-"+v,cr.raw.includes(v),v);
ok("F11one-correlated-F12-interval",cr.raw.includes("ff 11=1 →")&&cr.raw.includes("(2≤ff 12 ∧ ff 12≤5) ∨ (11≤ff 12 ∧ ff 12≤14)")&&cr.raw.includes("ff 12+2=d 12+9*backCarry ff W 12"),"whole F11one branch remains");
ok("F11nine-correlated-F12-interval",cr.raw.includes("ff 11=9 →")&&cr.raw.includes("13≤ff 12 ∧ ff 12≤16 ∧ ff 12=d 12+9"),"whole F11nine branch remains");
ok("lower-eleven-eighteen-result-preserved",cur.pal.right.left.raw.includes("columnSum f U 7=11 → columnSum f U 8=18 →"),"the latest full24 corner remains under the unchanged original guards");
ok("cut8-three-four-preserved",cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"all unrelated parent arms retained");
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit,previous_canonical:B.previous_canonical}))
 ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("fixed-settings",O.source.raw.includes(B.settings),pin(B.settings));
ok("no-new-private-helper",!O.source.raw.includes("private theorem "),"The public existing canonical corridor is consumed directly.");
ok("ordinary-source-proof",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"No placeholder or native evaluation.");
for(const text of [
"Author composition checks only; source-only and uncompiled.",
"The whole latest actual24 source and expanded audit retract exactly to the parent.",
"The original24 caller list, eight older witnesses and matchedStop are unchanged.",
"The retained palindrome implication encloses the new F7=17/F9=0 result.",
"Existing high17 history supplies F8=0; the existing matched third-column result supplies F10=9 and F11=1-or9.",
"The new canonical supplier has the same seven actual callers and six conclusion-side guards, all discharged from the original record.",
"The complete canonical S11/F12 conclusion is preserved, including all widths, exact iterPairs equality, admissibility, three nongrowth clocks and all carry fields.",
"Future local row names and future width are renamed to avoid capture of the actual24 older N and current d/e/a rows.",
"The F11=1 and F11=9 coefficient/carry alternatives both remain; neither is promoted to unconditional occurrence.",
"The canonical source's four older public declarations are literal copies of the previously attached source.",
"The original midpoint and width theorem derive the room and time; no new caller premise is introduced.",
"The new lower F7=11,F8=18 full29 attachment and the cut8 F11=3/4 result remain available in the exact parent.",
"No scalar derivation, saved DATA producer, census or supplier proof was replayed.",
"The canonical successor and this actual24 composition remain pending independent review and native verification.",
"No host/native/original-provider/ref action occurred."
])findings.push({text});
return{schema:"p196-high17-twelfth-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,canonical:B.canonical.source.pin,native:0};
}