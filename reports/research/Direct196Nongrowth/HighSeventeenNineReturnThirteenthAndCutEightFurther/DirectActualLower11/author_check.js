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
for(const n of ["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"])ok("literal-canonical-helper-"+n,block(O.source.raw,"private theorem "+n)===block(B.original_frame_donor.source.raw,"private theorem "+n),pin(block(O.source.raw,"private theorem "+n)));
ok("literal-canonical-frame",d.body.includes(B.canonical_frame)&&B.original_frame_donor.proof.includes(B.canonical_frame),pin(B.canonical_frame));
const args=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
ok("whole-parent-call",P.compact(d.body).includes(P.compact(B.parent.endpoint+"\n      "+args.join(" "))),args);
ok("all-same-constructor-fields",d.body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩")&&d.body.includes("hNine,hRoomF,hSelected,?_⟩"),"same witnesses and cut");


const gd=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint);
ok("generic-full29",gd.names.length===29,gd.names);
const newGeneric=P.prop(gd.result).right;ok("generic-two-guards",newGeneric.kind==="arrow"&&P.compact(newGeneric.left.raw)==="f7=11"&&newGeneric.right.kind==="arrow"&&P.compact(newGeneric.right.left.raw)==="f8=18",newGeneric.raw);
const mapping={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)"};
const inst=newGeneric.right.right.raw.replace(/\b(m|k|j|c|b|f)\b/g,n=>mapping[n]);
ok("exact-all-new-nine-fields",P.compact(inst)===P.compact(B.generic_instantiated),pin(inst));
let ex=P.prop(B.extra);
ok("actual-corner-conclusion-only",ex.kind==="arrow"&&P.compact(ex.left.raw)==="columnSumfU7=11"&&ex.right.kind==="arrow"&&P.compact(ex.right.left.raw)==="columnSumfU8=18",B.extra);
ok("same-stop-seven",P.compact(ex.right.right.left.raw)==="matchedStop=7",ex.right.right.left.raw);
ok("complete-new-result-returned",P.compact(ex.right.right.right.raw)===P.compact(inst),pin(ex.right.right.right.raw));
ok("added-generic-room-derived",d.body.includes("have hN : 14≤N := by omega")&&d.body.includes("hMatched hExit hTenEleven (by omega)"),"Generic11<N is internal; the actual24 domain is byte-identical.");
ok("cut-derived-from-original-nine-interval",d.body.includes("have hSeven := hNine 7 (by decide) hAfter")&&d.body.includes("have hAtSeven : matchedStop=7"),"The same earlier interval conflicts with conclusion-side F7=11 if cut>7.");
ok("same-midpoint-and-age",d.body.includes("have hStopLower : 7≤matchedStop := hRich.1.1")&&d.body.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&d.body.includes("have ht : 8≤t := by omega"),"Original midpoint and canonical width bound supply all earlier time indices.");
const donor=B.lower_actual_donor.proof,lo=donor.indexOf("  have hStopLower"),hi=donor.indexOf("  have hLow :=");
ok("literal-old-actual-frame-and-exit-extraction",d.body.includes(donor.slice(lo,hi)),pin(donor.slice(lo,hi)));
const rich=P.spine(cur.stopFields[0]);ok("same-rich-eight-conclusions",rich.length===8,rich.length);
let row=rich[5];const cases=[];while(row.kind==="or"){cases.push(row.left);row=row.right;}cases.push(row);
ok("all-eight-retained-exit-families",cases.length===8,cases.length);
const F=cases.map(c=>P.spine(c)[4].raw),Batom="(backCarry (columnSum b B) (N+1) (matchedStop+1))",Catom="(backCarry (columnSum c C) (N+1) (matchedStop+1))";
const rhs=["9","9",Batom,"2+2*"+Catom+"+"+Batom,"6+2*"+Catom+"+"+Batom,"10+2*"+Catom+"+"+Batom,"14+2*"+Catom+"+"+Batom,"9"];
for(let z=0;z<8;z++)ok("retained-family-F-formula-"+z,P.compact(F[z].slice(F[z].indexOf("=")+1))===P.compact(rhs[z]),{formula:F[z],range:[[9,9],[9,9],[0,1],[2,5],[6,9],[10,13],[14,17],[9,9]][z]});
const sixth=P.spine(cases[5]);ok("sixth-complete-eleven-fields",sixth.length===11,sixth.length);
for(let z=0;z<4;z++)ok("sixth-actual-lower8-"+z,sixth[5+z].raw.endsWith("="+[0,1,0,1][z]),sixth[5+z].raw);
for(let z=0;z<2;z++)ok("sixth-actual-reflected8-"+z,sixth[9+z].raw.endsWith("="+[0,1][z]),sixth[9+z].raw);
ok("sixth-family-exact-source-selection",d.body.includes("rcases hRowsSeven with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8")&&d.body.includes("· exact h6"),"Old complete family table is applied, not reclassified.");
ok("phase-three-actual-match",rich[6].raw.includes("phaseBase (matchedStop-7)=3")&&rich[6].raw.includes("3+9*carry (columnSum m N) (matchedStop+1)")&&rich[6].raw.endsWith("carry (columnSum m N) (matchedStop+1)=backCarry (columnSum m N) N matchedStop"),rich[6].raw);
ok("phase-at-seven",d.body.includes("rw [hAtSeven]\n    rfl")&&d.body.includes("rw [hMLink] at hValue"),"The retained M/K phase yields the SAME matched M7=3+9*backM7.");
const args29="(columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) N hmA hkA hjA hcA hbA (by omega) hMGrow hKNG hJNG hCNG hBNG hMKBelow hKJ hJC hCB hBF ⟨hKLow8,hJLow8,hCLow8,hBLow8⟩ ⟨hKBack8,hJBack8⟩ hMatched hExit hTenEleven (by omega)";
ok("full29-SAME-call",P.compact(d.body).includes(P.compact(B.matched.endpoint+" "+args29)),gd.names);
ok("final-projection-and-guards",d.body.trim().endsWith("exact hNew.2 hEleven hEighteen"),"No new existential row or substitute cut.");
ok("previous-cut8-result-preserved",cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"whole earlier cut8 M11/F11 result");
ok("previous-high17-third-preserved",P.compact(cur.pal.right.left.raw).includes("(columnSumfU)(9+2)=1∨(columnSumfU)(9+2)=9"),"whole high17 F11 one/nine result");

for(const [n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,generic_source:B.matched.source,generic_audit:B.matched.audit,lower_donor_source:B.lower_actual_donor.source,lower_donor_audit:B.lower_actual_donor.audit}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("generic-author-reused-only",I.generic_author_report.checks_passed===160&&I.generic_author_report.findings_count===14&&I.generic_author_report.native===0,"No generic arithmetic producer or prior actual proof replay.");
ok("fixed-settings",O.source.raw.includes(B.settings),pin(B.settings));
ok("no-proof-placeholder",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"Ordinary source proof only.");
ok("new-two-branches-retained",P.spine(P.prop(inst)).at(-1).kind==="or","Both correlated next-column outcomes survive.");

for(const text of [
"Author source/composition verification only; the new module remains source-only and uncompiled.",
"The complete original24 caller domain and literal expanded audit domain are preserved.",
"The entire latest actual24 parent is retracted exactly, including cut8 M11=2/F11=3-or4 and high17 F11=1-or9.",
"The same j/k/m/w/J/K/N/Q and matchedStop are retained without substituting an existential witness.",
"F7=11,F8=18 are conclusion-side under the already retained future-palindrome implication.",
"The original nine interval and cut lower bound give the same matchedStop=7.",
"The original midpoint gives14<=N, supplying11<N internally; no extra actual room assumption is added.",
"Five private canonical helpers and the complete actual adjacent-row frame are literal reviewed-donor copies.",
"The exact existing eight-family exit record selects family six under F7=11; all lower/reflected inlet bits are derived from that record.",
"The retained phase-three record gives M7=3+9*backM7 with the same actual M/K rows.",
"All29 generic inputs are supplied from the same canonical row chain and derived room.",
"The complete new generic result is retained, including both M9 phases and both K10 alternatives.",
"The generic finite-ray call and new adjacent arithmetic are covered by its separate author160+14 package and are not rerun here.",
"No independent peer or native claim is made for this new actual24 successor.",
"No host, native/original-provider, ref mutation or compiler operation occurred."
])findings.push({text});
return{schema:"p196-eleven-eighteen-next-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,matched:B.matched.source.pin,native:0};
}