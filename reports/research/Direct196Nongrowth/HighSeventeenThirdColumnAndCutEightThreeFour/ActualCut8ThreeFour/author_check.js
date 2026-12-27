function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,binders,project};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
function layout(r){let w=P.prop(r);if(w.kind==="forall")w=w.body;let e=w.right;while(e.kind==="arrow")e=e.right;const f=P.spine(e.body);let st=f.at(-1);while(st.kind==="arrow")st=st.right;const sf=P.spine(st.body);return{whole:w,exists:e,fields:f,stop:st,stopFields:sf,pal:sf.at(-1)};}
const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),pa=P.decl(B.parent.audit.raw,"example"),da=P.decl(O.audit.raw,"example");
for(const[n,f]of Object.entries(O))ok("output-pin-"+n,JSON.stringify(pin(f.raw))===JSON.stringify(f.pin),f.pin);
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

const older=P.project(old.pal.right,B.old_zero_parent_path);
ok("old-zero-parent-projection",P.compact(older.raw)===P.compact(I.reviewed_ports.sourceOldPal),B.old_zero_parent_path);
ok("literal-reviewed-port-extraction",d.body.includes(I.reviewed_ports.fragment),pin(I.reviewed_ports.fragment));
const retained=P.project(old.pal.right,B.retained_ten_path);let rr=retained;const guards=[];while(rr.kind==="arrow"){guards.push(P.compact(rr.left.raw));rr=rr.right;}
ok("retained-ten-exact-three-guards",JSON.stringify(guards)===JSON.stringify(["matchedStop=8","columnSumfU8=10","columnSumfU9=7"]),guards);
const rf=P.spine(rr);
ok("retained-ten-third-field",P.compact(rf[2].raw)==="columnSumfU10=18",rf[2].raw);
ok("retained-ten-actual-call",d.body.includes("hWhole.1.1.1.2 hAtEight hF8Ten hF9Seven")&&d.body.includes("hRetainedTen.2.2.1"),B.retained_ten_path);
ok("internal-width-sixteen",d.body.includes("have hN : 16≤N := by omega"),"2*matchedStop<=N and matchedStop=8");
ok("both-m8-phases-retained",p.result.includes("columnSum m N 8=6")&&p.result.includes("columnSum m N 8=15")&&cur.pal.right.left.raw.includes("columnSum m N 8=6")&&cur.pal.right.left.raw.includes("columnSum m N 8=15"),"unchanged parent only");
const md=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint);
ok("matched-thirty-four-arguments",md.names.length===34,md.names);
const mm={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const mi=md.result.replace(/\b(m|k|j|c|b|f|i)\b/g,x=>mm[x]);
ok("entire-matched-result-preserved",P.compact(mi)===P.compact(B.matched_instantiated),pin(mi));
const mc="(columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) N 9 hmA hkA hjA hcA hbA (by omega) hMGrow hKNG hJNG hCNG hBNG (hMK 10 (by omega)) hKJ hJC hCB (hBF 9 (by omega)) hLow9 hBack9 hKFive hMatched (hBF 10 (by omega)) (by omega) hMK (hBF 11 (by omega)) (by omega) (hBF 12 (by omega))";
ok("matched-entire-caller-list",P.compact(d.body).includes(P.compact(B.matched.endpoint+"\n"+mc)),mc);
ok("maps-eleven-twelve-derived",d.body.includes("(hBF 11 (by omega)) (by omega) (hBF 12 (by omega))")&&d.body.includes("have hBF : ∀ i, i<N+1"),"canonical B-to-F map");
ok("no-new-pointwise-domain",!d.domain.includes("hBF")&&!d.domain.includes("hThirdRoom"),"original24 exact");

const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint),ct=P.prop(cd.result);
ok("canonical-seven-arguments",cd.names.length===7,cd.names);
ok("canonical-exact-prefix-eight",P.compact(cd.domain).includes("[18,16,13,5,17,6,9,9]"),cd.domain);
ok("literal-prefix-extraction",d.body.includes(I.reviewed_ports.prefix),pin(I.reviewed_ports.prefix));
ok("canonical-actual-call",P.compact(d.body).includes(P.compact(B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefixEight")),["t","U","f","ht","hf","hRoom","hPrefixEight"]);
const cEnds={interval:"((2≤(columnSum f W) 11 ∧ (columnSum f W) 11≤5) ∨ (11≤(columnSum f W) 11 ∧ (columnSum f W) 11≤14))",notBoundary:"columnSum f W 11=14 → columnSum f W 12≠18",notTwo:"columnSum f W 11≠2",notFive:"columnSum f W 11≠5"};
for(const [name,path]of Object.entries(B.projection_paths)){const n=P.project(ct,path);ok("canonical-path-"+name,P.compact(n.raw).endsWith(P.compact(cEnds[name])),{path,type:n.raw});}
const interval=P.project(ct,B.projection_paths.interval);let ir=interval;while(ir.kind==="arrow")ir=ir.right;const its=P.spine(ir);
ok("interval-eighth-field",its.length===8&&P.compact(its[7].raw)===P.compact(P.prop(cEnds.interval).raw),its.length);
ok("interval-actual-projection",d.body.includes("hFuture.1.1.1.1.1.1.2 hPal hF8Ten hF9Seven hF10Choice")&&d.body.includes("hRanges.2.2.2.2.2.2.2"),"six-left plus right; tuple field8");
ok("boundary-actual-projection",d.body.includes("hFuture.1.1.1.1.2 hPal hF8Ten hF9Seven hF10Choice"),"same F11/F12");
ok("not-two-actual-projection",d.body.includes("hFuture.1.1.1.2 hPal hF8Ten hF9Seven hF10Choice"),"same F11");
ok("not-five-actual-projection",d.body.includes("hFuture.2 hPal hF8Ten hF9Seven hF10Eighteen"),"retained F10=18, no F12 premise");
let mr=P.prop(md.result).right;while(mr.kind==="arrow")mr=mr.right;
ok("matched-two-branches",mr.kind==="or",mr.kind);
const mSmall=P.spine(mr.left),mLarge=P.spine(mr.right);
ok("matched-small-complete",mSmall.length===2&&P.compact(mSmall[0].raw)==="m(i+2)=2"&&P.compact(mSmall[1].raw)==="f(i+2)≤5",mSmall.map(x=>x.raw));
ok("matched-large-fourteen-fields",mLarge.length===14,mLarge.length);
ok("matched-large-exact-boundary",P.compact(mLarge[1].raw)==="f(i+2)=14"&&P.compact(mLarge[9].raw)==="f((i+2)+1)=18",[mLarge[1].raw,mLarge[9].raw]);
ok("same-two-branch-consumption",d.body.includes("rcases hPorts.2 hF9Seven hInterval with hTwo | hThree")&&d.body.includes("exact False.elim ((hNoBoundary hF11Fourteen) hF12Eighteen)"),"unchanged row witnesses, exact boundary contradiction");
ok("new-small-choice-only",B.extra.endsWith("(columnSum f U 11=3 ∨ columnSum f U 11=4)"),"both residual choices");
ok("complete-constructor",d.body.includes("exact ⟨hPorts,hF10Eighteen,hM2Bound.1,hF11Choice⟩"),"whole generic34 plus conclusions");

for(const [name,obj]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,matched_source:B.matched.source,matched_audit:B.matched.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit}))ok("input-pin-"+name,["git_blob","bytes","sha256"].every(k=>pin(obj.raw)[k]===obj.pin[k]),obj.pin);
ok("settings-unchanged",O.source.raw.includes(B.settings),pin(B.settings));
ok("only-three-proof-imports",O.source.raw.startsWith("import "+B.parent.module+"\nimport "+B.matched.module+"\nimport "+B.canonical.module+"\nimport P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n"),"three pinned proof suppliers and public canonical identity");
ok("no-proof-placeholder",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"ordinary existing tactics");
ok("conclusion-only-cut-eight",d.domain===p.domain&&B.extra.startsWith("matchedStop=8 → columnSum f U 8=10 → columnSum f U 9=7 →"),"no new actual caller");
for(const [name,path]of Object.entries(B.projection_paths))ok("guard-same-palindrome-"+name,P.project(ct,path).raw.startsWith("Palindrome (orbit 196 (t+7))"),"same t+7");
for(const f11 of [2,3,4,5,11,12,13,14]){const intervalH=(2<=f11&&f11<=5)||(11<=f11&&f11<=14),small=f11<=5,not2=f11!==2,not5=f11!==5;ok("final-logic-"+f11,!(intervalH&&small&&not2&&not5)||(f11===3||f11===4),{f11,intervalH,small,not2,not5});}
for(const text of [
"Author source/API composition check only; Lean compilation is pending.",
"Two author assertions were corrected: redundant interval parentheses and pin-object key order. Exact source, audit and all pin values are unchanged; both failed checkers and full inputs are retained.",
"The entire original24 domain and every earlier conclusion are preserved by exact header and audit inverses.",
"The same eight canonical witnesses and matchedStop are reused, without witness substitution.",
"All new hypotheses occur on the conclusion side under the already-retained future palindrome.",
"The retained stop8 midpoint gives N>=16, hence the new physical maps at11 and12 are interior.",
"Five canonical helpers and the complete adjacent-row frame are literal copies of reviewed earlier actual sources.",
"The old matched31 inlet at9 is reused; no carry or scalar census is rerun.",
"The current generic full34 public conclusion is retained in full.",
"The existing actual F10=18 branch is projected from the unchanged actual24 parent.",
"The current canonical full7 supplies all future guards internally, without F12 or F13 premises.",
"The generic M11=3 branch forces the exact forbidden F11=14,F12=18 boundary.",
"F11=2 and F11=5 are excluded by the same canonical supplier, leaving3 or4.",
"Both original M8 phases remain in the retained parent.",
"Support's generic34 and latest canonical7 remain source-only and peer-pending in this author record.",
"Parent high17 doublezero also remains source-only; no supplier status is promoted.",
"Eight small logical checks validate only the final range join, not possible decimal histories.",
"No old producer, classifier, native tool, original acquisition, host operation or ref action was executed."
])findings.push({text});
return{schema:"p196-small-ninth-three-four-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,native:0};}
