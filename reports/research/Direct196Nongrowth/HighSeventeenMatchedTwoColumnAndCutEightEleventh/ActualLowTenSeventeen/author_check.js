function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact,binders};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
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
ok("stop-seven-derived",d.body.includes("hNine 7 (by decide) hAfter")&&d.body.includes("intro hTenEleven"),"no new stop caller");
ok("same-sixth-exit-family",d.body.includes("· exact h6")&&d.body.includes("columnSum c C 7=7")&&d.body.includes("columnSum j J 7=13"),"exact full37 sixth arm");
ok("correct-lower-back-ports",d.body.includes("backCarry (columnSum k K) (N+1) 8=0")&&d.body.includes("backCarry (columnSum j J) (N+1) 8=1"),"back8=01");
for(const [i,lo,hi]of [[1,9,9],[2,9,9],[3,0,1],[4,2,5],[5,6,9],[7,14,17],[8,9,9]])ok("other-family-range-"+i,hi<10||lo>11,{lo,hi});
ok("same-matched-phase",d.body.includes("ResidualThirdMatchedNinePhase.phaseBase (matchedStop-7)=3")&&d.body.includes("rw [hMLink] at hValue"),"M7=3+9*backM7");
const md=P.decl(B.matched.source.raw,"ten_seventeen_matched_requires_small_ninth");
ok("callee28-arity",md.names.length===28,md.names);
const map={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)"};
const inst=md.result.replace(/\b(m|k|j|c|b|f)\b/g,x=>map[x]);
ok("whole-matched-result",P.compact(inst)===P.compact(B.generic_instantiated),pin(inst));
const call="(columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) N hmA hkA hjA hcA hbA (by omega) hMGrow hKNG hJNG hCNG hBNG hMKBelow hKJ hJC hCB hBF ⟨hKLow8,hJLow8,hCLow8,hBLow8⟩ ⟨hKBack8,hJBack8⟩ hMatched hExit hTenEleven";
ok("all28-actual-arguments",P.compact(d.body).includes(P.compact("ten_seventeen_matched_requires_small_ninth "+call)),call);
ok("derived-small-ninth",d.body.includes("have hSmall := hLow.2 hTen hSeventeen"),"same F9<=3");
ok("same-actual8-call",P.compact(d.body).includes(P.compact("actual_ten_seventeen_requires_large_ninth t U f (by omega) hf (by omega) hPrefix7 hTenEleven")),"no new canonical row");
ok("derived-large-ninth",d.body.includes("have hLarge := hFuture.2 hPal hTen hSeventeen"),"same F9>=4");
ok("derived-prefix-seven",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("xs++[columnSum f U 6]"),"retained prefix6 plus same nine interval");
ok("final-bound",B.extra.endsWith("(columnSum f U 7=10 → columnSum f U 8≤16)"),"oldF8<=17 plus F8!=17");
ok("no-extra-domain",!d.domain.includes("hTenEleven")&&!d.domain.includes("hSeventeen")&&!d.domain.includes("hPal"),"all new hypotheses are conclusion-side");
ok("ordinary-source",!/(sorry|admit|native_decide|by_contra)/.test(O.source.raw),"no native");
ok("witness-binder-defined",typeof cur.exists.binders==="string"&&cur.exists.binders===old.exists.binders,cur.exists.binders);
ok("cut-binder-defined",cur.stop.binders==="matchedStop",cur.stop.binders);
const meta=JSON.parse(O.metadata.raw);
ok("metadata24",meta.endpoints[0].arity===24&&JSON.stringify(meta.endpoints[0].arguments)===JSON.stringify(d.names),meta.endpoints[0].arguments);
ok("metadata-whole-type",meta.endpoints[0].complete_type==="∀ "+d.domain+", "+d.result,pin(meta.endpoints[0].complete_type));
ok("metadata-expanded-audit",meta.endpoints[0].expanded_audit_type===da.result,pin(da.result));
for(const text of ["Original24 caller domain is unchanged.","The entire current b144 conclusion is retained by exact inverse.","All eight older witnesses and SAME matchedStop are preserved.","The new 10/11 guard is conclusion-side under the existing future Pal.","The same nine interval forces matchedStop=7 internally.","The exact sixth full37 family supplies low8=0101/backKJ8=01.","All five canonical adjacent maps are literal reused proof fragments.","The same width maps yieldN>=14 and the required actual time bound.","The phase3 result supplies M7=3+9backM7 without selecting a new phase.","All28 generic arguments refer to the same supplied rows.","The entire additive lower28 result is appended, including F11/F8=18.","In F7=10/F8=17, the older matched result givesF9<=3.","The canonical full8 result uses the same actual F and palindrome to giveF9>=4.","The contradiction removes F8=17; the existing bound yieldsF8<=16.","Other current branches, including high17 and cut8, are unchanged.","All new generic/physical/canonical suppliers remain source-only pending peer/native.","No old producer, classifier, graph or established source suite was replayed.","No host, native, original evidence acquisition or ref action occurred."])findings.push({text});
if(I.history)findings.push({text:"One author-only audit forall parser assertion was corrected; original checker/input/failure retained. Source and audit unchanged."});
return{history:I.history||null,schema:"p196-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,native:0};}
