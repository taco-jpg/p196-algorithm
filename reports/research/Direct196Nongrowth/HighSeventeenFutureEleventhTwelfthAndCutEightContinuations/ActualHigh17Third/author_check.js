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

const np=B.old_nine_frame_path,nine=P.project(old.pal.right,np);
ok("nine-frame-exact-projection",d.body.includes("hExisting"+np.map(x=>"."+x).join("")+" hF17"),np);
ok("nine-frame-seventeen-guard",nine.kind==="arrow"&&P.compact(nine.left.raw)==="columnSumfU7=17",nine.left.raw);
const nf=P.spine(nine.right);ok("nine-frame-all-fourteen-fields",nf.length===14,nf.length);
ok("same-f8-zero",P.compact(nf[0].raw)==="columnSumfU8=0",nf[0].raw);
ok("same-two-m8-phases",nf[5].raw.includes("columnSum m N 8=6")&&nf[5].raw.includes("columnSum m N 8=15"),nf[5].raw);
const low=["0","1","0","1"],back=["1","0","1","1"];
for(let z=0;z<4;z++){ok("same-low9-"+z,nf[6+z].raw.endsWith("="+low[z]),nf[6+z].raw);ok("same-back9-"+z,nf[10+z].raw.endsWith("="+back[z]),nf[10+z].raw);}
let doub=P.project(old.pal.right,B.old_double_path);const dg=[];while(doub.kind==="arrow"){dg.push(P.compact(doub.left.raw));doub=doub.right;}
ok("double-zero-two-guards",JSON.stringify(dg)===JSON.stringify(["columnSumfU7=17","columnSumfU9=0"]),dg);
const matchedOld=P.spine(doub.right);ok("existing-f10-nine-field",P.compact(matchedOld[0].raw)==="(columnSumfU)10=9",matchedOld[0].raw);
ok("existing-f10-nine-projection",d.body.includes("hExisting.1.2 hF17 hF9")&&d.body.includes("hDouble.2.1"),B.old_double_path);
ok("whole-cut8-three-four-retained",cur.pal.right.left.raw.includes("columnSum f U 11=3 ∨ columnSum f U 11=4"),"new parent already contains cut8 join");
ok("same-prefix-seven",d.body.includes("hNine 6 (by decide) (by omega)")&&d.body.includes("exact hp.trans hr"),"same original interval, no added coefficient");

const cd=P.decl(B.canonical.source.raw,"theorem "+B.canonical.endpoint);
ok("canonical-seven-callers",cd.names.length===7,cd.names);
let cr=P.prop(cd.result);const cg=[];while(cr.kind==="arrow"){cg.push(P.compact(cr.left.raw));cr=cr.right;}
ok("canonical-five-conclusion-guards",JSON.stringify(cg)===JSON.stringify(["Palindrome(orbit196(t+7))","columnSumfW7=17","columnSumfW8=0","columnSumfW9=0","columnSumfW10=9"]),cg);
const cm={W:"U",ff:"nextF",a:"nextA",e:"nextE",d:"nextD"},ci=cr.raw.replace(/\b(W|ff|a|e|d)\b/g,x=>cm[x]);
ok("whole-canonical-five-field-result",P.compact(ci)===P.compact(B.canonical_instantiated),pin(ci));
const cf=P.spine(cr);ok("canonical-five-fields",cf.length===5,cf.length);
ok("canonical-room13",cf[0].raw.endsWith("13≤W"),cf[0].raw);
ok("canonical-f11-three-values",P.compact(cf[1].raw)==="ff11=0∨ff11=1∨ff11=9",cf[1].raw);
for(let z=0;z<3;z++)ok("canonical-correlated-arm-"+z,cf[2+z].kind==="arrow"&&cf[2+z].raw.includes("backCarry"),pin(cf[2+z].raw));
ok("canonical-all-actual-arguments",P.compact(d.body).includes(P.compact(B.canonical.endpoint+" t U f (by omega) hf (by omega) hPrefix7 hPal hF17 hF8 hF9 hF10")),"same canonical F and all derived guards");
ok("internally-derived-room11",d.body.includes("have hRoomThird : 11<N := by")&&d.body.includes("have hWidth13 : 13≤U := hFuture.1"),"13<=U and U=N+1");
const md=P.decl(B.matched.source.raw,"theorem "+B.matched.endpoint);
ok("matched-thirty-one-callers",md.names.length===31,md.names);
ok("matched-room-strengthening",P.compact(md.domain).includes("(hRoom:i+2<N)"),"same point i=9");
const mm={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"},mi=md.result.replace(/\b(m|k|j|c|b|f|i)\b/g,x=>mm[x]);
ok("entire-matched31-result",P.compact(mi)===P.compact(B.matched_instantiated),pin(mi));
const mc="(columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) N 9 hmA hkA hjA hcA hbA (by decide) hRoomThird hMGrow hKNG hJNG hCNG hBNG hMKBelow hKJ hJC hCB hBF hM8 ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩ hF9 (Or.inl hF10) hThird";
ok("matched-full-caller-list",P.compact(d.body).includes(P.compact(B.matched.endpoint+" "+mc)),mc);
ok("original-mk-map-restricted-only",d.body.includes("have hMKBelow : ∀ i, i<N →")&&d.body.includes("exact hMK i (by omega)"),"same map, no replacement witness");
ok("matched-f11-one-nine",P.compact(P.spine(P.prop(md.result))[1].raw)==="f(i+2)=1∨f(i+2)=9","no F11=0 survives");
ok("combined-complete-return",d.body.includes("refine ⟨hFuture,?_⟩"),"whole canonical result and whole matched result");

for(const [name,obj]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,matched_source:B.matched.source,matched_audit:B.matched.audit,canonical_source:B.canonical.source,canonical_audit:B.canonical.audit}))ok("input-pin-"+name,["git_blob","bytes","sha256"].every(k=>pin(obj.raw)[k]===obj.pin[k]),obj.pin);
for(const n of ["actual_high_seventeen_zero_guard_profiles","actual_high_seventeen_double_zero_restrictions"])ok("old-canonical-public-"+n,block(B.canonical.source.raw,"theorem "+n)===block(I.previous_canonical.raw,"theorem "+n),pin(block(B.canonical.source.raw,"theorem "+n)));
ok("old-matched-thirty-public",block(B.matched.source.raw,"theorem high_seventeen_double_zero_matched_two_column")===block(I.previous_matched.raw,"theorem high_seventeen_double_zero_matched_two_column"),"exact earlier public");
ok("settings-unchanged",O.source.raw.includes(B.settings),pin(B.settings));
ok("no-proof-placeholder",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"ordinary previously used tactics");
ok("no-new-public-premises",P.compact(d.domain)===P.compact(p.domain)&&B.extra.startsWith("columnSum f U 7=17 → columnSum f U 9=0 →"),"all new guards conclusion-side");
for(const text of [
"Author composition check only; source-only and uncompiled.",
"The whole current actual24 parent and its cut8 M11=2/F11=3-or4 result are retained exactly.",
"The same canonical j/k/m/w/J/K/N/Q and matchedStop are reused.",
"The existing future-palindrome implication encloses the new result; no actual caller is added.",
"The existing high17 frame supplies F8=0 and both M8 alternatives.",
"The previously attached matched30 result supplies F10=9 without a new premise.",
"The new canonical7 supplies width13 and the full F11=0/1/9 correlated profiles.",
"Width13 with the retained U=N+1 gives the matched31 interior room11<N.",
"The five canonical helpers and complete adjacent-row map proof are copied literally from the reviewed donor.",
"The exact retained ninth lower/reflected frame0101/1011 feeds the new matched31 at i=9.",
"The matched31 result eliminates F11=0 while preserving both F11=1/9 alternatives and every recorded carry field.",
"Both previous canonical publics and the previous matched30 public are byte-identical in their additive suppliers.",
"No supplier scalar proof, saved census or graph was replayed.",
"The new canonical successor and matched31 remain source-only and peer-pending in this author record.",
"No host, native, original acquisition, ref mutation or compiler action occurred."
])findings.push({text});
return{schema:"p196-high17-third-column-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,native:0};}
