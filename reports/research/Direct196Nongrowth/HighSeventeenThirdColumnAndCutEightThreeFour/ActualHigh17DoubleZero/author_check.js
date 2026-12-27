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
ok("older-nine-projection",d.body.includes("hExisting.1.1.1.1.1.2 hSeventeen"),B.old_nine_frame_path);
const nine=P.project(old.pal.right,B.old_nine_frame_path);ok("old-nine-guard",nine.kind==="arrow"&&P.compact(nine.left.raw)===P.compact("columnSum f U 7=17"),nine.left.raw);
const nf=P.spine(nine.right);ok("old-nine-complete-fourteen",nf.length===14,nf.length);
ok("old-m8-both",nf[5].raw.includes("columnSum m N 8=6")&&nf[5].raw.includes("columnSum m N 8=15"),nf[5].raw);
for(let z=0;z<4;z++){ok("old-low9-"+z,nf[6+z].raw.includes("carry"),nf[6+z].raw);ok("old-back9-"+z,nf[10+z].raw.includes("backCarry"),nf[10+z].raw);}
ok("old-f8-zero",nf[0].raw==="columnSum f U 8=0",nf[0].raw);
ok("all-fourteen-projected",d.body.includes("hF8Zero,_hK8,_hJ8,_hC8,_hB8,hM8,")&&d.body.includes("hKL9,hJL9,hCL9,hBL9,hKB9,hJB9,hCB9,hBB9"),"same older witness");
ok("internal-room",d.body.includes("have hStopLower : 7≤matchedStop := hRich.1.1")&&d.body.includes("have hN : 14≤N := by omega"),"no new width premise");
const cd=P.decl(B.canonical.source.raw,"actual_high_seventeen_double_zero_restrictions");
ok("canonical-seven-callers",cd.names.length===7,cd.names);
ok("canonical-same-application",P.compact(d.body).includes(P.compact("actual_high_seventeen_double_zero_restrictions t U f (by omega) hf (by omega) hPrefix7 hPal hSeventeen hF8Zero hF9")),"all guards derived inside supplier");
let cr=P.prop(cd.result);for(let z=0;z<4;z++){ok("canonical-conclusion-guard-"+z,cr.kind==="arrow",cr.left.raw);cr=cr.right;}
const cm={W:"U",ff:"doubleF",N:"doubleWidth",a:"doubleA",e:"doubleE",d:"doubleD",u:"doubleU",r:"doubleR",q:"doubleQ",s:"doubleS",v:"doubleT"};
const ci=cr.raw.replace(/\b(W|ff|N|a|e|d|u|r|q|s|v)\b/g,x=>cm[x]);
ok("whole-canonical-result",P.compact(ci)===P.compact(B.canonical_instantiated),pin(ci));
const cf=P.spine(cr);ok("canonical-ten-fields",cf.length===10,cf.length);
ok("canonical-f10-projection",cf[5].raw.includes("ff 10=9")&&cf[5].raw.includes("ff 10=18")&&d.body.includes("hForward.2.2.2.2.2.1"),cf[5].raw);
const md=P.decl(B.matched.source.raw,"high_seventeen_double_zero_matched_two_column");
ok("matched-thirty-callers",md.names.length===30,md.names);
const mm={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const mi=md.result.replace(/\b(m|k|j|c|b|f|i)\b/g,x=>mm[x]).replace(/\(9\+1\)/g,"10").replace(/\(9\+2\)/g,"11");
ok("whole-matched-thirty-result",P.compact(mi)===P.compact(B.matched_instantiated),pin(mi));
const call="(columnSum m N) (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B) (columnSum f U) N 9 hmA hkA hjA hcA hbA (by decide) (by omega) hMGrow hKNG hJNG hCNG hBNG hMKBelow hKJ hJC hCB hBF hM8 ⟨hKL9,hJL9,hCL9,hBL9⟩ ⟨hKB9,hJB9,hCB9,hBB9⟩ hF9 hF10";
ok("all-thirty-actual-arguments",P.compact(d.body).includes(P.compact("high_seventeen_double_zero_matched_two_column "+call)),call);
ok("actual-clocks-retained",d.body.includes("hMGrow hKNG hJNG hCNG hBNG"),"one growth then four nongrowth");
ok("no-f10-caller",!d.domain.includes("hF10")&&d.body.includes("have hF10 : columnSum f U 10=9 ∨ columnSum f U 10=18"),"only supplier conclusion");
ok("width-alias-distinct",B.canonical_instantiated.includes("let doubleWidth := U+3")&&!B.matched_instantiated.includes("doubleWidth"),"future width separated from same olderN");
ok("same-cut-binder-defined",cur.stop.binders==="matchedStop",cur.stop.binders);
const peer=JSON.parse(I.canonical_peer.raw);ok("qualified-peer637",peer.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&peer.counts.checks===637&&peer.counts.findings===20,peer.counts);
ok("current-canonical-peer-pin",JSON.stringify(peer.current).includes(B.canonical.source.pin.git_blob),peer.current);
ok("peer-whole-pin",pin(I.canonical_peer.raw).git_blob===B.canonical.independent.report,pin(I.canonical_peer.raw));
const meta=JSON.parse(O.metadata.raw);ok("metadata24",meta.endpoints[0].arity===24,meta.endpoints[0].arguments);
ok("metadata-whole-type",meta.endpoints[0].complete_type==="∀ "+d.domain+", "+d.result,pin(meta.endpoints[0].complete_type));
ok("metadata-expanded-audit",meta.endpoints[0].expanded_audit_type===da.result,pin(da.result));
ok("ordinary-source",!/(sorry|admit|native_decide|by_contra)/.test(O.source.raw),"no native");
for(const text of ["Whole current566022 actual24 parent is retained by exact source/audit inverse.","Same eight supplied older witnesses and same matchedStop remain unchanged.","The new conditional statement uses only existingPal/F7=17 plus conclusion-sideF9=0.","The existing high17 record suppliesF8=0 and bothM8=6/15.","All incoming ninth lower/reflected ports come from that same record.","The literal canonical map frame supplies the five exact physical maps.","The current canonical7 theorem derives width12 and all required future guards internally.","Its whole10-field seventh-iterate result remains in the new conclusion.","F10=9or18 is derived from that canonical conclusion, never added as a caller.","The new full30 supplier is applied exactly at index9.","Both generic alternatives and all next lower/reflected ports are preserved.","The generic result strengthens the actual branch toF10=9.","Fresh future let aliases prevent capture of the olderN/c/d row names.","The previous10/11 F8<=16 result and every cut8 result survive in the parent.","Independent637+20 is reused without replay; generic30 remains source-only with its review separately pending.","No old producer, scalar census, original, host, native or ref operation was performed."])findings.push({text});
return{schema:"p196-high17-double-zero-actual24-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,native:0};}
