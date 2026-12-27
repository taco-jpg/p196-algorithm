"use strict";
function review(R){
 const I=JSON.parse(R.build_input.raw),H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return {decl,compact,prop,spine,project,trimComments};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[];const ok=(name,value,evidence)=>{if(!value)throw Error(name);checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const block=(s,m)=>{const p=s.indexOf(m);if(p<0)throw Error("missing block "+m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();};
 function layout(result){let n=P.prop(result);if(n.kind==="forall")n=n.body;let b=n.right;while(b.kind==="arrow")b=b.right;const fields=P.spine(b.body);let st=fields.at(-1);while(st.kind==="arrow")st=st.right;const sf=P.spine(st.body);return {whole:n,exists:b,fields,stop:st,stopFields:sf,pal:sf.at(-1)};}
 const bodies={build_input:R.build_input,builder:R.builder,donor:R.extraction_donor,large_peer:R.reused_independent_large36,parent_source:I.parent.source,parent_audit:I.parent.audit,large_source:I.large.source,large_audit:I.large.audit,large_metadata:I.large.metadata,older_source:I.older_profiles.source,older_audit:I.older_profiles.audit,earlier_source:{raw:I.older_f6.raw,pin:I.older_f6.pin},helper_donor:I.dependencies.canonical_helper_donor.source,...R.outputs};
 for(const [name,b]of Object.entries(bodies))ok("complete-pin:"+name,same(pin(b.raw),b.pin),b.pin);
 const rebuild=new Function(R.builder.raw)(),B1=rebuild(JSON.parse(R.build_input.raw)),B2=rebuild(JSON.parse(R.build_input.raw));
 for(const name of Object.keys(R.outputs)){ok("saved-output-reproduction:"+name,same(B1[name],R.outputs[name]));ok("two-builds-identical:"+name,same(B1[name],B2[name]));}
 const s=R.outputs.source.raw,a=R.outputs.audit.raw,d=P.decl(s,"theorem "+I.endpoint),old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),ad=P.decl(a,"example"),oldAd=P.decl(I.parent.audit.raw,"example");
 const L=layout(d.result),O=layout(old.result),A=layout(ad.result),OA=layout(oldAd.result),meta=JSON.parse(R.outputs.metadata.raw),ledger=JSON.parse(R.outputs.ledger.raw);
 ok("complete24-arity",d.names.length===24);
 ok("complete24-argument-order",same(d.names,old.names));
 ok("complete24-literal-domain",d.domain===old.domain);
 ok("whole-source-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===old.header);
 const oldFq=I.parent.module+"."+I.parent.endpoint,newFq=I.module+"."+I.endpoint;
 const inverseAudit=a.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newFq).join(oldFq).replace(I.auditNewPal,I.auditOldPal);
 ok("whole-expanded-audit-inverse",inverseAudit===I.parent.audit.raw);
 ok("single-source-public",same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[I.endpoint]));
 ok("audit-complete-quantifier",ad.result.startsWith("∀")&&ad.result.includes(old.domain));
 ok("audit-domain-retention",ad.result.replace(I.auditNewPal,I.auditOldPal)===oldAd.result);
 ok("audit-applies-all24",a.includes("exact "+newFq+" "+d.names.join(" ")));
 ok("audit-axiom-exact",a.includes("#print axioms "+newFq));
 ok("metadata-complete-type",meta.endpoints[0].complete_type==="∀ "+d.domain+", "+d.result);
 ok("metadata-expanded-audit",meta.endpoints[0].expanded_audit_type===ad.result);
 ok("metadata24",meta.endpoints[0].arity===24&&same(meta.endpoints[0].arguments,d.names));
 ok("old-whole-parent-left-retained",L.whole.left.raw===O.whole.left.raw);
 ok("same-eight-witness-binders",L.exists.binders===O.exists.binders);
 ok("outer-record12",L.fields.length===12&&O.fields.length===12);
 for(let i=0;i<11;i++)ok("retained-outer-field:"+i,L.fields[i].raw===O.fields[i].raw);
 ok("same-stop-binder",L.stop.binders===O.stop.binders&&L.stop.binders==="matchedStop");
 ok("same-stop-eight-fields",L.stopFields.length===8&&O.stopFields.length===8);
 for(let i=0;i<7;i++)ok("retained-stop-field:"+i,L.stopFields[i].raw===O.stopFields[i].raw);
 ok("palindrome-guard-unchanged",L.pal.left.raw===O.pal.left.raw&&L.pal.left.raw==="Palindrome (orbit 196 (t+7))");
 ok("entire-old-pal-body-retained",L.pal.right.left.raw===O.pal.right.raw);
 ok("only-new-small-phase-result",P.compact(L.pal.right.right.raw)===P.compact(I.extra));
 ok("expanded-audit-whole-pal-retained",A.pal.right.left.raw===OA.pal.right.raw);
 ok("expanded-audit-new-result",P.compact(A.pal.right.right.raw)===P.compact(I.extra));
 const proof=d.body;
 for(const [label,path,guard]of [["older_high",I.projections.older_high,"14≤columnSum f U 7"],["at_seven",I.projections.at_seven,"14≤columnSum f U 7"],["nine_frame",I.projections.nine_frame,"columnSum f U 7=17"]]){
  const n=P.project(O.pal.right,path);ok("old-projection-guard:"+label,n.kind==="arrow"&&P.compact(n.left.raw)===P.compact(guard));
 }
 const nine=P.project(O.pal.right,I.projections.nine_frame).right,fields=P.spine(nine);
 ok("whole-nine-frame14",fields.length===14);
 for(const [i,term]of [[5,"columnSum m N 8=6 ∨ columnSum m N 8=15"],[6,"carry (columnSum k K) 9=0"],[10,"backCarry (columnSum k K) (N+1) 9=1"],[11,"backCarry (columnSum j J) (N+1) 9=0"]])
 ok("retained-nine-field:"+i,P.compact(fields[i].raw)===P.compact(term));
 const helperDonors=[I.dependencies.canonical_helper_donor.source.raw,I.older_f6.raw];
 for(const n of I.helper_names){
  const target=block(s,"private theorem "+n),donor=helperDonors.find(z=>z.includes("private theorem "+n));
  ok("literal-helper:"+n,!!donor&&target===block(donor,"private theorem "+n));
 }
 ok("seven-helpers-only",same([...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),I.helper_names));
 ok("unchanged-settings",s.includes(I.settings));
 ok("no-proof-shortcut",!/\b(sorry|admit|unsafe|native_decide|implemented_by|by_contra)\b/.test(P.trimComments(proof)));
 ok("parent-full24-application",proof.includes(I.parent.endpoint+"\n      "+d.names.join(" ")));
 ok("earlier-full24-application",proof.includes(I.older_f6.endpoint+"\n      "+d.names.join(" ")));
 const ed=P.decl(I.older_f6.raw,"theorem "+I.older_f6.endpoint);
 ok("earlier-domain-same24",P.compact(ed.domain)===P.compact(d.domain));
 ok("retained-parent-first-projection",proof.includes("refine ⟨hParent.1,?_⟩"));
 ok("retained-pal-first-projection",proof.includes("refine ⟨hExisting,?_⟩"));
 ok("same-public-witness-return",proof.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,\n    hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"));
 ok("same-stop-return",proof.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,\n    hNine,hRoomF,hSelected,?_⟩"));
 for(const line of [
 "have hOlder := hExisting.1.1.2 hHigh",
 "have hAtSeven : matchedStop=7 := (hExisting.1.1.1.2 hHigh).1",
 "have hNineFrame := hExisting.1.2 hSeventeen",
 "have hN : 14≤N := by omega",
 "have ht : 12≤t := by omega",
 "have hQ0N : Q0=N := hQ0N0.trans hN0",
 "exact (hMColumns 7 (by omega)).symm.trans hSmall.1",
 "exact (hSM i hi).trans (hMColumns i (by omega))",
 "exact ⟨hKLow9,hKBack9,hJBack9⟩"])
 ok("exact-composition-line:"+line,proof.includes(line));
 const cleanIndent=x=>x.split("\n").map(l=>l.trim()).join("\n").trim();
 ok("earlier-record-extraction-literal",cleanIndent(R.extraction_donor.raw).includes(cleanIndent(I.fragments.olderRecordExtraction)));
 ok("canonical-frame-literal-prefix",R.extraction_donor.raw.includes(I.fragments.canonicalFrame));
 ok("old-profile-setup-literal",cleanIndent(R.extraction_donor.raw).includes(cleanIndent(I.fragments.profileSetup)));
 for(const row of [["m0","m","N0","N","t-8"],["w0","w","Q0","Q","t-11"]])
 ok("same-canonical-row:"+row[0],proof.includes("(orbit 196 ("+row[4]+")) "+row[0]+" "+row[1]+" "+row[2]+" "+row[3]));
 for(const [name,type]of [["hmQ","Admissible Q0 (columnSum m N)"],["hkQ","Admissible (Q0+1) (columnSum k K)"],["hjQ","Admissible (Q0+1) (columnSum j J)"],["hMGrowQ","carry (columnSum m N) Q0=1"],["hKNGQ","carry (columnSum k K) (Q0+1)=0"]])
 ok("normalized-current-width:"+name,proof.includes("have "+name+" : "+type+" := by\n      rw [hQ0N]"));
 for(const [name,type]of [["hMK9Q","nextColumns (columnSum m N) Q0 9=columnSum k K 9"],["hKJ9Q","nextColumns (columnSum k K) (Q0+1) 9=columnSum j J 9"]])
 ok("same-adjacent-map-at9:"+name,proof.includes("have "+name+" : "+type+" := by\n      rw [hQ0N]"));
 function args(s){const r=[];let q="",st=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s.trim()){if(/\s/.test(c)&&!st.length){if(q){r.push(q);q="";}continue;}q+=c;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(st.pop()!==pairs[c])throw Error("argument delimiter");}}if(st.length)throw Error("unclosed argument");if(q)r.push(q);return r;}
 const needle="exact OlderSmallMatchedEighth.older_large_matched_nine_frame_impossible",call=args(proof.slice(proof.indexOf(needle)+needle.length));
 const expected=["(columnSum x T)","(columnSum w0 Q0)","(columnSum v0 R0)","(columnSum s0 P0)","(columnSum m N)","(columnSum k K)","(columnSum j J)","T","Q0","hxA","hw0A","hv0A","hs0A","hmQ","hkQ","hjQ","(by omega)","hQT","hXGrow","hWRecord0.2.2.2.1","hVZeroQ","hSZeroQ","hMGrowQ","hKNGQ","(fun i hi => hXW i (by omega))","hWV","hVS","hSMCurrent","hMK9Q","hKJ9Q","⟨hWLow8,hVLow8,hSLow8⟩","⟨hWBack8,hVBack8,hSBack8⟩","hX7","hXLow8","hM8Cases","hNinthQ"];
 ok("full36-argument-count",call.length===36,call);
 for(let i=0;i<expected.length;i++)ok("full36-argument:"+i,P.compact(call[i])===P.compact(expected[i]));
 const largeD=P.decl(I.large.source.raw,"theorem older_large_matched_nine_frame_impossible");
 ok("full36-supplier-arity",largeD.names.length===36);
 ok("full36-supplier-result",largeD.result==="False");
 const profiles=P.decl(I.older_profiles.source.raw,"theorem older_matched_seventh_profiles");
 ok("older-profiles-full27",profiles.names.length===27);
 const first=P.prop(profiles.result).left;
 ok("older-profile-M6-guard",P.compact(first.left.raw)==="m6=3");
 const both=P.spine(first.right).at(-1),small=P.spine(both.left),large=P.spine(both.right);
 ok("both-older-phases-kept",P.compact(small[0].raw)==="m7=3"&&P.compact(large[0].raw)==="m7=12");
 for(const [i,t]of [[4,"carry w 8=0"],[5,"carry v 8=1"],[6,"carry s 8=0"],[7,"backCarry w Q 8=0"],[8,"backCarry v Q 8=1"],[9,"backCarry s Q 8=1"],[10,"x 7=3+9*backCarry x P 7"],[11,"carry x 8=backCarry x P 7"]])
 ok("large-phase-supplies-port:"+i,P.compact(large[i].raw)===P.compact(t));
 ok("no-new-domain-palindrome",!d.domain.includes("Palindrome")&&!d.domain.includes("matchedStop")&&!d.domain.includes("hNinth"));
 ok("sole-new-result-conditional",L.pal.right.right.kind==="arrow"&&P.compact(L.pal.right.right.left.raw)==="columnSumfU7=17"&&P.compact(L.pal.right.right.right.raw)==="columnSummN7=3");
 ok("old-small-ninth-conclusion-retained",L.pal.right.left.raw.includes("columnSum f U 9≠8")&&L.pal.right.left.raw.includes("columnSum f U 10=0 ∨ columnSum f U 10=18"));
 ok("both-M8-arms-retained",L.pal.right.left.raw.includes("columnSum m N 8=6 ∨ columnSum m N 8=15"));
 ok("large36-peer460-reused",JSON.parse(R.reused_independent_large36.raw).counts.checks===460);
 ok("no-native-provenance-promotion",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native===0);
 return {schema:"p196-actual-seventeen-small-phase-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:R.findings.length},source:R.outputs.source.pin,audit:R.outputs.audit.pin,metadata:R.outputs.metadata.pin,parent:I.parent.source.pin,public:{name:I.endpoint,arity:d.names.length,arguments:d.names,domain:d.domain,added_result:I.extra},full36_call:call,checks,findings:R.findings,build_history:I.build_history,qualifications:I.qualifications,performed:{two_whole_builds_identical:true,whole_parent_and_audit_inverse:true,same_witness_and_domain_checked:true,independent_supplier_reviews_reused:true,supplier_arithmetic_reproved:false,census:false,native:false,host:false,provider_original_acquisition:false,ref_mutation:false}};
}
