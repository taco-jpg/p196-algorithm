function reviewHead749Source(input,U,gitBlob){
 "use strict";
 const checks=[],check=(id,pass,observed=null)=>checks.push({id,pass:pass===true,observed});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fp=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob_sha1:gitBlob(U.utf8encode(s))});
 const p=input.api,src=input.source.content,audit=input.audit.content,M=p.module,E=M+".three_step_head749_predecessor_thirds";
 const white=s=>s.replace(/\s+/g," ").trim();
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===(b.git_blob_sha1||b.git_blob);
 function file(name,record,pin){const x=fp(record.content);check(name+" Git body identity",x.git_blob_sha1===record.sha);if(pin)check(name+" exact declared fingerprint",samePin(x,pin));return x;}
 const sourcePin=file("new source",input.source,p.source),auditPin=file("new audit",input.audit,p.audit);
 check("exact paired source/audit origin",p.source.commit===input.origin&&p.audit.commit===input.origin&&input.origin==="5009ba198e6cd3db23963d98884aaf9b99fd300d");
 check("exact source path",p.source.path===input.prefix+"/sources/OuterSevenFourNinePredecessorThirds.lean.txt");
 check("exact audit path",p.audit.path===input.prefix+"/sources/ImportedAudit.lean.txt");
 for(const[name,r]of Object.entries(input.documents)){
  const expected=input.authorReadback.readbacks.find(x=>x.path===input.prefix+"/"+name);
  file("author document "+name,r,expected);
 }
 for(const[role,r,pin]of[["source",input.source,sourcePin],["audit",input.audit,auditPin]]){
  const actual=input.finalSourceDirectory.find(x=>x.path===p[role].path);
  check("final author packet retains "+role,!!actual&&actual.sha===pin.git_blob_sha1&&actual.size===pin.bytes);
 }
 check("one public declaration",eq([...src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),["three_step_head749_predecessor_thirds"]));
 const privateNames=[...src.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 check("four exact private scalar helpers",eq(privateNames,["eighteen_second_cut_zero","last_third_nine","growing_nine_inverse","initial_third_profile"]));
 check("no additional definitions or axiom declarations",!/^(?:noncomputable\s+|unsafe\s+)?(?:axiom|opaque|def|constant|abbrev|structure|inductive)\s/m.test(src));
 check("source namespace opening and closing exact",src.includes("namespace "+M+"\n")&&src.endsWith("end "+M+"\n"));
 const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("one exact direct source import",eq(imports(src),["P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport"]));
 check("audit imports only current module",eq(imports(audit),[M]));
 const opts=s=>[...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]);
 const expectedOptions=["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"];
 check("exact source options",eq(opts(src),expectedOptions));
 check("audit options identical",eq(opts(audit),expectedOptions));
 const queries=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("exact fully qualified source query",eq(queries(src),[E]));
 check("exact fully qualified audit query",eq(queries(audit),[E]));
 check("one expanded imported example",([...audit.matchAll(/^example\b/gm)]).length===1);
 check("no check-only replacement for full type",!/^#check\b/m.test(audit));
 const marker="theorem three_step_head749_predecessor_thirds\n",start=src.indexOf(marker)+marker.length;
 const publicType=src.slice(start,src.indexOf(" := by",start));
 const as=audit.indexOf("example\n")+8,expanded=audit.slice(as,audit.indexOf(" :=",as));
 const intended=String.raw`    (s : Nat → Nat) (L : Nat) (ha : Admissible L s)
    (h0 : (iterPairs s L 3).2 0 = 7)
    (h1 : (iterPairs s L 3).2 1 = 4)
    (h2 : (iterPairs s L 3).2 2 = 9) :
    (iterPairs s L 2).2 2 = 9 ∧
      carry (iterPairs s L 2).2 ((iterPairs s L 2).1 - 3) = 0 ∧
      ((s 2 = 0 ∧ (iterPairs s L 1).2 2 = 0 ∧
        carry s (L - 3) = 0 ∧
        carry (iterPairs s L 1).2 ((iterPairs s L 1).1 - 2) = 0) ∨
       (s 2 = 4 ∧ (iterPairs s L 1).2 2 = 9 ∧
        carry s (L - 3) = 1 ∧
        carry (iterPairs s L 1).2 ((iterPairs s L 1).1 - 2) = 1 ∧
        carry (iterPairs s L 1).2 ((iterPairs s L 1).1 - 3) = 1))`;
 check("full intended public contract exact",publicType===intended);
 check("full imported audit contract byte equality",expanded===publicType);
 check("author full-type value exact",p.full_public_type===publicType);
 check("633-byte original type fingerprint",samePin(fp(publicType),p.full_public_type_pin)&&fp(publicType).bytes===633);
 check("629-byte existing parser trimmed framing",fp(publicType.trim()).bytes===629&&publicType.trim()===expanded.trim());
 check("six exact parameters and hypotheses",eq([...publicType.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(m=>m[1]),["s","L","ha","h0","h1","h2"]));
 check("six imported arguments in exact order",white(audit.slice(audit.indexOf(" :=",as)+3,audit.indexOf("#print axioms")))===(E+" s L ha h0 h1 h2"));
 function header(body,name,kind="theorem"){
  const re=new RegExp("^(?:private )?"+kind+" "+name+"\\b","m"),m=re.exec(body);if(!m)return null;
  return body.slice(m.index,body.indexOf(":=",m.index)).trimEnd();
 }
 const providerBodies=input.providerSources,providerReviews=input.providerReviews;
 for(const provider of p.providers){
  const body=providerBodies[provider.module],review=providerReviews[provider.module];
  check(provider.module+" source body exact",samePin(file("provider "+provider.module,body),provider.source));
  check(provider.module+" genuine source review exact",samePin(file("provider review "+provider.module,review),provider.source_api_review));
  check(provider.module+" native status remains pending",provider.accepted_object===null&&/NATIVE_PENDING/.test(provider.recorded_status));
 }
 const H=p.providers[0];
 check("Head74 exact reused public header",header(providerBodies[H.module].content,H.endpoint)===H.exact_header);
 check("Head74 five arguments and width-only projection",src.includes("(three_step_head74_third_support s L ha h0 h1).1"));
 for(const item of p.exact_reused_api_headers){
  check("reused exact API header "+item.endpoint,header(providerBodies[item.module].content,item.endpoint)===item.header);
  check("reused actual application "+item.endpoint,white(src).includes(white(item.call)));
 }
 const matrix=p.exact_reused_api_headers[0];
 check("exact Head312 record fields",providerBodies[matrix.module].content.includes(matrix.returned_record_definition));
 const foundationPin=file("accepted Foundation source",input.foundation,p.foundation.source);
 for(const h of p.foundation.exact_headers)check("Foundation exact header "+h.name,header(input.foundation.content,h.name)===h.header);
 check("iterPairs exact same-history recursion",input.foundation.content.includes("def iterPairs (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat)\n  | 0 => (L,q)\n  | k+1 =>\n    let prev := iterPairs q L k\n    (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)"));
 check("admissible projections support all bounds and symmetry",input.foundation.content.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧"));
 check("Nat mod_add_div exact accepted usage",input.foundation.content.includes("exact Nat.mod_add_div _ _"));
 const body=src.slice(src.indexOf(" := by",start)+6,src.indexOf("#print axioms",start));
 const essentials=[
 ["same V/R/Q aliases","let V := iterPairs s L 1\n  let R := iterPairs s L 2\n  let Q := iterPairs s L 3"],
 ["same V admissibility","iterPairs_admissible s L 1 ha"],
 ["same R admissibility","iterPairs_admissible s L 2 ha"],
 ["actual last head boundary","head117_fourth_incoming_boundary R.2 R.1 haR hnextW\n    (Or.inr (Or.inl ⟨hnext0, hnext1⟩))"],
 ["actual head312 history","two_step_head312_clock_matrix s L ha hR0 hR1"],
 ["actual matrix row conversion","change Head312ClockMatrix s V.2 R.2 L V.1 R.1 at hmatrix"],
 ["actual matrix projections","⟨hL4, hR5, hVL, _, hcS, hcV, hS0, hS1, hV0, hV1, _, _⟩"],
 ["S high-third quotient","(folded_carry_transition s L 2 hSi2 ha.2.2.2.1).2"],
 ["S actual high cut normalized","rw [show L - 1 - 2 = L - 3 by omega, hScut2] at hShigh"],
 ["S third emission","folded_emission_no_overflow s L 2 hSi2 ha.2.2.2.1 hcS"],
 ["V high-third quotient","(folded_carry_transition V.2 V.1 2 hVi2 haV.2.2.2.1).2"],
 ["V actual delayed high digit","folded_delay_update V.2 V.1 1 hVi1 haV.2.2.2.1"],
 ["V actual growing emission","folded_emission_overflow V.2 V.1 2 hVi2 hcV"],
 ["R high-third quotient","(folded_carry_transition R.2 R.1 2 hRi2 haR.2.2.2.1).2"],
 ["R actual boundary cut normalized","rw [show R.1 - 1 - 2 = R.1 - 3 by omega, hRcut2] at hRhigh"],
 ["R actual nongrowing emission","folded_emission_no_overflow R.2 R.1 2 hRi2 haR.2.2.2.1 hcR"],
 ["actual Q terminal third","have hQ2 : Q.2 2 = 9 := h2"],
 ["essential V quotient substitution","rw [hlast.1, hVhigh] at hVemit"],
 ["actual V third admissible bound","(haV.2.2.1 2 hVi2) hVcut3bound hVemit"],
 ["actual S quotient orientation","hScut3bound hShigh.symm hSemit2"],
 ["zero correlated output","Or.inl ⟨hx, hzero.1, hcut, hVhigh.trans hzero.2⟩"],
 ["nine correlated output","Or.inr ⟨hx, hnine.1, hcut, hVhigh.trans hnine.2.2, hnine.2.1⟩"]
 ];
 for(const[id,text]of essentials)check(id,body.includes(text));
 check("actual quotient substitution precedes inverse use",body.indexOf("rw [hlast.1, hVhigh] at hVemit")<body.indexOf("have hVinverse := growing_nine_inverse"));
 check("all scalar applications retain same actual cuts",
  white(body).includes("last_third_nine (V.2 2) (carry V.2 (V.1 - 2)) (R.2 2) (carry R.2 (R.1 - 3)) hVcut2bound hVemit hRhigh.symm (hQ2.symm.trans hRemit)")&&
  white(body).includes("growing_nine_inverse (V.2 2) (carry V.2 (V.1 - 3)) (haV.2.2.1 2 hVi2) hVcut3bound hVemit")&&
  white(body).includes("initial_third_profile (s 2) (carry s (L - 3)) (V.2 2) hScut3bound hShigh.symm hSemit2"));
 const privateHeaders=privateNames.map(name=>({name,header:header(src,name)}));
 const privateNatCounts=privateHeaders.map(x=>({name:x.name,count:[...x.header.matchAll(/\(([^():]+) : Nat\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0)}));
 check("private contexts have 1/4/2/3 Nat parameters",eq(privateNatCounts.map(x=>x.count),[1,4,2,3]));
 check("no unverified admissions",!/\b(?:sorry|admit|native_decide)\b/.test(src)&&!/\b(?:sorry|admit|native_decide)\b/.test(audit));
 check("no unsupported by_contra",!/\bby_contra\b/.test(src));
 check("no warning or elaboration suppression",!/(?:warningAsError\s+false|linter\.|skipKernelTC|set_option\s+debug|unsafe|implemented_by|extern)/.test(src));
 check("no state or table enumeration source",!/(?:Fin\.|List\.range|List\.ofFn|native_decide|#eval|#reduce)/.test(src));
 check("small numeral proofs only use kernel decide",eq([...src.matchAll(/by decide\s*:\s*([^)]+)/g)].map(m=>m[1].trim()),["3 ≤ 5","1 < 4","2 < 4","1 < 4","2 < 4","2 < 5"]));
 check("actual cuts not independent public bits",!/\((?:a|b|c|e)\s*:/.test(publicType));
 check("all source pending statuses honest",p.independent_source_review===null&&p.native.object===null&&p.native.strict_compile===null&&p.native.same_object_replay===null&&p.native.full_type_axiom_audit===null&&p.native.invocations===0);
 check("new hypothesis flags all false",Object.values(p.new_assumptions).every(x=>x===false));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-head749-independent-static-source-checks-v1",reviewed_commit:input.origin,status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,source:sourcePin,audit:auditPin,full_public_type:publicType,full_expanded_type:expanded,full_type_pin:fp(publicType),trimmed_type_pin:fp(publicType.trim()),private_headers:privateHeaders,private_nat_counts:privateNatCounts,foundation:foundationPin,native_calls:0,original_validator_calls:0,artifact_payload_reads:0,new_enumeration_calls:0};
}
