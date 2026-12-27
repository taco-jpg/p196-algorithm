function reviewWidthSeven(I,U,G,P){
 const checks=[],C=(id,ok)=>checks.push({id,status:ok?"PASS":"FAIL"}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const H=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 const c=I.candidate,S=c.source.text,A=c.audit.text,D=P.declarations(S),d=D[0],AE=P.auditExamples(A),N=["k","W","d","hk","hcanon","hW","h0","h1","h2"],E=c.module+"."+c.endpoint;
 function balanced(t){const stack=[],pairs={")":"(","]":"[","}":"{"};for(const x of t){if("([{".includes(x))stack.push(x);if(")]}".includes(x)&&stack.pop()!==pairs[x])return false;}return stack.length===0;}
 C("current-source-identity",pinEq(H(S),c.source.pin));C("current-audit-identity",pinEq(H(A),c.audit.pin));
 C("current-source2401",c.source.pin.bytes===2401);C("current-audit655",c.audit.pin.bytes===655);
 C("source-actual-origin",c.source.origin.commit===c.origin&&c.origin===I.author.core.sha);
 C("audit-actual-origin",c.audit.origin.commit===c.origin);
 C("source-exact-path",c.source.origin.path.endsWith("/sources/ThirteenSixteenNineWidthSeven.lean.txt"));
 C("audit-exact-path",c.audit.origin.path.endsWith("/sources/ImportedAudit.lean.txt"));
 C("one-public-theorem",D.length===1&&d.kind==="theorem"&&!d.private&&d.name===c.endpoint);
 C("exact-source-imports",eq(S.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.ThirteenSixteenNineIncomingProfile","import P196.Actual196NongrowthAdjacency.ThreeNineTwoSixEighteenFourIncomingProfile"]));
 C("exact-audit-import",eq(A.match(/^import .+$/gm),["import "+c.module]));
 C("source-namespace",S.includes("namespace "+c.module+"\n")&&S.trimEnd().endsWith("end "+c.module));
 for(const [name,t]of[["source",S],["audit",A]]){
  C(name+"-open-scope",t.includes("open DecimalDigits FoldedDecimal Lychrel196"));
  C(name+"-implicit-false",t.includes("set_option autoImplicit false"));
  C(name+"-async-false",t.includes("set_option Elab.async false"));
  C(name+"-balanced",balanced(t));
  C(name+"-no-holes",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(t));
 }
 C("public-full-nine",eq(P.explicitArguments(d.raw_type),N));
 C("one-literal-full-audit",AE.length===1&&AE[0].raw_type===d.raw_type);
 C("raw-type211",H(d.raw_type).bytes===211);C("trim-type205",H(d.raw_type.trim()).bytes===205);
 C("current-type-equals-original",d.raw_type===c.raw_type);
 C("full-audit-application",AE[0].body.trim().replace(/^by\s+exact\s+/,"").replace(/\s+/g," ")===E+" "+N.join(" "));
 C("current-api-source-origin",c.api.source_commit===c.origin&&c.api.source.commit===c.origin&&c.api.audit.commit===c.origin);
 C("current-api-public-map",c.api.raw_public_types[E]===d.raw_type&&c.api.full_public_types[E]===d.raw_type.trim());
 C("current-api-audit-map",c.api.raw_expanded_types[E]===AE[0].raw_type&&c.api.full_expanded_types[E]===AE[0].raw_type.trim());
 C("no-extra-clock-premise",d.raw_type.includes("(hk : 0 < k)")&&!d.raw_type.includes("2 ≤ k")&&!d.raw_type.includes("3 ≤ k"));
 C("width-four-caller",d.raw_type.includes("(hW : 4 ≤ W)"));
 C("three-exact-current-sums",["columnSum d W 0 = 13","columnSum d W 1 = 16","columnSum d W 2 = 9"].every(t=>d.raw_type.includes(t)));
 C("only-width-result",d.raw_type.endsWith("7 ≤ W "));
 C("source-single-axiom-print",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[c.endpoint]));
 C("audit-single-axiom-print",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[E]));
 const providerTypes={};
 for(const [key,p]of Object.entries(I.providers)){
  for(const [role,e]of Object.entries({source:p.source,review:p.review,receipt:p.receipt})){
   C(key+"-"+role+"-pin",pinEq(H(e.text),e.pin));
   if(e.origin.bytes!==undefined)C(key+"-"+role+"-origin-pin",pinEq(e.pin,e.origin));
  }
  const r=JSON.parse(p.review.text),defs=P.declarations(p.source.text);
  C(key+"-review-status",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0);
  C(key+"-pending-native",r.native_acceptance===false);
  C(key+"-same-reviewed-source",r.source.commit===p.source.origin.commit&&r.source.path===p.source.origin.path&&pinEq(p.source.pin,r.source));
  C(key+"-actual-review-final",p.final_metadata.sha===p.final&&p.final_metadata.parents.length===1&&p.final_metadata.parents[0].sha===p.review.origin.commit);
  const endpoint=key==="one"?"actual196_thirteen_sixteen_nine_incoming_profile":"actual196_six_eighteen_four_two_predecessor_profile",def=defs.find(x=>x.name===endpoint),fq=r.module+"."+endpoint;
  C(key+"-complete-source-type-equals-review",def&&def.raw_type===r.raw_public_types[fq]);
  C(key+"-nine-provider-callers",def&&eq(P.explicitArguments(def.raw_type),N));
  providerTypes[key]=def.raw_type;
 }
 const t1=providerTypes.one,t2=providerTypes.two;
 for(const [name,token]of [["same-row","Canonical (orbit 196 (k-1)) r L"],["lower-and-width","6 ≤ L ∧ L = W"],["both-wraps","[6,18,4+5*z]"],["bit","z ≤ 1"],["corner","(L = 6 → z = 0)"]])C("first-provider-"+name,t1.includes(token));
 C("second-provider-prefix",["columnSum d W 0 = 6","columnSum d W 1 = 18","columnSum d W 2 = 4"].every(t=>t2.includes(t)));
 C("second-provider-positive-clock",t2.includes("(hk : 0 < k)"));
 C("second-provider-width-four",t2.includes("(hW : 4 ≤ W)"));
 C("second-provider-width-seven",t2.includes("7 ≤ W ∧ ∃ r s : Nat → Nat"));
 C("first-exact-full-call",S.includes("k W d hk hcanon hW h0 h1 h2"));
 C("first-sixteen-fields",S.includes("⟨hW6,r,L,z,hprev,ha,hL6,hLW,hng,hstep,hcols,hz,hprefix,\n      hlow,hhigh,hcorner⟩"));
 C("local-width-seven-subgoal",S.includes("have hL7 : 7 ≤ L := by"));
 C("explicit-contradiction",S.includes("apply Decidable.byContradiction\n    intro hsmall")&&!/\bby_contra\b/.test(S));
 C("local-six-and-corner",S.includes("have hsix : L = 6 := by omega\n    have hz0 : z = 0 := hcorner hsix"));
 C("corner-not-selected-before-width-branch",S.indexOf("have hL7")<S.indexOf("have hz0"));
 C("earlier-positive-clock",S.includes("have htime : 0 < k-1 := by"));
 C("foundation-clock-direct-application",S.includes("DecimalWidthGrowth.numeric196_width_bounds (k-1)"));
 C("same-r-canonical-width",S.includes("(orbit 196 (k-1)) r L hprev).symm.trans"));
 C("same-e-canonical-width",S.includes("(orbit 196 (k-1)) e Q he)"));
 C("same-L-Q-equality",S.includes("have hLQ : L = Q :="));
 for(const index of [0,1,2])C("same-prefix-projection-"+index,S.includes("congrArg (fun xs : List Nat => xs["+index+"]!) hprefix"));
 C("first-extracted-column",S.includes("have hp0 : columnSum r L 0 = 6"));
 C("second-extracted-column",S.includes("have hp1 : columnSum r L 1 = 18"));
 C("third-extracted-column",S.includes("have hthird : columnSum r L 2 = 4+5*z"));
 C("local-third-specialization",S.includes("simpa only [hz0, Nat.mul_zero, Nat.add_zero] using hthird"));
 C("second-exact-same-row-call",S.includes("(k-1) L r htime hprev (by omega) hp0 hp1 hp2).1"));
 C("only-two-provider-applications",(S.match(/IncomingProfile\.actual196_/g)||[]).length===2);
 C("final-width-transport",S.includes("hLW")&&d.body.trim().endsWith("omega"));
 C("foundation-whole-pin",pinEq(H(I.foundation.text),I.foundation.pin));
 const fd=P.declarations(I.foundation.text),clock=fd.filter(x=>x.name==="numeric196_width_bounds"),length=fd.filter(x=>x.name==="decimalLength_of_canonical");
 C("foundation-clock-api",clock.length===1&&clock[0].raw_type.includes("2*W ≤ K+7"));
 C("foundation-length-api",length.length===1&&length[0].raw_type.includes("(hc : Canonical n d L) : decimalLength n = L"));
 C("foundation-Std-only",I.foundation.text.startsWith("import Std\n"));
 C("exact-correction-forward",I.prepared_history.old_source.replace(I.correction.before,I.correction.after)===S);
 C("exact-correction-inverse",S.replace(I.correction.after,I.correction.before)===I.prepared_history.old_source);
 C("exact-correction32",H(S).bytes-H(I.prepared_history.old_source).bytes===32);
 C("old-public-type-preserved",P.declarations(I.prepared_history.old_source)[0].raw_type===d.raw_type);
 C("old-audit-preserved",I.prepared_history.old_audit===A);
 C("no-measured-compiler-failure",I.correction.measured_lean_failure===false);
 C("no-invented-standalone-pair",I.prepared_history.standalone_pair===null);
 C("actual-core17-additions",I.author.core_delta.files.length===17&&I.author.core_delta.files.every(x=>x.status==="added"));
 C("actual-core-two-provider-parents",eq(I.author.core.parents.map(x=>x.sha),[I.providers.one.final,I.providers.two.final]));
 C("actual-binding-sole-core-parent",I.author.binding.actual.parents.length===1&&I.author.binding.actual.parents[0].sha===c.origin);
 C("actual-binding-only-three-doc-paths",I.author.binding.delta.files.length===3&&I.author.binding.delta.files.every(x=>!x.filename.includes("/sources/")));
 C("two-core-Contents-fallbacks",I.read_qualification.core_contents_failures.length===2&&I.read_qualification.complete_blob_fallback_authenticated===true);
 C("attributed-author42",I.author.checks.checks_passed===42&&I.author.checks.checks_failed===0&&I.author.returned_reproduction_exact===true);
 C("zero-prohibited-operations",Object.values(I.operations).every(x=>x===0));
 C("candidate-native-pending",I.native_acceptance===false&&c.api.native_acceptance===false);
 C("P196-undecided",I.P196_status==="UNDECIDED");
 const blockers=checks.filter(x=>x.status!=="PASS");return{schema:"p196-thirteen-sixteen-nine-width-seven-independent-checks-v1",status:blockers.length?"FAIL":"PASS",checks_passed:checks.length-blockers.length,checks_failed:blockers.length,checks,blockers,scope:"Independent source/API/provenance static checks; no Lean compilation or scalar census.",operations:I.operations};
}

