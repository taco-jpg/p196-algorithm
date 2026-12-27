return function buildCutEightFollowing(I) {
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const checks=[],ck=(name,passed,evidence=null)=>{checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 for(const [key,v] of Object.entries(I.dependencies)){const p=H.textPin(v.raw);ck("Whole input "+key,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);}
 const module="P196.Direct196Nongrowth.GroupThreeCutEightFollowingFrame";
 const helperNames=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 const helpers=helperNames.map(n=>U.decl(I.dependencies.rich_exit.raw,n));
 const core=I.fragments.core_header+I.fragments.core_proof;
 const coreSig=U.signature(core,"physical_sixth_family_following_bounds");
 const lifted=coreSig.returnType.replace(/\bL\b/g,"(N+1)").replace(/\bi\b/g,"9");
 const consumer=I.fragments.consumer_header+"    ("+lifted+")"+I.fragments.consumer_tail;
 const source="import P196.Foundations.LychrelDigitSums\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. Uniform analytic carry bounds after the sixth cut8 exit family. Both matched M8=0 and M8=9 remain. No complete-word realization, actual196 occurrence, or further palindrome exclusion is asserted. -/\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
  "open DecimalDigits FoldedDecimal DecimalZeroGap\nnamespace "+module+"\n\n"+
  helpers.join("\n")+"\n"+core+I.fragments.match_public+consumer+"end "+module+"\n";
 const names=["physical_sixth_family_following_bounds","physical_zero_nine_exit_recovers_match","cut_eight_sixth_family_following"];
 const arities=[20,10,26],endpoints=[];
 let audit="import "+module+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n\n";
 for(let p=0;p<names.length;p++){
  const n=names[p],s=U.signature(source,n),fq=module+"."+n,type=s.binderText+" :\n    "+s.returnType.trim();
  ck("Exact public arity "+n,s.names.length===arities[p],s.names);
  ck("No implicit extra caller "+n,s.names.every(x=>!x.startsWith("_")));
  const ex="example "+type+" :=\n  @"+fq+" "+s.names.join(" ")+"\n\n#check @"+fq+"\n#print axioms "+fq+"\n\n";
  audit+=ex;
  endpoints.push({name:n,fully_qualified_name:fq,argument_count:s.names.length,arguments:s.names,complete_type:type,expanded_audit_type:type});
 }
 for(let i=0;i<helperNames.length;i++)ck("Literal helper "+helperNames[i],U.decl(source,helperNames[i])===helpers[i],H.textPin(helpers[i]));
 ck("Foundation-only exact import",source.startsWith("import P196.Foundations.LychrelDigitSums\n")&&source.split("\n").filter(l=>l.startsWith("import ")).length===1);
 ck("Three public results only",source.split("\n").filter(l=>l.startsWith("theorem ")).length===3);
 ck("No placeholder or native proof",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(source));
 ck("Core ordinary equations reused",["ng_relation k L i","ng_relation j L i","ng_relation c L i","low_bounds k i","back_bounds b L i"].every(t=>core.includes(t)));
 ck("Complete next-low and reflected bit bounds retained",
  ["bkNext","bjNext","bcNext","bbNext","cLowNext","cBit","bBit"].every(t=>core.includes("have "+t+" :=")));
 ck("Current coefficients use admissibility",core.includes("hj.2.2.1 i hRoom")&&core.includes("hb.2.2.1 i hRoom"));
 ck("Shared four low carries retained",coreSig.binderText.includes("carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1"));
 ck("Shared K/J reflected ports retained",coreSig.binderText.includes("backCarry k L i=0 ∧ backCarry j L i=1"));
 ck("The sole C/B coupling retains both bits",coreSig.binderText.includes("2*backCarry c L i+backCarry b L i≤2"));
 ck("Three reflected C/B alternatives kept",
  ["⟨hc0,hb0⟩","⟨hc0,hb1⟩","⟨hc1,hb0⟩"].every(t=>I.fragments.core_proof.includes(t)));
 ck("Current K cannot be nine",coreSig.returnType.startsWith("4≤k i ∧ k i≤8"));
 ck("K/J next low carries exposed",coreSig.returnType.includes("carry k (i+1)=0 ∧ carry j (i+1)=1"));
 const analyticCases=[
  {backC:0,backB:0,K:[4,5],J:[9,11],C:[0,4],B:[0,9],F8:10},
  {backC:0,backB:1,K:[5,7],J:[11,14],C:[4,9],B:[9,18],F8:11},
  {backC:1,backB:0,K:[7,8],J:[14,16],C:[9,14],B:[0,9],F8:12}
 ];
 for(const v of analyticCases){
  ck("Exact F8 boundary "+v.F8,10+2*v.backC+v.backB===v.F8,v);
  ck("K bound lifted from exact J equation "+v.F8,
   Math.ceil((v.J[0]-1)/2)===v.K[0]&&Math.floor(v.J[1]/2)===v.K[1]);
 }
 const match=I.fragments.match_public;
 ck("Both M exit alternatives literal",match.includes("(m i=0 ∧ backCarry m N i=0 ∧ carry m (i+1)=0)")&&
  match.includes("(m i=9 ∧ carry m (i+1)=1 ∧"));
 ck("No hidden positive predecessor index",!U.signature(match,names[1]).binderText.includes("0<i"));
 ck("Reflected previous index has explicit equality",match.includes("have hPrev : (i+1)-1=i := by omega")&&match.includes("rw [hPrev] at he"));
 ck("Successor index has explicit equality",match.includes("have hNext : i+1+1=i+2 := by omega")&&match.includes("rw [hNext] at col lo ba"));
 ck("Growing transport is actual and typed",match.includes("change nextColumns m N (i+1)+10*backCarry m N i=")&&match.includes("rw [hMK] at he"));
 ck("Match is derived, not assumed",!U.signature(match,names[1]).binderText.includes("carry m (i+2)")&&
  U.signature(match,names[1]).returnType.includes("carry m (i+2)=backCarry m N (i+1)"));
 ck("Nine exit retains forced high carry",match.includes("(m i=9 → carry m (i+2)=1)"));
 ck("Same coupled return literally inserted in cut8 consumer",
  consumer.includes("("+lifted+")")&&lifted===coreSig.returnType.replace(/\bL\b/g,"(N+1)").replace(/\bi\b/g,"9"));
 const cs=U.signature(consumer,names[2]);
 ck("Same six functions retained",U.json(cs.names.slice(0,7))===U.json(["m","k","j","c","b","f","N"]));
 ck("No digit or width search hypothesis",!/(Canonical|Palindrome|wordPrefix|Fin\s|List\s)/.test(cs.binderText));
 ck("Room covers actual column9",cs.binderText.includes("(hRoom : 10≤N)"));
 ck("Actual four next-column maps explicit",
  ["nextColumns m N 9=k 9","nextColumns k (N+1) 9=j 9","nextColumns j (N+1) 9=c 9","nextColumns c (N+1) 9=b 9"].every(t=>cs.binderText.includes(t)));
 ck("Upper F8 bound derives coupling internally",consumer.includes("have hCoupled : 2*backCarry c (N+1) 9+backCarry b (N+1) 9≤2 := by omega"));
 ck("SAME core application retained",consumer.includes("k j c b (N+1) 9 hk hj hc hb (by omega)"));
 ck("SAME M application retained",consumer.includes("m k N 8 hm (by omega) hMGrow hMK9 hKRange hMExit"));
 ck("Both M8 cases retained in public consumer",cs.binderText.includes("(m 8=0 ∧")&&cs.binderText.includes("(m 8=9 ∧"));
 ck("All ten following M values retained",
  ["m 9=4","m 9=5","m 9=6","m 9=7","m 9=8","m 9=13","m 9=14","m 9=15","m 9=16","m 9=17"].every(t=>cs.returnType.includes(t)));
 ck("All literal audits apply complete caller lists",endpoints.every(e=>audit.includes("@"+e.fully_qualified_name+" "+e.arguments.join(" ")+"\n")));
 const data=JSON.parse(I.dependencies.data_manifest.raw);
 ck("Targeted diagnostic is separate and complete",data.actual_executions===2&&data.whole_reports_identical===true&&data.parts.length===14);
 ck("The diagnostic retains both M8 alternatives",data.summary.raw_by_M8["0"]>0&&data.summary.raw_by_M8["9"]>0);
 ck("No diagnostic solver invocation in source",!source.includes("targetedCutEightJoin"));
 const sourcePin=H.textPin(source),auditPin=H.textPin(audit);
 const metadata={schema:"p196-cut-eight-following-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,
  source_path:"GroupThreeCutEightFollowingFrame.lean.txt",audit_path:"ImportedAudit.lean.txt",
  imports:["P196.Foundations.LychrelDigitSums"],source:sourcePin,audit:auditPin,endpoints};
 const provenance={schema:"p196-cut-eight-following-provenance-v1",
  dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),
  literal_helpers:helperNames.map((n,i)=>({name:n,source:I.dependencies.rich_exit.pin,fragment:H.textPin(helpers[i])})),
  core_embedding:{original:H.textPin(coreSig.returnType),current:H.textPin(lifted),replacement:[["word L","(N+1)"],["word i","9"]]},
  diagnostic_scope:data.status,diagnostic_manifest:I.dependencies.data_manifest.pin,
  analytic_cases:analyticCases,actual_scope:"Physical necessary frame only; no new actual24 wrapper or actual196 occurrence.",
  actions:{native:false,host:false,old_graph:false,old_census:false,ref:false}};
 const findings=[
  "The core uses actual low/reflected column equations for K,J,C,B.",
  "The C/B coupling is exactly the sixth-family F8 upper bound; no reflected bit is fixed silently.",
  "All three C/B bit pairs survive and retain their correlated K/J/C/B coefficient bounds.",
  "K at the next column lies in4..8, so the first non-nine cut cannot return immediately to K-nine.",
  "Both M8=0 and M8=9 branches remain in the growing recovery theorem.",
  "The recovered M coefficient equals K plus nine times the actual next low carry.",
  "That next low carry equals the actual reflected carry; the nine branch forces it to one.",
  "The cut8 consumer uses the same four physical maps and six functions.",
  "F8=10/11/12 retain respectively K9 ranges4..5/5..7/7..8 with all corresponding M9 possibilities.",
  "Previous and next index associations are rewritten using explicit equalities before omega.",
  "All three full endpoint types are literal in the imported audit with every argument supplied.",
  "The separate two-column diagnostic preserves920 states and both M8 phases; none is claimed realizable.",
  "The analytic Lean proofs do not invoke the diagnostic, an old graph, a width census, or a native decision procedure.",
  "All new source remains uncompiled and independent review pending."
 ];
 const report={schema:"p196-cut-eight-following-author-review-v1",
  status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,
  source:sourcePin,audit:auditPin,arities:endpoints.map(e=>e.argument_count),records:checks,finding_records:findings,
  data_manifest:I.dependencies.data_manifest.pin,actions:provenance.actions};
 return {source,audit,metadata,provenance,report};
};
