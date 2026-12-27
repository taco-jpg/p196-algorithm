return function buildFourFollowing(I) {
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const records=[],ck=(name,passed,evidence=null)=>{records.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 for(const[k,v]of Object.entries(I.dependencies)){const p=H.textPin(v.raw);ck("Whole dependency "+k,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);}
 const G="P196.Direct196Nongrowth.GroupThreeCutEightFourFollowing";
 const A="P196.Direct196Nongrowth.GroupThreeCutEightActualFourFollowing";
 const gn="tenth_eighth_excludes_first_fourth_ninth",kn="physical_fourth_following_unique_ports",an="actual_tenth_eighth_following_restrictions";
 const helpers=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 const helperBodies=helpers.map(n=>U.decl(I.dependencies.helper_source.raw,n));
 let proof=I.fragments.start+I.fragments.future_proof;
 const originalProof=proof,normalizations=[];
 function repl(re,make,kind){proof=proof.replace(re,(...args)=>{const after=make(...args);normalizations.push({kind,before:args[0],after});return after;});}
 repl(/^([ \t]*)have (\w+) := low_bounds (\w+) (\d+)$/gm,(old,ind,n,q,i)=>{
   const j=String(Number(i)+1);
   return ind+"have "+n+" : 10 * carry "+q+" "+j+" ≤ "+q+" "+i+" + carry "+q+" "+i+" ∧\n"+
    ind+"    "+q+" "+i+" + carry "+q+" "+i+" ≤ 10 * carry "+q+" "+j+" + 9 :=\n"+ind+"  low_bounds "+q+" "+i;
 },"low");
 repl(/^([ \t]*)have (\w+) := back_bounds (\w+) (L|N|\(L\+1\)|\(L\+2\)|\(N\+1\)) (\d+) (\w+) \(by omega\)$/gm,(old,ind,n,q,w,i,h)=>{
   const j=String(Number(i)+1);
   return ind+"have "+n+" : 10 * backCarry "+q+" "+w+" "+i+" ≤ "+q+" "+i+" + backCarry "+q+" "+w+" "+j+" ∧\n"+
    ind+"    "+q+" "+i+" + backCarry "+q+" "+w+" "+j+" ≤ 10 * backCarry "+q+" "+w+" "+i+" + 9 :=\n"+
    ind+"  back_bounds "+q+" "+w+" "+i+" "+h+" (by omega)";
 },"back");
 repl(/^([ \t]*)have (\w+) := column_equation (\w+) (\d+)$/gm,(old,ind,n,q,i)=>{
   const j=String(Number(i)+1);
   return ind+"have "+n+" : output "+q+" "+i+" + 10 * carry "+q+" "+j+" = "+q+" "+i+" + carry "+q+" "+i+" :=\n"+
    ind+"  column_equation "+q+" "+i;
 },"column");
 let inverse=proof;for(const e of normalizations.slice().reverse())inverse=U.one(inverse,e.after,e.before,"literal index inverse");
 ck("Every literal result type has exact inverse",inverse===originalProof,normalizations.length);
 ck("No inferred literal-bound result remains",!/^([ \t]*)have \w+ := (?:low_bounds \w+ \d+|back_bounds \w+ (?:L|N|\(L\+1\)|\(L\+2\)|\(N\+1\)) \d+|column_equation \w+ \d+)/m.test(proof));
 const settings="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const gSrc="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GroupThreeCutEightNinthObstruction\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. A fixed F8=10 future frame excludes two further F9 values. A separate arbitrary-index four-row point then fixes the exact K=4 continuation. No whole-family impossibility or realization is claimed. -/\n"+
  settings+"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+G+"\n\n"+
  helperBodies.join("\n")+"\n"+I.fragments.future_header+proof+"\n"+I.fragments.k4_public+"\nend "+G+"\n";
 const ap=U.signature(I.dependencies.actual_parent.raw,"actual_lower_ninth_three_twelve_excluded");
 const aPub="theorem "+an+ap.binderText+":\n    ("+ap.returnType.trim()+") ∧\n    ("+I.fragments.actual_extra+") := by\n"+I.fragments.actual_proof;
 const aSrc="import P196.Direct196Nongrowth.GroupThreeCutEightActualNinthObstruction\nimport "+G+"\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. The original seven actual callers and whole prior result are preserved. Only the conclusion-side F8=10 case is narrowed. The same palindrome supplies the same S8 guard and the required width internally. -/\n"+
  settings+"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n"+
  "namespace "+A+"\n\n"+aPub+"\nend "+A+"\n";
 const expansions=JSON.parse(I.dependencies.prior_provenance.raw).guard_expansions;
 const out={},modules=[];
 for(const C of [{key:"generic",module:G,source:gSrc,names:[gn,kn],arities:[6,24],expansion:expansions.generic,counts:[1,0]},
                  {key:"actual",module:A,source:aSrc,names:[an],arities:[7],expansion:expansions.actual,counts:[1]}]){
  const entries=[],audits=[];
  for(let i=0;i<C.names.length;i++){
   const name=C.names[i],sig=U.signature(C.source,name),type=sig.binderText+" :\n    "+sig.returnType.trim();
   ck("Exact public arity "+name,sig.names.length===C.arities[i],sig.names);
   ck("Exact named guard count "+name,U.count(type,C.expansion.before)===C.counts[i]);
   const expanded=type.split(C.expansion.before).join(C.expansion.after);
   ck("Complete expanded audit inverse "+name,expanded.split(C.expansion.after).join(C.expansion.before)===type);
   ck("No unexpanded guard "+name,!expanded.includes("DoubleLowGuard"));
   const fq=C.module+"."+name;
   audits.push("example "+expanded+" :=\n  @"+fq+" "+sig.names.join(" ")+"\n\n#check @"+fq+"\n#print axioms "+fq+"\n");
   entries.push({name,fully_qualified_name:fq,argument_count:C.arities[i],arguments:sig.names,complete_type:type,expanded_audit_type:expanded});
  }
  const audit="import "+C.module+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n"+audits.join("\n");
  const metadata={schema:"p196-cut-eight-four-following-"+C.key+"-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:C.module,
   source_path:C.module.split(".").at(-1)+".lean.txt",audit_path:"ImportedAudit.lean.txt",
   imports:C.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),
   source:H.textPin(C.source),audit:H.textPin(audit),endpoints:entries};
  out[C.key+"_source"]=C.source;out[C.key+"_audit"]=audit;out[C.key+"_metadata"]=metadata;modules.push(metadata);
 }
 for(let i=0;i<helpers.length;i++)ck("Literal helper "+helpers[i],U.decl(gSrc,helpers[i])===helperBodies[i],H.textPin(helperBodies[i]));
 ck("Actual caller bytes remain exact",U.signature(aSrc,an).binderText===ap.binderText);
 ck("Entire actual parent remains the first conjunct",U.signature(aSrc,an).returnType.startsWith("("+ap.returnType.trim()+") ∧"));
 ck("Generic fixed value is explicit",U.signature(gSrc,gn).binderText.includes("(hF8 : f 8=10)"));
 ck("No new actual F8 caller premise",U.signature(aSrc,an).names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix");
 ck("Actual F8 specialization is conclusion-side",I.fragments.actual_extra.includes("columnSum f W 8=10 →"));
 ck("Actual original width and S8 guard are consumed",I.fragments.actual_proof.includes("hParent.2 hPal")&&I.fragments.actual_proof.includes("hGuards 8")&&I.fragments.actual_proof.includes("hNew hD0 hGuard8"));
 for(const token of ["have hANine : a 9=f 9+1","have hENine : e 9=f 9+1","have hDNine : d 9=f 9+2",
  "have hUNine : u 9=2*d 9+backCarry d N 10","have hUEight : u 8=14","hRNine hRNineValue","hRTen hRTenValue"])
  ck("Exact analytic future step "+token,proof.includes(token));
 for(const token of ["(hBNG : carry b L=0)","(hBF : nextColumns b L i=f i)","(hExcluded : f i≠1 ∧ f i≠3 ∧ f i≠4)",
  "have hJNine : j i=9","have hCZero : c i=0","have hFTwo : f i=2","have hBZero : b i=0"])
  ck("Exact older frame step "+token,I.fragments.k4_public.includes(token));
 const peer=JSON.parse(I.dependencies.parent_peer.raw);
 ck("Reviewed current parent source is bound",peer.checks===450&&peer.findings===20&&peer.candidate.generic_source===I.dependencies.generic_parent.pin.git_blob&&peer.candidate.actual_source===I.dependencies.actual_parent.pin.git_blob);
 const projection=JSON.parse(I.dependencies.correlation_report.raw);
 ck("Separate saved projection records excluded values",projection.status==="READ_ONLY_PROJECTION_NOT_A_NEW_SOLVER"&&[1,3,4].every(x=>!projection.F9_by_F8["10"].includes(x)));
 ck("Projection still retains both K9 possibilities",JSON.stringify(projection.K9_by_F8["10"])==="[4,5]");
 ck("No source proof oracle or placeholder",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(gSrc+aSrc));
 ck("No producer or old census in construction",!proof.includes("retained_states")&&!I.fragments.k4_public.includes("retained_states"));
 const findings=[
  "The 450-check current source review is reused as a bound dependency without executing its checker.",
  "The first endpoint fixes F8=10 explicitly and reuses the exact lower D frame and existing S8 guard.",
  "F9=1 or4 forces A9=E9=F9+1 and D9=F9+2 through three actual growing maps.",
  "Both candidate values force D-back9=0 and D-low10=0, hence U8=14.",
  "F9=1 gives U9=6 or7, R8=9 and R9 at least13, contradicting the old R8=9 reflected-bit conclusion.",
  "F9=4 gives U9=12 or13, R8=10 and R9 at most8, contradicting the old R8=10 reflected-bit conclusion.",
  "All new literal successor-index bounds and column identities have explicit normalized result types.",
  "The older four-row endpoint is uniform in the actual index and retains all four nongrowth maps.",
  "K=4 with the retained current carry frame forces J=9 and then C=0.",
  "The same C-to-B and B-to-F maps leave only F in1..4; excluding1,3,4 fixes B=0,F=2.",
  "The latter endpoint returns all four next low bits and all four next reflected bits, not only coefficient values.",
  "The actual endpoint retains every old caller and the complete old conclusion, adding a conclusion-side F8=10 refinement.",
  "The same actual palindrome already supplies width10, D-back8=0 and the S8 guard; no extra actual caller is introduced.",
  "The finite saved projection is motivation only and is not used as a Lean proof oracle; no solver or graph is rerun.",
  "The full imported audits apply every argument and expand every guard; source/native status remains separate.",
  "Neither M8 phase nor the K9=5 alternative is excluded, and no finite-word or actual occurrence claim is made."
 ];
 out.provenance={schema:"p196-cut-eight-four-following-provenance-v1",
  dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),
  helpers:helpers.map((name,i)=>({name,source:I.dependencies.helper_source.pin,fragment:H.textPin(helperBodies[i])})),
  literal_index_normalizations:normalizations,guard_expansions:expansions,
  actual_inverse:"Remove the appended conjunct; caller bytes and the whole 1fa58 parent result remain exact.",
  reused_peer:{report:peer.artifacts.report,checks:450,findings:20,replayed:false},
  data_scope:"Read-only projection of saved necessary paths; no realization or completeness claim beyond the saved input.",
  actions:{host:false,native:false,old_solver:false,old_graph:false,ref:false}};
 out.report={schema:"p196-cut-eight-four-following-author-v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",
  checks:records.length,findings:findings.length,records,finding_records:findings,
  modules:modules.map(m=>({module:m.module,source:m.source,audit:m.audit,arities:m.endpoints.map(e=>e.argument_count)})),
  actions:out.provenance.actions};
 return out;
};
