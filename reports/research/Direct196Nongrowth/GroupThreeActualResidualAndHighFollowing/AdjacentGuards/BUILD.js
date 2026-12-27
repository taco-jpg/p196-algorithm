return function buildAdjacentGuards(I) {
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const records=[],ck=(name,passed,evidence=null)=>{records.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 for(const[k,v]of Object.entries(I.dependencies)){const p=H.textPin(v.raw);ck("Whole dependency "+k,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);}
 const G="P196.Direct196Nongrowth.GroupThreeCutEightAdjacentGuards";
 const A="P196.Direct196Nongrowth.GroupThreeCutEightActualAdjacentGuards";
 const gn="lower_eighth_adjacent_guard_restrictions",an="actual_lower_eighth_adjacent_guards";
 const helpers=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 const helperBodies=helpers.map(n=>U.decl(I.dependencies.helper_source.raw,n));
 const gp=U.signature(I.dependencies.generic_parent.raw,"lower_ninth_three_twelve_excluded");
 const ap=U.signature(I.dependencies.actual_parent.raw,"actual_lower_ninth_three_twelve_excluded");
 let proof=I.fragments.setup1+I.fragments.setup2+I.fragments.bad_patterns+I.fragments.finish;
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
 let inverse=proof;for(const e of normalizations.slice().reverse())inverse=U.one(inverse,e.after,e.before,"typed numeral inverse");
 ck("All explicit numeric-result types invert exactly",inverse===originalProof,normalizations.length);
 ck("Every literal bound and column result is typed",!/^([ \t]*)have \w+ := (?:low_bounds \w+ \d+|back_bounds \w+ (?:L|N|\(L\+1\)|\(L\+2\)|\(N\+1\)) \d+|column_equation \w+ \d+)/m.test(proof));
 const settings="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const gPub="theorem "+gn+gp.binderText+":\n    ("+gp.returnType.trim()+") ∧\n    ("+I.fragments.extra+") := by\n"+proof;
 const gSrc="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GroupThreeCutEightNinthObstruction\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. The complete preceding result is retained. The same lower D reflected carry and the next actual S guard exclude S8=10 and two precise R8 reflected-bit patterns. No full-word or cut8 impossibility is asserted. -/\n"+
  settings+"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+G+"\n\n"+
  helperBodies.join("\n")+"\n"+gPub+"\nend "+G+"\n";
 const aPub="theorem "+an+ap.binderText+":\n    ("+ap.returnType.trim()+") ∧\n    ("+I.fragments.actual_extra+") := by\n"+I.fragments.actual_proof;
 const aSrc="import P196.Direct196Nongrowth.GroupThreeCutEightActualNinthObstruction\nimport "+G+"\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. All seven actual callers, the entire prior result and SAME iterated row functions are retained. The original palindrome supplies the additional S9 guard internally. Both older M8 alternatives remain outside this future-only restriction. -/\n"+
  settings+"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n"+
  "namespace "+A+"\n\n"+aPub+"\nend "+A+"\n";
 const expansions=JSON.parse(I.dependencies.prior_provenance.raw).guard_expansions;
 const g8=expansions.generic,g9={before:g8.before.replace(/\b8\b/g,"9"),after:g8.after.replace(/\b8\b/g,"9")};
 const ai=expansions.actual,out={},modules=[];
 for(const C of [{key:"generic",module:G,source:gSrc,name:gn,parent:gp,expansions:[g8,g9],counts:[2,1]},
                  {key:"actual",module:A,source:aSrc,name:an,parent:ap,expansions:[ai],counts:[1]}]){
   const sig=U.signature(C.source,C.name);
   ck("All seven original callers retained "+C.key,sig.names.length===7&&sig.binderText===C.parent.binderText,sig.names);
   ck("Complete prior result retained "+C.key,sig.returnType.startsWith("("+C.parent.returnType.trim()+") ∧"));
   const type=sig.binderText+" :\n    "+sig.returnType.trim();
   let expanded=type;
   for(let k=0;k<C.expansions.length;k++){const e=C.expansions[k];ck("Exact named guard count "+C.key+k,U.count(expanded,e.before)===C.counts[k]);expanded=expanded.split(e.before).join(e.after);}
   let back=expanded;for(const e of C.expansions.slice().reverse())back=back.split(e.after).join(e.before);
   ck("Whole literal audit inverse "+C.key,back===type);
   ck("Every guard literal in audit "+C.key,!expanded.includes("DoubleLowGuard"));
   const fq=C.module+"."+C.name;
   const audit="import "+C.module+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n"+
    "example "+expanded+" :=\n  @"+fq+" "+sig.names.join(" ")+"\n\n#check @"+fq+"\n#print axioms "+fq+"\n";
   const metadata={schema:"p196-cut-eight-adjacent-"+C.key+"-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",
    module:C.module,source_path:C.module.split(".").at(-1)+".lean.txt",audit_path:"ImportedAudit.lean.txt",
    imports:C.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),
    source:H.textPin(C.source),audit:H.textPin(audit),endpoints:[{name:C.name,fully_qualified_name:fq,argument_count:7,
      arguments:sig.names,complete_type:type,expanded_audit_type:expanded}]};
   out[C.key+"_source"]=C.source;out[C.key+"_audit"]=audit;out[C.key+"_metadata"]=metadata;modules.push(metadata);
 }
 for(let i=0;i<helpers.length;i++)ck("Literal helper "+helpers[i],U.decl(gSrc,helpers[i])===helperBodies[i],H.textPin(helperBodies[i]));
 for(const token of ["have hD9Bound : d 9+1≤f 8","have hD9 : d 9=9","have hU9 : u 9=9",
  "have hR9 : r 9=9","have hS9 : s 9=12+backCarry q N 9","have hS9 : s 9=3",
  "have hREleven : r 8=11 → backCarry r N 9=1","have hRFifteen : r 8=15 → backCarry r N 9=0",
  "unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard9"])
  ck("Analytic carry step "+token,proof.includes(token));
 ck("New point needs only the next guard",!I.fragments.extra.includes("DoubleLowGuard (s 8)")&&I.fragments.extra.includes("DoubleLowGuard (s 9)"));
 ck("The old S8-guard and F9 exclusions remain retained",gp.returnType.includes("f 9≠3 ∧ f 9≠12")&&gp.returnType.includes("DoubleLowGuard (s 8)"));
 ck("Actual width room is inherited",I.fragments.actual_proof.includes("hParent.2 hPal")&&I.fragments.actual_proof.includes("hAdm hWidth hPrefix hF8lo hF8hi"));
 ck("Actual next guard uses original same row",I.fragments.actual_proof.includes("hGuards 9")&&I.fragments.actual_proof.includes("hNew.2 hD0 hGuard9"));
 ck("No new actual caller guard",U.signature(aSrc,an).names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix");
 ck("No proof oracle or placeholder",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(gSrc+aSrc));
 ck("Saved projection not executed or invoked by proofs",!gSrc.includes("projectNinthGuard")&&!aSrc.includes("projectNinthGuard"));
 const dm=JSON.parse(I.dependencies.data_manifest.raw);
 ck("Separate DATA-only scope retained",dm.status==="NECESSARY_LOCAL_PROJECTION_ONLY_NOT_A_REALIZATION"&&dm.summary.projected_ports===36);
 const findings=[
  "The exact preventive numeral-normalized parent remains the generic dependency; its mathematical interface is unchanged.",
  "Both new public endpoints retain all seven predecessor callers and the entire predecessor conclusion.",
  "The new generic consequence needs the lower D-back8=0 case and the actual S9 guard; no additional S8 guard is assumed for that consequence.",
  "The three growing balances bound D9+1 by F8 independently of a chosen tail.",
  "Either forbidden R8 pattern forces D9=U9=R9=9.",
  "R8=11 with reflected R9=0 forces Q8=3,Q9=9 and S9=12+backQ9.",
  "The latter S9 is12 with a positive low carry or13, both incompatible with DoubleLowGuard.",
  "R8=15 with reflected R9=1 forces Q8=12,Q9=0 and S9=3, also incompatible with the same guard.",
  "These two exclusions respectively force R-back9=1 atR8=11 and R-back9=0 atR8=15.",
  "Any S8=10 choice reduces to one of those same two forbidden patterns.",
  "The actual palindrome already supplies every S guard and the width needed to inspect column9.",
  "The original actual row aliases, old F9 exclusions, and all earlier lower alternatives remain literal.",
  "Every literal-bound successor index is explicitly typed; private helper bodies remain exact copies.",
  "Both complete imported audits expand each guard and apply every public argument.",
  "The saved diagnostic only motivates the lemma; no finite computation is used as a Lean proof oracle.",
  "Both original M8 phases and all three F8 values remain possible in the necessary local projection; source and native scopes are separate."
 ];
 out.provenance={schema:"p196-cut-eight-adjacent-guard-provenance-v1",
  dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),
  helpers:helpers.map((name,i)=>({name,source:I.dependencies.helper_source.pin,fragment:H.textPin(helperBodies[i])})),
  literal_index_normalizations:normalizations,guard_expansions:{generic8:g8,generic9:g9,actual:ai},
  full_parent_inverse:"Remove the appended conjunct; exact original caller bytes and entire result remain.",
  actions:{host:false,native:false,old_solver:false,old_graph:false,ref:false}};
 out.report={schema:"p196-cut-eight-adjacent-guards-author-v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",
  checks:records.length,findings:findings.length,records,finding_records:findings,
  modules:modules.map(m=>({module:m.module,source:m.source,audit:m.audit,arities:[7]})),
  actions:out.provenance.actions};
 return out;
};