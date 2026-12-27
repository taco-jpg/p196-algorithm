return function buildCutEightNinth(I) {
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const checks=[],ck=(name,passed,evidence=null)=>{checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 for(const[k,v]of Object.entries(I.dependencies)){const p=H.textPin(v.raw);ck("Whole input "+k,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);}
 const G="P196.Direct196Nongrowth.GroupThreeCutEightNinthObstruction";
 const A="P196.Direct196Nongrowth.GroupThreeCutEightActualNinthObstruction";
 const gName="lower_ninth_three_twelve_excluded",bName="nongrowing_three_twelve_output_restricts_back_bit",aName="actual_lower_ninth_three_twelve_excluded";
 const helperNames=["ng_emission","low_bounds","back_bounds","ng_relation","low_bit","back_bit","growth_identity"];
 const helpers=helperNames.map(n=>U.decl(I.dependencies.helper_source.raw,n));
 const gp=U.signature(I.dependencies.guard.raw,"lower_eighth_guard_restrictions");
 const gpMeta=JSON.parse(I.dependencies.guard_metadata.raw).endpoints[0];
 const gBinders=U.one(gp.binderText,"9≤L","10≤L","one additional physical column");
 const marker="    carry s 8=1 ∧ 5≤s 8 ∧ s 8≤16 ∧";
 const at=I.fragments.old_extra.indexOf(marker);
 ck("Exact guarded-prefix anchor",at>=0&&I.fragments.old_extra.lastIndexOf(marker)===at);
 const extra=I.fragments.old_extra.slice(0,at)+"    f 9≠3 ∧ f 9≠12";
 const gProof=I.fragments.generic_prefix+I.fragments.generic_inner1+I.fragments.generic_inner2;
 const gPublic="theorem "+gName+gBinders+":\n    ("+gp.returnType.trim()+") ∧\n    ("+extra.trim()+") := by\n"+gProof;
 const prelude="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const gSource="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GroupThreeCutEightLowerGuard\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. The complete lower guard frame is retained. Values3 and12 at the next F column force an incompatible existing D or R reflected carry. The separate nongrowing output lemma transfers the exclusion to actual predecessor reflected bits. -/\n"+
  prelude+"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+G+"\n\n"+
  helpers.join("\n")+"\n"+gPublic+I.fragments.back_bit_public+"end "+G+"\n";
 const ap=U.signature(I.dependencies.actual_parent.raw,"actual_lower_eighth_correlated_guards");
 const apMeta=JSON.parse(I.dependencies.actual_metadata.raw).endpoints[0];
 const aPublic="theorem "+aName+ap.binderText+":\n    ("+ap.returnType.trim()+") ∧\n"+
  "    (Palindrome (orbit 196 (t+7)) →\n"+
  "      10≤W ∧ columnSum f W 9≠3 ∧ columnSum f W 9≠12) := by\n"+I.fragments.actual_proof;
 const aSource="import P196.Direct196Nongrowth.GroupThreeCutEightActualLowerFrame\nimport "+G+"\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. The original seven actual callers and entire lower-frame conclusion remain unchanged. The extra column room is derived by canonical symmetry at width9. The same future palindrome excludes the two following F coefficients. -/\n"+
  prelude+"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n"+
  "namespace "+A+"\n\n"+aPublic+"\nend "+A+"\n";
 function span(before,after){
  let a=0;while(a<before.length&&a<after.length&&before[a]===after[a])a++;
  let z=0;while(z<before.length-a&&z<after.length-a&&before[before.length-1-z]===after[after.length-1-z])z++;
  return {before:before.slice(a,before.length-z),after:after.slice(a,after.length-z)};
 }
 const gd=span(gpMeta.complete_type,gpMeta.expanded_audit_type);
 const ad=span(apMeta.complete_type,apMeta.expanded_audit_type);
 ck("Existing generic guard audit inverse",U.one(gpMeta.complete_type,gd.before,gd.after,"generic guard prior")===gpMeta.expanded_audit_type);
 ck("Existing actual guard audit inverse",U.one(apMeta.complete_type,ad.before,ad.after,"actual guard prior")===apMeta.expanded_audit_type);
 const output={},meta=[];
 for(const config of [
  {key:"generic",mod:G,source:gSource,names:[gName,bName],arities:[7,10],diff:gd,counts:[2,0]},
  {key:"actual",mod:A,source:aSource,names:[aName],arities:[7],diff:ad,counts:[1]}
 ]){
  let audit="import "+config.mod+"\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
  const endpoints=[];
  for(let n=0;n<config.names.length;n++){
   const name=config.names[n],sig=U.signature(config.source,name),fq=config.mod+"."+name;
   const type=sig.binderText+" :\n    "+sig.returnType.trim();
   ck("Full caller count "+name,sig.names.length===config.arities[n],sig.names);
   ck("Exact named guard occurrence count "+name,U.count(type,config.diff.before)===config.counts[n]);
   const expanded=type.split(config.diff.before).join(config.diff.after);
   ck("Complete literal audit inverse "+name,expanded.split(config.diff.after).join(config.diff.before)===type);
   ck("No named guard hidden in audit "+name,!expanded.includes("DoubleLowGuard"));
   audit+="example "+expanded+" :=\n  @"+fq+" "+sig.names.join(" ")+"\n\n#check @"+fq+"\n#print axioms "+fq+"\n\n";
   endpoints.push({name,fully_qualified_name:fq,argument_count:sig.names.length,arguments:sig.names,complete_type:type,expanded_audit_type:expanded});
  }
  output[config.key+"_source"]=config.source;output[config.key+"_audit"]=audit;
  output[config.key+"_metadata"]={schema:"p196-cut-eight-ninth-"+config.key+"-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",
   module:config.mod,source_path:config.mod.split(".").at(-1)+".lean.txt",audit_path:"ImportedAudit.lean.txt",
   imports:config.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),
   source:H.textPin(config.source),audit:H.textPin(audit),endpoints};
  meta.push(output[config.key+"_metadata"]);
 }
 for(let n=0;n<helperNames.length;n++)ck("Literal Foundation helper "+helperNames[n],U.decl(gSource,helperNames[n])===helpers[n],H.textPin(helpers[n]));
 ck("Original generic lower-guard return retained",gPublic.includes("("+gp.returnType.trim()+") ∧"));
 ck("Only generic physical room is strengthened",U.one(gBinders,"10≤L","9≤L","width inverse")===gp.binderText);
 ck("Actual seven callers identical",U.signature(aSource,aName).binderText===ap.binderText);
 ck("Entire actual parent return literal",aPublic.includes("("+ap.returnType.trim()+") ∧"));
 ck("No new actual caller premise",U.signature(aSource,aName).names.join(",")===ap.names.join(","));
 for(const t of ["hGen.2 hD0 hGuard","hR10,hR14","have hSumFour : output f 9+backCarry f L 9=4",
  "have hA9 : a 9+6=f 8","have hE9 : e 9+16=2*f 8","have hD9 : d 9+25=3*f 8",
  "have hDB9 := hTwelve hF12","have hr10 : r 8=10","have hr14 : r 8=14",
  "have hRBack9 := hR10 hr10","have hRBack9 := (hR14 hr14).1"])
  ck("Analytic following-column step "+t,gProof.includes(t));
 ck("Both forbidden coefficients handled together",gProof.includes("f 9=3 ∨ f 9=12 → False")&&gProof.includes("hImpossible (Or.inl h)")&&gProof.includes("hImpossible (Or.inr h)"));
 ck("Same row functions retain their exact widths",
  ["let a := nextColumns f L","let e := nextColumns a (L+1)","let d := nextColumns e (L+2)","let u := nextColumns d N","let r := nextColumns u N"].every(x=>gProof.includes(x)));
 ck("Actual target width is derived from existing prefix and symmetry",
  I.fragments.actual_proof.includes("have hWidth : 10≤W := by")&&I.fragments.actual_proof.includes("W-1-0=8")&&I.fragments.actual_proof.includes("hAdm.2.2.2.1 0"));
 ck("Actual new point has the same canonical argument",
  I.fragments.actual_proof.includes("(columnSum f W) W hAdm hWidth hPrefix hF8lo hF8hi"));
 ck("Actual S guard is the existing same row",I.fragments.actual_proof.includes("hGuards 8")&&I.fragments.actual_proof.includes("hNew.2 hD0 hGuard8"));
 ck("Predecessor bit implication preserves both wrap boundaries",
  I.fragments.back_bit_public.includes("(b i=1 ∨ b i=11)")&&I.fragments.back_bit_public.includes("(b i=5 ∨ b i=15)"));
 ck("Predecessor point uses actual no-growth map and low carry",
  I.fragments.back_bit_public.includes("nextColumns b L i=f i")&&I.fragments.back_bit_public.includes("carry b i=1"));
 ck("No proof placeholder or native decision",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(gSource+aSource));
 ck("No finite diagnostic used as a proof oracle",!(gSource+aSource).includes("targetedCutEightJoin"));
 const gpReview=JSON.parse(I.dependencies.guard_peer.raw),apReview=JSON.parse(I.dependencies.actual_peer.raw);
 ck("Guard225 reused exactly",gpReview.checks===225&&gpReview.findings===18&&gpReview.source.git_blob===I.dependencies.guard.pin.git_blob);
 ck("Actual181 reused exactly",apReview.checks===181&&apReview.findings===17&&apReview.source.git_blob===I.dependencies.actual_parent.pin.git_blob);
 const findings=[
  "The generic source retains the complete reviewed lower-guard endpoint and strengthens only its physical width premise to expose column9.",
  "The actual source retains all seven caller types and the entire reviewed actual lower result.",
  "Actual width9 contradicts F0=18 versus F8≤12 by symmetry, so the new physical room is derived internally.",
  "Both F9=3 and F9=12 produce the same sum outputF9+backF9=4.",
  "Three exact growing balances force A9+6=F8, E9+16=2F8 and D9+25=3F8.",
  "The F8=12 case conflicts directly with retained D-back9=0.",
  "For F8=10, actual U9 in10..11 gives R9 in1..4, contradicting the existing R8=10 reflected-carry restriction.",
  "For F8=11, actual U9 in16..17 gives R9 in13..16, contradicting the existing R8=14 reflected-carry restriction.",
  "The contradictions use the original actual S8 guard through the reviewed lower-frame implications.",
  "The ordinary nongrowing B→F point converts F9 exclusions into exact B9=1/11 and5/15 reflected-bit implications.",
  "Both original M8 phases remain; no additional actual196 occurrence or global cut8 exclusion is asserted.",
  "All three complete imported examples apply every argument and expand both inherited guard occurrences literally.",
  "No old graph, finite history, predecessor census, or diagnostic producer is executed by this construction.",
  "The new analytic proofs remain source-only and await independent/native verification."
 ];
 output.provenance={schema:"p196-cut-eight-ninth-provenance-v1",dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),
  helpers:helperNames.map((n,i)=>({name:n,source:I.dependencies.helper_source.pin,fragment:H.textPin(helpers[i])})),
  guard_expansions:{generic:gd,actual:ad},actual_parent_inverse:"Remove the added conjunct; original caller bytes and complete return remain literal.",
  diagnostic_relation:"The prior two-column report suggested these analytic exclusions; it is not called or used as a proof premise.",
  history:I.history,
  actions:{native:false,host:false,old_graph:false,old_census:false,ref:false}};
 output.report={schema:"p196-cut-eight-ninth-author-review-v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",
  checks:checks.length,findings:findings.length,modules:meta.map(x=>({module:x.module,source:x.source,audit:x.audit,arities:x.endpoints.map(e=>e.argument_count)})),
  records:checks,finding_records:findings,actions:output.provenance.actions};
 return output;
};
