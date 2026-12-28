return function build(I,H,U){
 const before="  rw ["+Array.from({length:10},(_,i)=>"native_row_"+i).join(", ")+"]\n";
 const after=before+"  decide\n";
 if(I.previousSource.split(before).length!==2)throw Error("single exact anchor");
 const source=I.previousSource.replace(before,after);
 if(source.replace(after,before)!==I.previousSource)throw Error("inverse");
 const publics=["checked_rows","predecessor_supported","parent_outer_allowed"];
 for(const name of publics){
  if(U.signature(source,name).source_type!==U.signature(I.previousSource,name).source_type)
   throw Error("public changed "+name);
 }
 if(/\b(sorry|admit|native_decide)\b/.test(source))throw Error("forbidden proof");
 const ledger={schema:"verification387-initial-six-r2-exact-edit-v1",previous:H.textPin(I.previousSource),selected:H.textPin(source),audit:H.textPin(I.audit),edits:[{before,after}],inverseExact:true,publicTypesLiteral:publics,tableEdits:0,privateRowProofEdits:0,auditEdits:0,previousFailure:I.previousResultPin,previousStdout:I.previousStdoutPin,ordinaryDecideGoal:"Only the final conjunction of reflexive literal-list equalities; all prefixPredecessors calls have already been rewritten by native_row_0..9.",nativeClaim:"Pending"};
 const report={schema:"verification387-initial-six-r2-structural-comparison-v1",status:"PASS",checks:7,findings:["Exactly one tactic insertion","Exact source inverse","Three public signatures literal","Audit literal","All ten private row proofs literal","No table/data mutation","No trusted-evaluation or axiom addition"],oldMathReplay:0,native:0,previousCharges:I.previousCharges,remaining:I.remaining};
 return {source,audit:I.audit,ledger,report};
};