function constructCommonResidualR2(I,U){
const build=function buildCommonResidualR2(I,U){
  const base="research/checkpoints/serotine94-ten-seventeen-six-20261224/";
  const edits=[];let source=I.oldSource.raw;
  function edit(id,before,after){const at=source.indexOf(before);if(at<0||source.indexOf(before,at+before.length)>=0)throw Error("nonunique edit "+id);edits.push({id,offset:at,before,after});source=source.slice(0,at)+after+source.slice(at+before.length);}
  function privateBlock(name){const start=source.indexOf("private theorem "+name+"\n");if(start<0)throw Error(name);const tail=source.slice(start);const match=/\n(?:private theorem|\/--|def |theorem )/.exec(tail.slice(1));return match?tail.slice(0,match.index+1):tail;}
  for(const [name,vars] of [["p_second",["xBound"]],["q_fourth",["xBound"]],["q_middle_distinct",["bCarry","cCarry"]],["growing_head_inverse",["xBound"]]]){
    const before=privateBlock(name);let after=before;for(const v of vars)after=after.replace("("+v+" :","(_"+v+" :");edit("unused-private-binders-"+name,before,after);
  }
  {
    const before=privateBlock("q_third");
    const after=before.replace("(xBound : X ≤ 18)","(_xBound : X ≤ 18)")
      .replace("∧ a*b ≤ B ∧ a*b*C = 0 := by","∧ a*b ≤ B := by")
      .replace("rcases bit_cases A aCarry with rfl | rfl <;>\n","rcases bit_cases A aCarry with rfl | rfl <;>\n    rcases bit_cases B bCarry with rfl | rfl <;>\n");
    edit("q-third-remove-false-conjunct-and-split-B",before,after);
  }
  const helpers=`private theorem q_third_residual_cases
    (a b A B C : Nat) (aBit : a ≤ 1) (bBit : b ≤ 1)
    (aCarry : A ≤ 1) (bCarry : B ≤ 1) (cCarry : C ≤ 1)
    (aLe : a ≤ A) (abLe : a*b ≤ B) :
    a*b*C = 0 ∨ (a = 1 ∧ b = 1 ∧ A = 1 ∧ B = 1 ∧ C = 1) := by
  by_cases zeroa : a = 0
  · left
    simp only [zeroa, Nat.zero_mul]
  by_cases zerob : b = 0
  · left
    simp only [zerob, Nat.mul_zero, Nat.zero_mul]
  by_cases zeroC : C = 0
  · left
    simp only [zeroC, Nat.mul_zero]
  have onea : a = 1 := bit_one_of_nonzero a aBit zeroa
  have oneb : b = 1 := bit_one_of_nonzero b bBit zerob
  have oneC : C = 1 := bit_one_of_nonzero C cCarry zeroC
  have oneA : A = 1 :=
    Nat.le_antisymm aCarry (by simpa only [onea] using aLe)
  have oneB : B = 1 :=
    Nat.le_antisymm bCarry (by simpa only [onea, oneb, Nat.one_mul] using abLe)
  exact Or.inr ⟨onea, oneb, oneA, oneB, oneC⟩

private theorem one_one_high_fourth (h : Nat) :
    5+2*h+9 = 14+2*h := by
  omega

`;
  // bit_one_of_nonzero is declared later in the original source.
  const helperAnchor="theorem actual_common_older_history\n";
  edit("insert-residual-helpers-after-original-private-helpers",helperAnchor,helpers+helperAnchor);
  const start=source.indexOf("def CommonOlderData\n"),end=source.indexOf("\nprivate theorem ng_head_inverse",start);
  if(start<0||end<0)throw Error("strong predicate boundary");
  const strong=source.slice(start,end);
  const weak=strong.replace("def CommonOlderData\n","def CommonOlderResidualData\n")
    .replace("a*b*C = 0 ∧","(a*b*C = 0 ∨\n      (a = 1 ∧ b = 1 ∧ A = 1 ∧ B = 1 ∧ C = 1 ∧\n        wordPrefix (columnSum q LQ) 4 = [12,18,18,14+2*h])) ∧");
  if(weak===strong||weak.includes("def CommonOlderData\n"))throw Error("weak carrier construction");
  edit("add-distinct-residual-carrier-preserve-strong-predicate",strong,strong+"\n/-- Exact residual carrier; the one-one high fourth case remains unresolved. -/\n"+weak);
  edit("retire-unsupported-unconditional-supplier","theorem actual_common_older_history\n","theorem actual_common_older_residual_history\n");
  edit("explicit-public-result-type-change","    CommonOlderData t LF a b h f := by","    CommonOlderResidualData t LF a b h f := by");
  edit("consume-only-three-valid-q-third-conclusions","  obtain ⟨q2,lowThreeQ,abLe,abcZero⟩ :=\n","  obtain ⟨q2,lowThreeQ,abLe⟩ :=\n");
  const cases=`  have residualCases : a*b*C = 0 ∨
      (a = 1 ∧ b = 1 ∧ A = 1 ∧ B = 1 ∧ C = 1 ∧
        wordPrefix Q 4 = [12,18,18,14+2*h]) := by
    rcases q_third_residual_cases a b A B C
      aBit bBit aCarry bCarry cCarry aLe abLe with zero | high
    · exact Or.inl zero
    · rcases high with ⟨onea,oneb,oneA,oneB,oneC⟩
      refine Or.inr ⟨onea,oneb,oneA,oneB,oneC,?_⟩
      simpa only [onea,oneb,oneA,oneB,oneC,Nat.reduceMul,
        Nat.reduceAdd,Nat.reduceSub,one_one_high_fourth] using frontQ
`;
  edit("retain-actual-one-one-high-fourth-alternative","  refine ⟨fitF,aBit,bBit,hBit,canF,frontF,age,cut,\n",cases+"  refine ⟨fitF,aBit,bBit,hBit,canF,frontF,age,cut,\n");
  edit("construct-residual-not-false-cut","    aCarry,bCarry,cCarry,aLe,abLe,abcZero,\n","    aCarry,bCarry,cCarry,aLe,abLe,residualCases,\n");
  edit("document-mathematical-contract-correction","SOURCE_ONLY_NOT_RUN.\n","SOURCE_ONLY_NOT_RUN.\nR2 retains the old stronger CommonOlderData as a conditional predicate.\nThe unsupported unconditional producer is retired. Its replacement returns\nCommonOlderResidualData, including the unresolved actual one-one high fourth\ncase [12,18,18,14+2*h]. No new caller premise is introduced.\n");
  let audit=I.oldAudit.raw.replace("#check (CommonOlderData : Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)\n","#check (CommonOlderData : Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)\n#check (CommonOlderResidualData : Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)\n")
    .replace("    CommonOlderData t LF a b h f :=","    CommonOlderResidualData t LF a b h f :=")
    .replaceAll("actual_common_older_history","actual_common_older_residual_history");
  const sourcePin={path:base+"sources/c396-COneNineCommonOlderHistory-explicit-residual-R2.lean.txt",blob:U.git(source),bytes:U.bytes(source),sha256:U.sha256(source)};
  const auditPin={path:base+"audits/c396-COneNineCommonOlderHistory-residual-full12-predicates2-6-6.lean.txt",blob:U.git(audit),bytes:U.bytes(audit),sha256:U.sha256(audit)};
  let reverse=source;
  for(const e of [...edits].reverse()){if(reverse.slice(e.offset,e.offset+e.after.length)!==e.after)throw Error("inverse "+e.id);reverse=reverse.slice(0,e.offset)+e.before+reverse.slice(e.offset+e.after.length);}
  if(reverse!==I.oldSource.raw)throw Error("whole inverse");
  const oldStrong=I.oldSource.raw.slice(I.oldSource.raw.indexOf("def CommonOlderData\n"),I.oldSource.raw.indexOf("\nprivate theorem ng_head_inverse",I.oldSource.raw.indexOf("def CommonOlderData\n")));
  if(!source.includes(oldStrong))throw Error("old strong predicate changed");
  if((source.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length!==3)throw Error("witness choice count");
  return {source:{pin:sourcePin,raw:source},audit:{pin:auditPin,raw:audit},edits,old_strong_predicate:oldStrong,residual_predicate:weak,whole_inverse_exact:true};
};
const packageOutputs=function packageCommonResidualR2(I,U,O){
  const base="research/checkpoints/serotine94-ten-seventeen-six-20261224/";
  const checks=[];
  const add=(id,pass,details)=>{checks.push({id,pass:!!pass,details});if(!pass)throw Error("author check: "+id);};
  for(const [name,b] of Object.entries(I))add("input-identity-"+name,U.git(b.raw)===(b.pin.blob||b.pin.git_blob)&&U.bytes(b.raw)===b.pin.bytes&&U.sha256(b.raw)===b.pin.sha256,b.pin);
  const source=O.source.raw,old=I.oldSource.raw,audit=O.audit.raw;
  const header=(raw,name)=>{const at=raw.indexOf("theorem "+name+"\n");if(at<0)throw Error(name);return raw.slice(at,raw.indexOf(":=",at)).trimEnd();};
  const oldHeader=header(old,"actual_common_older_history");
  const newHeader=header(source,"actual_common_older_residual_history");
  add("public-inputs-unchanged-result-explicitly-renamed",newHeader===oldHeader.replace("actual_common_older_history","actual_common_older_residual_history").replace("CommonOlderData","CommonOlderResidualData"),{old:oldHeader,current:newHeader,inputs:12,semantic_result_changed:true});
  add("unsupported-unconditional-producer-retired",!/^theorem actual_common_older_history\b/m.test(source),null);
  add("old-strong-predicate-literal",source.includes(O.old_strong_predicate),{bytes:U.bytes(O.old_strong_predicate),sha256:U.sha256(O.old_strong_predicate)});
  const ports=r=>r.slice(r.indexOf("def TwoColumnPorts\n"),r.indexOf("def CommonOlderData\n"));
  add("two-column-ports-literal",ports(source)===ports(old),null);
  add("imports-literal",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(old.match(/^import .+$/gm)),source.match(/^import .+$/gm));
  add("source-options-literal",JSON.stringify(source.match(/^set_option .+$/gm))===JSON.stringify(old.match(/^set_option .+$/gm)),source.match(/^set_option .+$/gm));
  add("three-original-witness-choices",JSON.stringify(source.match(/obtain ⟨[^\n]+⟩ :=\n    Direct196Overflow\.ZeroGapASecondActual\.previous_columns[\s\S]*?(?=\n  )/g))===JSON.stringify(old.match(/obtain ⟨[^\n]+⟩ :=\n    Direct196Overflow\.ZeroGapASecondActual\.previous_columns[\s\S]*?(?=\n  )/g))&&(source.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===3,{count:3});
  add("same-final-physical-maps",source.slice(source.indexOf("  intro i selected\n"))===old.slice(old.indexOf("  intro i selected\n")),null);
  const expectedWeak=O.old_strong_predicate.replace("def CommonOlderData\n","def CommonOlderResidualData\n").replace("a*b*C = 0 ∧","(a*b*C = 0 ∨\n      (a = 1 ∧ b = 1 ∧ A = 1 ∧ B = 1 ∧ C = 1 ∧\n        wordPrefix (columnSum q LQ) 4 = [12,18,18,14+2*h])) ∧");
  add("single-semantic-field-delta",O.residual_predicate===expectedWeak,{old_field:"a*b*C = 0",new_field:"a*b*C = 0 OR a=b=A=B=C=1 with the SAME q prefix [12,18,18,14+2*h]"});
  add("weaker-private-arithmetic-has-no-false-cut",/X = 4\+3\*a\+2\*b\+9\*B ∧ L = B ∧ a\*b ≤ B := by/.test(source),null);
  add("private-arithmetic-explicit-B-cases",source.includes("rcases bit_cases B bCarry with rfl | rfl <;>"),null);
  const assigned={a:1,b:1,A:1,X:18,L:1,B:1,C:1},v=assigned;
  const premiseValues=[v.a<=1,v.b<=1,v.A<=1,v.B<=1,v.C<=1,v.X<=18,v.a<=v.A,v.L===Math.floor((v.X+v.A)/10),v.B===Math.floor((v.X+v.C)/10),11+5*v.a+2*v.b+10*(v.L+v.A)===v.X+(7+2*v.a+9*v.A)+v.A+v.B];
  add("closed-counterexample-premises-and-false-conjunct",premiseValues.every(Boolean)&&v.a*v.b*v.C!==0,{assignment:assigned,premises:premiseValues,product:v.a*v.b*v.C,lean_diagnostic:I.counterexample.pin});
  const compile=JSON.parse(I.compileReceipt.raw);
  add("original-measured-failure",compile.status==="failed"&&compile.returncode===1&&compile.elapsed_seconds<1200,{seconds:compile.elapsed_seconds,returncode:compile.returncode,status:compile.status});
  add("original-log-byte-identity",compile.log_bytes===I.diagnostic.pin.bytes&&compile.log_sha256===I.diagnostic.pin.sha256,null);
  add("exact-diagnostic-kinds",(I.diagnostic.raw.match(/omega could not prove/g)||[]).length===6&&(I.diagnostic.raw.match(/unused variable `xBound`/g)||[]).length===3&&(I.diagnostic.raw.match(/unused variable `bCarry`/g)||[]).length===1&&(I.diagnostic.raw.match(/unused variable `cCarry`/g)||[]).length===1,{omega_failures:6,unused_xBound:3,unused_bCarry:1,unused_cCarry:1});
  add("caps-not-raised",compile.wall_seconds_limit===1200&&compile.address_space_bytes===8589934592&&compile.stack_bytes===67108864&&!/maxHeartbeats|maxRecDepth|linter\.unusedVariables/.test(source),null);
  let forward=old;
  for(const e of O.edits){if(forward.slice(e.offset,e.offset+e.before.length)!==e.before)throw Error("forward "+e.id);forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);}
  add("whole-forward-exact",forward===source,{edits:O.edits.length});
  let backward=source;
  for(const e of [...O.edits].reverse()){if(backward.slice(e.offset,e.offset+e.after.length)!==e.after)throw Error("backward "+e.id);backward=backward.slice(0,e.offset)+e.before+backward.slice(e.offset+e.after.length);}
  add("whole-inverse-exact",backward===old,null);
  const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  add("no-proof-bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean),null);
  const example=audit.match(/example[\s\S]*?(?=\n\n#print)/)?.[0];
  const normalized=x=>x.replace(/\s+/g," ").trim();
  const exampleHeader=example?.slice(0,example.indexOf(":=")).replace(/^example/,"theorem actual_common_older_residual_history");
  add("complete-imported-type-matches-source",normalized(exampleHeader||"")===normalized(newHeader),{input_order:["t","LF","a","b","h","f","fitF","aBit","bBit","hBit","canF","frontF"]});
  add("ordered-application-exact",example?.includes("actual_common_older_residual_history t LF a b h f fitF aBit bBit hBit canF frontF"),null);
  add("one-qualified-axiom-query",JSON.stringify(audit.match(/^#print axioms .+$/gm))===JSON.stringify(["#print axioms Direct196Nongrowth.COneNineCommonOlderHistory.actual_common_older_residual_history"]),null);
  add("conditional-old-and-new-predicate-types-visible",audit.includes("#check (CommonOlderData : Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)")&&audit.includes("#check (CommonOlderResidualData : Nat → Nat → Nat → Nat → Nat → (Nat → Nat) → Prop)"),{predicate_inputs:{TwoColumnPorts:2,CommonOlderData:6,CommonOlderResidualData:6}});
  const inputPins=Object.fromEntries(Object.entries(I).map(([k,b])=>[k,b.pin]));
  const inverse={
    schema:"R94_C396_COMMON_OLDER_R1_R2_RESIDUAL_WHOLE_INVERSE_V1",
    author:"proof_inventory",status:"AUTHOR_CONSERVATION_ONLY",
    old_source:I.oldSource.pin,current_source:O.source.pin,
    old_source_raw:old,current_source_raw:source,
    position_unit:"JavaScript UTF-16 code-unit positions, sequential edits",
    edits:O.edits,whole_forward_exact:true,whole_inverse_exact:true,
    old_audit:{pin:I.oldAudit.pin,raw:I.oldAudit.raw},current_audit:O.audit,
    semantic_change:{old_conditional_predicate_literal:true,retired_unconditional_theorem:"actual_common_older_history",new_unconditional_theorem:"actual_common_older_residual_history",new_result:"CommonOlderResidualData",new_caller_assumptions:[],unresolved_actual_prefix:"[12,18,18,14+2*h]",old_predicate_zero_cut_not_proved:true},
    original_diagnostic:I.diagnostic,original_compile_receipt:I.compileReceipt,
    counterexample:I.counterexample,counterexample_audit:I.counterexampleAudit,diagnosis:I.diagnosis.pin
  };
  const api={
    schema:"R94_C396_COMMON_OLDER_RESIDUAL_R2_COMPLETE_API_V1",
    author:"proof_inventory",status:"SOURCE_ONLY_NOT_RUN",
    source:O.source.pin,audit:O.audit.pin,input_pins:inputPins,
    current_public_theorem:{name:"actual_common_older_residual_history",full_inputs:12,header:newHeader,ordered_application:"actual_common_older_residual_history t LF a b h f fitF aBit bBit hBit canF frontF"},
    retired_unconditional_theorem:{name:"actual_common_older_history",old_header:oldHeader,status:"UNSUPPORTED_BY_THE_ORIGINAL_PRIVATE_SCALAR; NOT_DECLARED_IN_R2"},
    preserved_conditional_predicate:{name:"CommonOlderData",full_inputs:6,raw:O.old_strong_predicate,status:"LITERAL_CONDITIONAL_PREDICATE_WITHOUT_AN_UNCONDITIONAL_CONSTRUCTOR"},
    residual_predicate:{name:"CommonOlderResidualData",full_inputs:6,raw:O.residual_predicate,status:"NEW_WEAKER_ACTUAL_HISTORY_RESULT"},
    complete_imported_audit:audit,
    witness_route:{same_original_f:true,g:"orbit 196 (t-1)",p:"orbit 196 (t-2)",q:"orbit 196 (t-3)",new_choices:0,original_choices:3,all_old_columns_and_maps_retained:true,independent_low_far_ports_retained:true},
    new_scalar_scope:"q_third proves only its first three conclusions. The bit alternative is explicit and is applied to the same already stored q.",
    downstream_boundary:{unchanged_old_producer_callers_eligible:false,conditional_stronger_predicate_consumers_remain_conditional:true,unconditional_one_one_return_or_descent_not_claimed:true,old_native_sources_never_accepted:true},
    historical_source_reviews:{source:I.oldSource.pin,peer:I.historicalPeer.pin,status:"PRESERVED_HISTORY; DOES_NOT_OVERRULE_THE_NEW_COUNTEREXAMPLE"},
    execution:{native:"NOT_RUN",accepted_proof_replays:0,original_log_endpoint_calls:0,object_payload_reads:0,provider_reconstruction:false,old_review_program_replays:0,new_runtime_queue_assembled:false}
  };
  const report={
    schema:"R94_C396_COMMON_OLDER_RESIDUAL_R2_BOUNDED_AUTHOR_REPORT_V1",
    author:"proof_inventory",independent_review:false,status:"AUTHOR_METADATA_PASS",
    selected_source:O.source.pin,selected_audit:O.audit.pin,input_pins:inputPins,
    check_count:checks.length,checks,
    mathematical_contract_change:true,old_false_scalar_diagnosis:I.diagnosis.pin,
    new_source_review:"PENDING",native:"NOT_RUN"
  };
  const box=(key,obj,path)=>{const raw=JSON.stringify(obj,null,2)+"\n";return {key,pin:{path:base+path,blob:U.git(raw),bytes:U.bytes(raw),sha256:U.sha256(raw)},raw};};
  return {
    inverse:box("inverse",inverse,"reviews/c396-CommonOlderHistory-R1-R2-residual-whole-inverse.json"),
    api:box("api",api,"contracts/c396-CommonOlderHistory-residual-R2-complete-API.json"),
    report:box("report",report,"reviews/c396-CommonOlderHistory-residual-R2-author-report.json")
  };
};
const O=build(I,U);
return {source:O.source,audit:O.audit,...packageOutputs(I,U,O)};
}