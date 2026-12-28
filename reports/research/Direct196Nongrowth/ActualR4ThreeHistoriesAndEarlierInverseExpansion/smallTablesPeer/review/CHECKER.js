
"use strict";
const {H,U}=new Function(I.utilities.raw+";return{H,U};")();
const checks=[];
function record(id,ok,evidence){checks.push({id,pass:!!ok,evidence});}
function equal(id,a,b){record(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
function norm(s){return s.replace(/\s+/g,"");}
function bare(raw,name,kind="theorem"){
 const q=U.signature(raw,name,kind),tail=raw.slice(q.start);
 const at=tail.slice(1).search(/^(?:(?:private\s+)?(?:theorem|def|end)\b|#print\b)/m);
 return (at<0?tail:tail.slice(0,at+1)).trimEnd();
}
function body(raw,name,kind="theorem"){
 const d=bare(raw,name,kind);return d.slice(d.indexOf(":=")+2).trim();
}
function literal(raw,name){
 const d=body(raw,name,"def");
 if(!/^[0-9\s,[\]()]+$/.test(d))throw Error("nonliteral row declaration "+name);
 return JSON.parse(d.replace(/\(/g,"[").replace(/\)/g,"]"));
}
function shapeNorm(raw,name,role){
 let s=bare(raw,name);
 for(const token of ["Rows","Targets","Pairs"])s=s.replaceAll(role+token,"selected"+token);
 return norm(s);
}
function f(role){return I.files[role].raw;}
function imports(raw){return [...raw.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);}
function publicNames(raw){return [...raw.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);}
for(const [role,file] of Object.entries(I.files)){
 const p=H.textPin(file.raw);
 equal("pin:"+role,p,{bytes:file.pin.bytes,sha256:file.pin.sha256,git_blob:file.pin.git_blob});
 record("custody:"+role,file.pin.full_readback===true&&file.pin.genuine_read===true,{pin:file.pin.git_blob,reader:file.pin.reader});
}
equal("utilities-pin",H.textPin(I.utilities.raw),I.utilities.pin);
equal("scope-no-replay",[I.scope.tableProducerExecutions,I.scope.oldSchemaComparisons,I.scope.oldRankProofExecutions,I.scope.native],[0,0,0,0]);
equal("selected-public-arities-expected",I.expected.modules.length,2);

const delta=JSON.parse(f("selectionDelta"));
const earlierInput=JSON.parse(f("earlierInput"));
const growingResult=JSON.parse(f("growingResult"));
const earlierResult=JSON.parse(f("earlierResult"));
const donorReceipt=JSON.parse(f("schemaPeerComplete"));
const failedPrediction=JSON.parse(f("failedPrediction"));
const growingRows=literal(f("growingSource"),"growingRows");
const earlierRows=literal(f("earlierSource"),"earlierRows");
equal("growing-exact-selected-rows",growingRows,I.expected.growingRows);
equal("earlier-exact-selected-rows",earlierRows,I.expected.earlierRows);
equal("selected-row-counts",[growingRows.length,earlierRows.length],[3,3]);
const remaining=literal(f("priorEarlier"),"remainingCases");
const retained=remaining.filter(row=>JSON.stringify(row[0])===JSON.stringify(I.expected.olderTarget));
equal("prior-remaining-target-unique",retained.length,1);
equal("growing-targets-exact-earlier-retained-options",growingRows.map(x=>x[0]),retained[0][1]);
equal("earlier-targets-exact-selected-growing-parents",earlierRows.map(x=>x[0]),growingRows.flatMap(x=>x[1]));
equal("earlier-producer-input-targets",earlierInput.targets.map(x=>x.word),earlierRows.map(x=>x[0]));
equal("earlier-producer-input-case-labels",earlierInput.targets.map(x=>x.r),[4,4,4]);
equal("earlier-producer-parent-binding",earlierInput.parentRows,I.files.growingResult.pin.git_blob);
equal("earlier-producer-source-binding",earlierInput.provider,I.files.inverse.pin.git_blob);
equal("earlier-producer-code-binding",earlierInput.calculator,I.files.calculator.pin.git_blob);

for(const [label,rows,result,outer] of [["growing",growingRows,growingResult,9],["earlier",earlierRows,earlierResult,4]]){
 for(let i=0;i<rows.length;i++){
  const [target,parents]=rows[i],saved=result.rows.filter(x=>JSON.stringify(x.target)===JSON.stringify(target));
  equal(label+"-row"+i+"-unique-saved-target",saved.length,1);
  equal(label+"-row"+i+"-saved-complete-predecessors",parents,saved[0].predecessors);
  equal(label+"-row"+i+"-saved-nongrowing-component",parents,saved[0].nonOverflow);
  equal(label+"-row"+i+"-saved-growing-component",saved[0].overflow,[]);
  equal(label+"-row"+i+"-word-lengths",[target.length,...parents.map(x=>x.length)],[5,5]);
  record(label+"-row"+i+"-nat-coefficients",[target,...parents].every(x=>x.every(n=>Number.isInteger(n)&&n>=0&&n<=18)),{target,parents});
  equal(label+"-row"+i+"-parent-head",parents.map(x=>x[0]),[outer]);
 }
}
equal("earlier-result-all-selected-targets",earlierResult.rows.map(x=>x.target),earlierRows.map(x=>x[0]));
equal("earlier-result-preserved-execution-history",[earlierResult.executions,earlierResult.oldTargetsExecuted,earlierResult.nativeInvocations],[1,0,0]);
equal("earlier-result-preserved-native-status",earlierResult.status,"COMPUTED_LEAN_TABLE_PENDING");

equal("selection-forward-whole",delta.unchangedPrefix+delta.newSpan+delta.unchangedSuffix,f("growingSource"));
equal("selection-prefix-offset",delta.unchangedPrefix.length,delta.offset);
equal("selection-inverse-whole-pin",H.textPin(delta.unchangedPrefix+delta.oldSpan+delta.unchangedSuffix).git_blob,delta.superseded);
equal("selection-prior-provider",delta.reusedProvider,I.files.priorEarlier.pin.git_blob);
record("selection-meaning-restriction-explicit",delta.publicDefinitionMeaning.includes("restricted from16 to3")&&delta.publicDefinitionMeaning.includes("No semantic-equivalence claim"),delta.publicDefinitionMeaning);
equal("failed-prediction-correction",[failedPrediction.claimedEmpty,failedPrediction.actualEmpty,failedPrediction.claimedNonempty,failedPrediction.actualNonempty,failedPrediction.correction],[14,0,2,16,14371]);
equal("failed-prediction-not-recomputed",[failedPrediction.sourceCorrections,failedPrediction.computationReplay],[0,0]);
equal("later-selection-reuse-event",I.history.producerPredictionFailure.selectionReuseEvent,14377);
equal("schema-receipt-scope",[donorReceipt.checks,donorReceipt.findings,donorReceipt.history.inverseComputations,donorReceipt.history.native],[169,12,0,0]);
equal("schema-receipt-source",donorReceipt.selected.source.git_blob,I.files.schemaSource.pin.git_blob);
equal("schema-receipt-report-reference",donorReceipt.report.git_blob,"0cce6a0bec309845cabb7226b270f4f01939dc14");
equal("source-import-provider",imports(f("inverse")),["Std"]);
equal("prefix-predecessors-definition",norm(body(f("inverse"),"prefixPredecessors","def")),norm("(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p"));
record("provider-overapproximation-not-existence",f("inverse").includes("overapproximation")&&f("inverse").includes("No assertion of full-word realizability"),I.files.inverse.pin.git_blob);
record("calculator-published-envelope-only",f("calculator").includes("root370-new-boundary-predecessor-result-v1")&&growingResult.schema==="root370-r4-sixteen-growing-predecessor-result-v1"&&earlierResult.schema==="root370-r4-three-new-grandparent-result-v1",{calculatorExecuted:false,publicationSchemaRenamingPreserved:true});

const apis=[];
for(const m of I.expected.modules){
 const src=f(m.role+"Source"),aud=f(m.role+"Audit"),rows=m.role==="growing"?growingRows:earlierRows;
 equal(m.role+"-source-imports",imports(src),["P196.Agent104P620Witness.PrefixInverse"]);
 equal(m.role+"-audit-imports",imports(aud),[m.module]);
 record(m.role+"-namespace",src.includes("namespace "+m.namespace+"\n")&&src.endsWith("end "+m.namespace+"\n"),m.namespace);
 record(m.role+"-audit-namespace",aud.includes("open "+m.namespace+"\n"),m.namespace);
 equal(m.role+"-options",[...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]);
 equal(m.role+"-public-declarations",publicNames(src),["checked_rows","predecessor_supported",m.outerName]);
 equal(m.role+"-private-declarations",[...src.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),["checked_parent_outer"]);
 record(m.role+"-no-holes-or-native-shortcut",!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide)\b/.test(src),{sourceOnly:true});
 equal(m.role+"-target-definition",norm(body(src,m.targetName,"def")),norm(m.rowName+".map Prod.fst"));
 equal(m.role+"-pair-definition",norm(body(src,m.pairName,"def")),norm(m.rowName+".flatMap (fun row => row.2.map (fun q => (row.1, q)))"));
 equal(m.role+"-checked-rows-schema",shapeNorm(src,"checked_rows",m.role),shapeNorm(f("schemaSource"),"checked_rows","boundary"));
 equal(m.role+"-membership-proof-schema",shapeNorm(src,"predecessor_supported",m.role),shapeNorm(f("schemaSource"),"predecessor_supported","boundary"));
 equal(m.role+"-row-proof-complete",norm(body(src,"checked_rows")),norm("by decide"));
 equal(m.role+"-outer-private-type",norm(U.signature(src,"checked_parent_outer").returnType),norm(m.pairName+".all (fun pq => decide (pq.2.headD 0 = "+m.outerValue+")) = true"));
 equal(m.role+"-outer-private-proof",norm(body(src,"checked_parent_outer")),norm("by decide"));
 const expectedOuterBody="by\n  have hPair := predecessor_supported p q hp hq\n  exact of_decide_eq_true\n    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)";
 equal(m.role+"-outer-proof-same-pair",norm(body(src,m.outerName)),norm(expectedOuterBody));
 equal(m.role+"-all-pair-heads",rows.flatMap(x=>x[1]).map(x=>x[0]),[m.outerValue,m.outerValue,m.outerValue]);
 let counter=0;
 const expandedAudit=aud.replace(/^example\b/gm,()=> "theorem importedAudit"+counter++);
 equal(m.role+"-audit-example-count",counter,3);
 const names=["checked_rows","predecessor_supported",m.outerName];
 const expectedTypes=[
  m.rowName+".all (fun row => decide (prefixPredecessors row.1 = row.2)) = true",
  "(p, q) ∈ "+m.pairName,
  "q.headD 0 = "+m.outerValue
 ];
 const expectedBinders="(p q : List Nat) (hp : p ∈ "+m.targetName+") (hq : q ∈ prefixPredecessors p)";
 for(let j=0;j<names.length;j++){
  const qs=U.signature(src,names[j]),qa=U.signature(expandedAudit,"importedAudit"+j);
  equal(m.role+"-"+names[j]+"-full-arity",qs.names.length,j===0?0:4);
  equal(m.role+"-"+names[j]+"-binder-order",qs.names,j===0?[]:["p","q","hp","hq"]);
  equal(m.role+"-"+names[j]+"-binder-types",norm(qs.binderText),norm(j===0?"":expectedBinders));
  equal(m.role+"-"+names[j]+"-result",norm(qs.returnType),norm(expectedTypes[j]));
  equal(m.role+"-"+names[j]+"-entire-audit-type",norm(qa.source_type),norm(qs.source_type));
  equal(m.role+"-"+names[j]+"-audit-caller",norm(body(expandedAudit,"importedAudit"+j)),norm(names[j]+(j===0?"":" p q hp hq")));
  apis.push({namespace:m.namespace,name:names[j],arity:qs.names.length,sourceType:qs.source_type,auditType:qa.source_type,arguments:qs.names});
 }
 equal(m.role+"-complete-axiom-queries",[...aud.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),names.map(n=>m.namespace+"."+n));
 record(m.role+"-no-actual-orbit-premise",!/\b(?:Canonical|Palindrome|orbit|Admissible)\b/.test(src),{status:"Conditional list-predecessor relation only"});
}
const priorSignature=U.signature(f("priorEarlier"),"numeric_after_six_remaining");
equal("prior-reuse-exact-arity",priorSignature.names.length,15);
equal("prior-reuse-explicit-premises",priorSignature.names,["n","t","hn","ht","e","d","W","L","he","hd","hL","p","options","hp","hcurrent"]);
record("prior-reuse-time-and-width-preserved",priorSignature.binderText.includes("(ht : 6 ≤ t)")&&priorSignature.binderText.includes("(hL : 5 ≤ L)"),priorSignature.header);
record("prior-reuse-exact-membership-preserved",priorSignature.binderText.includes("(hp : (p,options) ∈ remainingCases)")&&priorSignature.binderText.includes("(hcurrent : wordPrefix (columnSum d L) 5 = p)"),priorSignature.header);
equal("reviewer-predispatch-failure-count",I.history.reviewerPreDispatchFailures.length,1);
record("reviewer-predispatch-failure-not-comparison",I.history.reviewerPreDispatchFailures.every(x=>x.dispatchExecuted===false&&x.comparisonExecuted===false&&x.sourceChanged===false),I.history.reviewerPreDispatchFailures);
equal("source-audit-no-edits",[I.history.sourceEdits,I.history.auditEdits],[0,0]);
const findings=[
 {id:"selected-growing-data",status:"PASS",text:"The selected growing table contains precisely the three retained targets and their three saved singleton predecessor rows."},
 {id:"new-earlier-data",status:"PASS",text:"The earlier table contains exactly the three saved new targets, each identical to a selected growing predecessor, with the complete saved singleton predecessor result."},
 {id:"no-producer-replay",status:"PASS",text:"No prefix inverse, calculator, rank certificate, old schema comparison or native program was executed. The other thirteen growing targets were not mathematically reviewed."},
 {id:"exact-selection-delta",status:"PASS",text:"The recorded prefix and suffix reconstruct the selected source exactly, and the reverse span reconstructs the superseded source pin. The domain restriction from sixteen targets to three is explicitly semantic."},
 {id:"prior-domain",status:"PASS",text:"The selected three targets match the second remainingCases branch. The existing fifteen-argument theorem keeps positive initial value, time at least six, both canonical rows, width, table membership and exact current prefix explicit."},
 {id:"membership-schema",status:"PASS",text:"Both checked_rows and predecessor_supported declarations are exact schema transports of the previously reviewed donor after row/target/pair renaming."},
 {id:"same-witness",status:"PASS",text:"The proof selects a table row for the supplied p, transports the supplied q membership through its exact row equality, and constructs the same pair using List.mem_map and List.mem_flatMap."},
 {id:"outer-head",status:"PASS",text:"The two parent-head results consume the same established pair and return its actual headD value, nine and four respectively. The selected data confirms those head values."},
 {id:"full-apis",status:"PASS",text:"Each module exposes only checked_rows, predecessor_supported and the parent-head theorem, with full arities zero, four and four."},
 {id:"imported-audits",status:"PASS",text:"Every public declaration has an identical full imported type, a complete positional application and its fully qualified axiom query."},
 {id:"import-cone",status:"PASS",text:"Both modules import only the exact PrefixInverse provider, which imports Std. The provider defines prefixPredecessors as the nonoverflow and overflow list union."},
 {id:"no-existence-promotion",status:"PASS",text:"The relation remains an overapproximation on lists. No actual-orbit witness, full-word realizability or new global exclusion is asserted."},
 {id:"history-preserved",status:"PASS",text:"The false two-survivor prediction and correction event 14371 remain explicit, followed by existing-case reuse event 14377. The earlier result publication envelope is preserved without claiming a byte-identical producer rerun."},
 {id:"reviewer-failure",status:"PASS",text:"One reviewer orchestration syntax failure occurred before any nested tool or selected comparison dispatch. It is retained separately from source and mathematical status."},
 {id:"native-qualification",status:"PENDING_NATIVE",text:"The complete by decide certificates are present in both selected modules, but this review does not compile or evaluate them. Source/table-fidelity/API review is the only new credit."},
 {id:"independence",status:"DISCLOSED",text:"Reviewer 387 authored adjacent rank-reuse adapters, not either selected table or the saved inverse producer. Existing donor review is reused without replay."}
];
return {
 schema:"p196-four-growing-earlier-tables-independent-report-v1",
 status:checks.every(x=>x.pass)?"PASS_SOURCE_TABLE_FIDELITY_API":"FAIL",
 reviewer:387,author:370,task:I.task,
 checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
 findings:findings.length,observations:findings,checksDetail:checks,apis,
 selected:{
  growing:{source:I.files.growingSource.pin,audit:I.files.growingAudit.pin},
  earlier:{source:I.files.earlierSource.pin,audit:I.files.earlierAudit.pin}
 },
 rows:{growing:growingRows,earlier:earlierRows},
 reuse:{schemaPeer:I.files.schemaPeerComplete.pin,earlierProvider:I.files.priorEarlier.pin,inverseProvider:I.files.inverse.pin},
 history:{
  selectedComparisons:1,sourceEdits:0,auditEdits:0,
  reviewerPreDispatchFailures:I.history.reviewerPreDispatchFailures,
  priorPredictionFailure:I.files.failedPrediction.pin,
  sourceSelectionDelta:I.files.selectionDelta.pin,
  calculatorExecutions:0,oldThirteenCasesReviewed:false,oldComparisons:0,native:0
 },
 qualification:"Source/table-fidelity/API review only. No inverse enumeration, old proof replay, Lean compilation, native admission or actual-orbit existence claim."
};
