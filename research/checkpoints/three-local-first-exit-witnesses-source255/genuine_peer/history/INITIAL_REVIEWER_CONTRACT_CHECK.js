
const U = new Function(INPUTS.type_utilities)();
const H = new Function(INPUTS.fingerprint_code)();
const rows=[];function check(name,pass,detail){rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
function span(text,name){const all=[...text.matchAll(/^(?:(?:private|protected)\s+)?(?:def|theorem|abbrev)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];const i=all.findIndex(m=>m[1]===name);if(i<0)throw Error("Missing declaration "+name);return text.slice(all[i].index,all[i+1]?.index??text.length);}
const source=INPUTS.source,audit=INPUTS.audit,origins=JSON.parse(INPUTS.origins);
const selected=[
 {raw:INPUTS.foundation,names:["Canonical","Admissible"],origin:origins.Foundation_current_source.pin.git_blob_sha1},
 {raw:INPUTS.parent228,names:["SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry"],origin:origins.original17_source228.pin.git_blob_sha1},
 {raw:INPUTS.parent242,names:["LowerFourRunState","LowerFourMatchedExit","LowerFourFirstMatchedExit"],origin:origins.source242.pin.git_blob_sha1},
 {raw:source,names:["OriginalSeventeenCaller","SameSelectedFirstExit","CompleteOriginal17FirstExitExample"],origin:origins.selected_complete_definition_texts[3].origin}
];
const propInputs=selected.map(s=>s.names.map(n=>span(s.raw,n)).join("\n")+"\ntheorem _peerBoundary : True := by trivial\n");
const defs=U.makeDefinitions(propInputs),normal=a=>JSON.stringify(U.canonicalAst(a));
const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("sole exact accepted242 import",JSON.stringify([...source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111FourLowerFiniteExit"]));
check("sole exact source audit import",JSON.stringify([...audit.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]))===JSON.stringify(["OneEightLow111RemainingFirstExitWitnesses"]));
check("three closed public declarations",JSON.stringify([...source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]))===JSON.stringify(INPUTS.theorems));
check("three corresponding public literal declarations",JSON.stringify([...audit.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]))===JSON.stringify(INPUTS.theorems.map(n=>"literal_"+n)));
check("no unsafe or unproved source proof extension",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(strip(source)));
check("no unsafe or unproved audit proof extension",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(strip(audit)));
check("only helper arithmetic omega",([...strip(source).matchAll(/\bomega\b/g)]).length===1&&span(source,"first_finish_is_five").includes("by omega"));
check("all other private/public decide work remains proof source, no external code",!/\b(?:run_tac|run_elab|extern|implemented_by|eval|IO\.)\b/.test(strip(source)));
const sourceQueries=[...source.matchAll(/^#(check|print axioms)\s+(\w+)/gm)].map(m=>m[1]+" "+m[2]),auditQueries=[...audit.matchAll(/^#(check|print axioms)\s+(\w+)/gm)].map(m=>m[1]+" "+m[2]);
check("six ordered source queries",JSON.stringify(sourceQueries)===JSON.stringify(INPUTS.theorems.flatMap(n=>["check "+n,"print axioms "+n])));
check("six ordered full-audit queries",JSON.stringify(auditQueries)===JSON.stringify(INPUTS.theorems.flatMap(n=>["check literal_"+n,"print axioms literal_"+n])));
for(let i=0;i<selected.length;i++){const reported=U.definitionBlocks(origins.selected_complete_definition_texts[i].text);const actual=U.definitionBlocks(propInputs[i]);for(const a of actual){const r=reported.find(x=>x.name===a.name);check("complete actual definition "+a.name,!!r&&JSON.stringify(a.params)===JSON.stringify(r.params)&&normal(a.ast)===normal(r.ast));}}
check("exact current Foundation whole source identity",JSON.stringify(H.fingerprint(INPUTS.foundation))===JSON.stringify(origins.Foundation_current_source.pin));
check("exact current accepted242 source identity",JSON.stringify(H.fingerprint(INPUTS.parent242))===JSON.stringify(origins.source242.pin));
check("exact retained228 source identity",JSON.stringify(H.fingerprint(INPUTS.parent228))===JSON.stringify(origins.original17_source228.pin));
const old=U.binders(U.literalDeclaration(INPUTS.parent228,"same_small_low110_surviving_next_support").header),parent=U.binders(U.literalDeclaration(INPUTS.parent242,"same_small_low110_four_six_eleven_lower_finite_exit").header);
check("original17 five data and twelve propositions",old.length===17&&parent.length===17&&JSON.stringify(old.slice(0,5).map(x=>x.name))===JSON.stringify(["P","U","W","L","i"]));
const originalCaller=defs.OriginalSeventeenCaller;
check("same five actual caller parameters",JSON.stringify(originalCaller.params)===JSON.stringify(old.slice(0,5).map(x=>x.name)));
function andTerms(a){return a.k==="op"&&a.op==="∧"?[a.a,...andTerms(a.b)]:[a];}
const callerTerms=andTerms(originalCaller.ast);
check("twelve complete caller conjuncts",callerTerms.length===12);
for(let i=0;i<12;i++){check("caller exact old input "+old[i+5].name,normal(callerTerms[i])===normal(old[i+5].type));check("same actual242 input "+old[i+5].name,normal(parent[i+5].type)===normal(old[i+5].type));}
const matchedOrigin=origins.Matched_binding.body,oldLiteral=U.literalDeclaration(INPUTS.actual244_audit,"literal_same_lower_four_base_two_existing_exit");
const literalState=U.literalBinders(oldLiteral.header).find(x=>x.name==="state");
check("exact accepted244 literal bytes",JSON.stringify(H.fingerprint(INPUTS.actual244_audit))===JSON.stringify(matchedOrigin.type_binding_origin.audit));
check("complete historical Matched binding state equals actual accepted literal",normal(U.parseLiteral(literalState.type).ast)===normal(U.parseLiteral(matchedOrigin.complete_raw_literal_state_type.replace(/^\(state\s*:\s*/,"").slice(0,-1)).ast)));
const used=new Set(),contracts=[];
for(const name of INPUTS.theorems){const a=U.literalDeclaration(source,name),b=U.literalDeclaration(audit,"literal_"+name);check(name+" has no added caller premise",a.header.trim()==="theorem "+name&&b.header.trim()==="theorem literal_"+name);const ast=U.expand(U.parseLean(a.result),defs,used),lit=U.parseLiteral(b.result);check(name+" entire expanded result alpha-equality",JSON.stringify(U.canonicalAst(ast))===JSON.stringify(U.literalCanonical(lit.ast)),{literal_tokens:lit.tokens});check(name+" exact literal proof alias",span(audit,"literal_"+name).includes(":= by\n  exact "+name+"\n"));contracts.push({name,literal_tokens:lit.tokens,source_result:a.result,expanded_result_ast:ast,literal_result_ast:lit.ast});}
const expandedCaller=U.expand(U.parseLean("OriginalSeventeenCaller P U W L i"),defs);
const proofUses=INPUTS.cases.map(c=>{
 const {suffix,symbol,W,L,base}=c;
 check("canonical_"+suffix+" applies exact Foundation theorem",span(source,"caller_"+suffix).includes("canonical_admissible "+c.seed+" seedDigits"+symbol+" "+W+" canonical_"+suffix));
 check("caller_"+suffix+" actual hPU covers all Fin "+L,span(source,"caller_"+suffix).includes("∀ s : Fin "+L+",nextColumns p"+symbol+" "+W+" s=u"+symbol+" s")&&span(source,"caller_"+suffix).includes("(fun s hs => actual ⟨s,hs⟩)"));
 check("caller_"+suffix+" uses exact two nongrowth transports",span(source,"caller_"+suffix).includes("simpa only [nextWidth,uc,if_pos rfl]")&&span(source,"caller_"+suffix).includes("simpa only [nextWidth,tc,if_pos rfl]"));
 check("selected_"+suffix+" uses same explicit matched base",span(source,"selected_"+suffix).includes("refine ⟨by decide,"+base+",?_⟩"));
 check("selected_"+suffix+" full interval retains same index",span(source,"selected_"+suffix).includes("have same : s=5 := Nat.le_antisymm before after")&&span(source,"selected_"+suffix).includes("exact frame"));
 check("public "+suffix+" same finite witness projections",span(source,"same_original17_base_"+suffix+"_history").includes("⟨5,chosen.1,chosen.2.1,chosen.2.2.1,chosen.2.2.2.1,chosen.2.2.2.2.1⟩"));
 check("public "+suffix+" proves first finish uniqueness with its same U",span(source,"same_original17_base_"+suffix+"_history").includes("first_finish_is_five u"+symbol+" (by decide)"));
 return{suffix,base};
});
check("literal leaves no custom project state abbreviation",!/\b(?:Canonical|Admissible|OriginalSeventeenCaller|SameSelectedFirstExit|CompleteOriginal17FirstExitExample|SmallLow110Survivor|SmallLow110SurvivingAt|SmallLow110SurvivingEntry|LowerFourRunState|LowerFourMatchedExit|LowerFourFirstMatchedExit|Matched|LowerMismatch|UpperMismatch)\b/.test(strip(audit).replace(/^import[^\n]*$/gm,"")));
return{schema:"source255-genuine-current-contract-comparisons-v1",rows,pass:rows.every(r=>r.pass),count:rows.length,used_definitions:[...used].sort(),contracts,definition_inputs:propInputs,old_suites_executed:0};
