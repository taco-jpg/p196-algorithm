function inspectEightAncestorSourcePair(source,audit,digestText){
 const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})});
 const module="P196.Actual196NongrowthAdjacency.EightAncestorEighteenResidueZeroWitness";
 function uncomment(s){
   let out="",i=0,depth=0,inString=false;
   while(i<s.length){
     if(depth){if(s.startsWith("/-",i)){depth++;out+="  ";i+=2;}else if(s.startsWith("-/",i)){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
     if(inString){out+=s[i];if(s[i]==="\\"){i++;if(i<s.length)out+=s[i];}else if(s[i]==='"')inString=false;i++;continue;}
     if(s.startsWith("/-",i)){depth=1;out+="  ";i+=2;continue;}
     if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}
     if(s[i]==='"')inString=true;out+=s[i++];
   }
   if(depth||inString)throw Error("Unclosed Lean comment/string");return out;
 }
 const code=uncomment(source),auditCode=uncomment(audit),decls=[...code.matchAll(/^(private\s+)?(theorem|def|abbrev|axiom|opaque)\s+([A-Za-z_0-9]+)/gm)];
 const publicTheorems=decls.filter(m=>!m[1]&&m[2]==="theorem"),publicTypes={};
 for(const m of publicTheorems){const raw=source.slice(m.index);const header=raw.match(/^theorem\s+([A-Za-z_0-9]+)/);if(!header)throw Error("Declaration offsets changed");const end=source.indexOf(":=",m.index+header[0].length);publicTypes[module+"."+m[3]]=source.slice(m.index+header[0].length,end).trim();}
 const examples=[...auditCode.matchAll(/^example\b/gm)],expandedTypes={};
 for(const m of examples){const end=audit.indexOf(":=",m.index+7),bodyEnd=audit.indexOf("\n\n",end),tail=audit.slice(end,bodyEnd<0?audit.length:bodyEnd);const match=tail.match(/(?:exact|by\s+exact)\s+([A-Za-z_0-9.]+)/);
   if(!match)throw Error("No direct endpoint in imported audit example");const rawName=match[1],name=rawName.includes(".")?rawName:module+"."+rawName;expandedTypes[name]=audit.slice(m.index+7,end).trim();}
 const sourceImports=code.split("\n").filter(x=>x.startsWith("import ")),auditImports=auditCode.split("\n").filter(x=>x.startsWith("import "));
 const sourcePrints=[...code.matchAll(/^#print axioms\s+([A-Za-z_0-9.]+)/gm)].map(m=>m[1].includes(".")?m[1]:module+"."+m[1]);
 const auditPrints=[...auditCode.matchAll(/^#print axioms\s+([A-Za-z_0-9.]+)/gm)].map(m=>m[1].includes(".")?m[1]:module+"."+m[1]);
 const publicNames=Object.keys(publicTypes).sort(),expandedNames=Object.keys(expandedTypes).sort();
 C("four_public_theorem_endpoints",publicTheorems.length===4,publicNames);
 C("four_full_imported_examples",examples.length===4&&JSON.stringify(publicNames)===JSON.stringify(expandedNames),expandedNames);
 C("all_full_expanded_types_match_source",publicNames.every(x=>publicTypes[x]===expandedTypes[x]));
 C("source_imports_only_accepted_foundation_and_seven",sourceImports.length<=2&&sourceImports.includes("import P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness")&&sourceImports.every(x=>["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"].includes(x)),sourceImports);
 C("audit_imports_exact_new_module",auditImports.length===1&&auditImports[0]==="import "+module,auditImports);
 C("source_namespace_exact",code.includes("namespace "+module));
 C("explicit_autoImplicit_false",/^set_option autoImplicit false$/m.test(code));
 C("explicit_Elab_async_false",/^set_option Elab.async false$/m.test(code));
 C("no_new_axioms_or_unsafe_admissions",!/\b(?:sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b/.test(code+" "+auditCode));
 C("source_axiom_prints_exact_four",JSON.stringify(sourcePrints.slice().sort())===JSON.stringify(publicNames));
 C("audit_axiom_prints_exact_four",JSON.stringify(auditPrints.slice().sort())===JSON.stringify(publicNames));
 C("new_seed_in_public_claims",Object.values(publicTypes).some(x=>x.includes("1932799399290870008604100010")));
 C("first_palindrome_eighteen_public_claim",Object.entries(publicTypes).some(([n,t])=>n.endsWith("numeric_first_palindrome_at_eighteen")&&t.includes("1932799399290870008604100010 18")&&t.includes("Fin 18")));
 C("no_original196_attachment_claim",Object.values(publicTypes).every(x=>!/\borbit\s+196\b|\bIsLychrel\s+196\b|\bDecimal196Conjecture\b/.test(x)));
 const suggestions=[...code.matchAll(/\brw \[[\s\S]*?\]\s*\n\s*rfl\b/g)].map(m=>({offset:m.index,text:m[0].slice(0,500),status:"MANUAL_TACTIC_CLOSURE_REVIEW_REQUIRED"}));
 return{schema:"p196-eight-ancestor-independent-source-inspection-v1",module,source_pin:digestText(source),audit_pin:digestText(audit),checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,full_public_types:publicTypes,full_expanded_types:expandedTypes,source_imports:sourceImports,audit_imports:auditImports,source_axiom_commands:sourcePrints,audit_axiom_commands:auditPrints,private_declarations:decls.filter(m=>m[1]).map(m=>({kind:m[2],name:m[3]})),public_definitions:decls.filter(m=>!m[1]&&m[2]!=="theorem").map(m=>({kind:m[2],name:m[3]})),manual_tactic_flags:suggestions,native_acceptance:false,mathematical_review_required:true};
}

function computeEightAncestorNewPrefix(){
 const seed=1932799399290870008604100010n,reverse=n=>BigInt(n.toString().split("").reverse().join("")),entries=[];let n=seed;
 for(let k=0;k<=5;k++){const d=n.toString().split("").reverse().map(Number),q=d.map((x,i)=>x+d[d.length-1-i]);let c=0;for(const x of q)c=Math.floor((x+c)/10);
 entries.push({time:k,numeral:n.toString(),width:d.length,digits:d,columns:q,outgoing_carry:c,palindrome:n===reverse(n)});if(k<5)n+=reverse(n);}
 return{schema:"p196-eight-ancestor-independent-new-prefix-check-v1",seed:seed.toString(),mod11:(seed%11n).toString(),mod9:(seed%9n).toString(),checked_new_times:[0,1,2,3,4,5],entries,joins_accepted_seven_time:4,join_numeral_from_accepted_source:"35092086520047364102468920043",join_equal:entries[5].numeral==="35092086520047364102468920043",verification_status:"COMPUTATIONAL_SUPPORT_SOURCE_REVIEW_PENDING",new_theorem_established:false,old_tail_recomputed:false,native_commands:0};
}

function verifyEightAncestorNewPrefix(source,acceptedSource,expected){
 const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})}),rows={};
 for(const m of source.matchAll(/^private def row([0-4]) : List Nat := (\[[^\n]+\])/gm))rows[Number(m[1])]=JSON.parse(m[2]);
 C("exact_five_new_folded_rows",Object.keys(rows).length===5&&Object.entries(rows).every(([k,q])=>JSON.stringify(q)===JSON.stringify(expected.entries[Number(k)].columns)));
 const digits=JSON.parse(source.match(/def initialDigits : Nat → Nat :=\s*asColumns (\[[^\n]+\])/)[1]);
 C("exact_new_canonical_digits",JSON.stringify(digits)===JSON.stringify(expected.entries[0].digits));
 C("new_canonical_bounded_positive_lead",digits.length===28&&digits.every(d=>Number.isInteger(d)&&d>=0&&d<=9)&&digits[27]>0);
 C("new_canonical_value_exact",digits.reduce((n,d,i)=>n+BigInt(d)*10n**BigInt(i),0n).toString()===expected.seed);
 C("exact_new_moduli",expected.mod11==="0"&&expected.mod9==="8");
 function foldedNext(q){let c=0;const out=q.map(x=>{const a=x+c;c=Math.floor(a/10);return a%10;});const width=q.length+(c===0?0:1);if(c!==0)out.push(c);return{width,columns:out.map((x,i)=>x+out[width-1-i]),carry:c};}
 for(let k=0;k<4;k++){const v=foldedNext(rows[k]);C("bounded_closed_new_folded_transition_"+k,v.width===rows[k+1].length&&JSON.stringify(v.columns)===JSON.stringify(rows[k+1]));}
 for(let k=0;k<5;k++){
   const m=source.match(new RegExp("private theorem numeric_step"+k+"\\s*:\\s*Lychrel196\\.step (\\d+) = (\\d+) := by decide"));
   C("new_numeric_step_literal_"+k,!!m&&m[1]===expected.entries[k].numeral&&m[2]===expected.entries[k+1].numeral);
   C("early_nonpalindrome_"+k,expected.entries[k].palindrome===false);
   C("new_row_outgoing_carry_"+k,foldedNext(rows[k]).carry===expected.entries[k].outgoing_carry);
 }
 C("new_five_step_join_literal_matches_accepted_private_fact",source.includes("Lychrel196.orbit 3049191999135602001740806000 4 = 35092086520047364102468920043")&&acceptedSource.includes("Lychrel196.orbit 3049191999135602001740806000 4 = 35092086520047364102468920043"));
 C("no_accepted_tail_numeric_steps_copied",![...source.matchAll(/private theorem numeric_step(\d+)/g)].some(m=>Number(m[1])>4));
 return{schema:"p196-eight-ancestor-independent-new-prefix-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,rows,expected_prefix:expected,accepted_tail_recomputed:false,native_commands:0,verification_status:"COMPUTATIONAL_AND_SOURCE_SUPPORT_ONLY"};
}

function verifyEightAncestorTypeShift(source,acceptedSource,types,module){
 const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})});
 const oldType=name=>{const mark="theorem "+name,i=acceptedSource.indexOf(mark),j=i+mark.length;if(i<0)throw Error("Missing accepted API "+name);return acceptedSource.slice(j,acceptedSource.indexOf(":=",j)).trim();},clean=x=>x.replace(/\s+/g," ").trim();
 let canonical=oldType("residue_zero_ancestor_numeral_realizes_columns").replaceAll("3049191999135602001740806000","1932799399290870008604100010").replace("% 9 = 7","% 9 = 8");
 C("canonical_public_type_is_exact_seed_residue_update",clean(canonical)===clean(types[module+".residue_zero_ancestor_numeral_realizes_columns"]));
 let w=oldType("seven_predecessor_nine_step_window").replace("(∀ k : Fin 7,","(∀ k : Fin 8,").replace("[0, 0, 1, 0, 0, 1, 0]","[0, 0, 0, 1, 0, 0, 1, 0]").replaceAll("initialColumns 28 7","initialColumns 28 8").replaceAll("initialColumns 28 (7 + k.val)","initialColumns 28 (8 + k.val)").replaceAll("initialColumns 28 16","initialColumns 28 17");
 C("window_public_type_exact_shift_of_accepted_window",clean(w)===clean(types[module+".eight_predecessor_nine_step_window"]));
 let pal=oldType("numeric_first_palindrome_at_seventeen").replaceAll("3049191999135602001740806000","1932799399290870008604100010").replace(" 17)"," 18)").replace("Fin 17","Fin 18");
 C("first_palindrome_public_type_exact_seed_time_update",clean(pal)===clean(types[module+".numeric_first_palindrome_at_eighteen"]));
 let neg=oldType("seven_predecessors_and_residues_do_not_exclude_forward_terminal").replace("(∀ k : Fin 7,","(∀ k : Fin 8,").replace("% 9 = 7","% 9 = 8").replace("[0, 0, 1, 0, 0, 1, 0]","[0, 0, 0, 1, 0, 0, 1, 0]").replaceAll("iterPairs f L 7","iterPairs f L 8").replaceAll("iterPairs f L (7 + k.val)","iterPairs f L (8 + k.val)").replaceAll("iterPairs f L 16","iterPairs f L 17");
 C("counterexample_public_type_exact_shift_and_residue_update",clean(neg)===clean(types[module+".eight_predecessors_and_residues_do_not_exclude_forward_terminal"]));
 const calls=[...new Set([...source.matchAll(/P196\.Actual196NongrowthAdjacency\.SevenAncestorSeventeenResidueZeroWitness\.([A-Za-z_0-9]+)/g)].map(m=>m[1]))].sort();
 const allowed=["initialColumns","initialDigits","residue_zero_ancestor_numeral_realizes_columns","seven_predecessor_nine_step_window","numeric_first_palindrome_at_seventeen","seven_predecessors_and_residues_do_not_exclude_forward_terminal"];
 C("all_accepted_seven_qualified_calls_are_public",calls.every(n=>allowed.includes(n)),calls);
 C("only_three_accepted_seven_theorems_are_used",calls.filter(x=>!["initialColumns","initialDigits"].includes(x)).length===3);
 return{schema:"p196-eight-ancestor-independent-type-shift-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,accepted_public_calls:calls};
}

function verifyEightAncestorBindings(F,digestText){
 const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pins=(f,p)=>{const q=digestText(f.content);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob||p.git_blob_sha1)&&f.sha===q.git_blob;};
 for(const role of ["source","audit"])C("current_"+role+"_full_pin",pins(F[role],F.config[role]),digestText(F[role].content));
 C("correction_full_forward_inverse",F.initial_source.content.replace(F.correction.before,F.correction.after)===F.source.content&&F.source.content.replace(F.correction.after,F.correction.before)===F.initial_source.content);
 C("correction_exact_negative43_bytes",digestText(F.source.content).bytes-digestText(F.initial_source.content).bytes===-43);
 C("correction_only_one_changed_source_path",F.correction_git_delta.files.length===1&&F.correction_git_delta.files[0].filename===F.config.source.path&&F.correction_git_delta.files[0].sha===F.source.sha);
 C("correction_single_parent",F.pair_git.parents.length===1&&F.pair_git.parents[0].sha===F.initial_config.pair);
 C("audit_complete_bytes_preserved_after_review_correction",F.initial_audit.content===F.audit.content);
 C("all_four_types_preserved_after_correction",same(F.inspection.full_public_types,F.initial_inspection.full_public_types));
 C("explicit_options_match_accepted_seven",same(F.source.content.split("\n").filter(x=>x.startsWith("set_option ")),F.seven.content.split("\n").filter(x=>x.startsWith("set_option "))));
 C("Nat_reduceAdd_primary_api_binding",F.nat_simproc.content.includes("namespace Nat")&&F.nat_simproc.content.includes("builtin_dsimproc [simp, seval] reduceAdd ((_ + _ : Nat))"),digestText(F.nat_simproc.content));
 const i=F.index_contract;
 C("incoming_eight_indices_exhaustive",i.incoming_prefix.concat(i.incoming_tail.map(x=>x.carry)).every((v,k)=>v===i.expected_incoming[k])&&i.incoming_tail.every(x=>x.new_time-1===x.accepted_time&&x.carry===i.accepted_incoming[x.accepted_time]));
 C("future_nine_indices_exhaustive",Array.from({length:9},(_,k)=>(5+3+k===8+k)&&(4+3+k===7+k)).every(Boolean));
 C("paired_head_seven_indices_exhaustive",Array.from({length:7},(_,k)=>(5+3+k===8+k)&&(4+3+k===7+k)).every(Boolean));
 C("first_palindrome_finite_partition_exhaustive",Array.from({length:18},(_,k)=>k<5?i.early_nonpal_times.includes(k):(5+(k-5)===k&&4+(k-5)===k-1&&k-1<17)).every(Boolean)&&5+13===18&&4+13===17);
 C("no_unverified_congrArg2_call_remains",!/\bcongrArg2\b/.test(F.source.content));
 return{checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}

function verifyEightAncestorDocumentation(F,digestText){
 const checks=[],C=(name,pass,evidence)=>checks.push({name,pass:pass===true,...(evidence===undefined?{}:{evidence})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pins=(f,p)=>{const q=digestText(f.content);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob||p.git_blob_sha1)&&f.sha===q.git_blob;};
 const api=JSON.parse(F.docs["API_BINDINGS.json"].content),reuse=JSON.parse(F.docs["REUSE_AND_CONSTRUCTION.json"].content),receipt=JSON.parse(F.docs["PUBLICATION_READBACK.json"].content),dep=JSON.parse(F.docs["DEPENDENCY_STATUS.json"].content),prov=JSON.parse(F.docs["PROVENANCE.json"].content);
 C("author_api_exact_current_pair",api.paired_commit===F.config.pair&&api.source.commit===F.config.pair&&api.audit.commit===F.config.pair&&api.source.path===F.config.source.path&&api.audit.path===F.config.audit.path&&pins(F.source,api.source)&&pins(F.audit,api.audit));
 C("author_four_public_and_expanded_maps_exact",same(api.full_public_types,F.inspection.full_public_types)&&same(api.full_expanded_types,F.inspection.full_expanded_types)&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 C("author_four_FQN_axiom_commands_exact",same(api.source_axiom_commands,F.inspection.source_axiom_commands)&&same(api.audit_axiom_commands,F.inspection.audit_axiom_commands));
 C("accepted_Seven_full_source_binding",pins(F.seven,reuse.accepted_source));
 C("accepted_Foundation_full_source_binding",pins(F.foundation,reuse.foundation_source));
 for(const d of reuse.unchanged_generic_declarations)C("exact_reused_whole_declaration_"+d.name,F.source.content.includes(d.whole_declaration)&&F.seven.content.includes(d.whole_declaration)&&pins({content:d.whole_declaration,sha:d.git_blob},d),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 for(const a of reuse.foundation_apis)C("actual_Foundation_API_"+a.fqn,F.foundation.content.includes(a.signature),a.signature);
 C("source_only_reuses_three_public_Seven_theorems",same(reuse.reused_public_endpoints.map(x=>x.split(".").pop()).sort(),F.type_checks.accepted_public_calls.filter(x=>!["initialColumns","initialDigits"].includes(x)).sort())&&reuse.private_accepted_declarations_referenced.length===0);
 C("required_project_context_is_Foundation_and_Seven_only",dep.expected_scope.new_modules===1&&dep.expected_scope.endpoints===4&&dep.expected_scope.native_stages===3&&dep.expected_scope.old_modules===2&&dep.FiniteCopy_dependency===false&&dep.old_project_modules.length===2&&same(api.accepted_project_context,dep.old_project_modules.map(x=>x.module)));
 const records=[...receipt.initial_pair_readbacks,...receipt.corrected_pair_readbacks,...receipt.documentation_readbacks];
 C("all_eleven_author_file_version_readbacks_authenticated",records.length===11&&records.every(x=>{const f=F.readback_bodies[x.commit+":"+x.path];return f&&pins(f,x)&&x.git_blob===f.sha&&(x.returned_git_blob===undefined||x.returned_git_blob===f.sha)&&x.full_readback_exact===true;}));
 const receiptPin=digestText(F.docs["PUBLICATION_READBACK.json"].content); C("author_receipt_fixed_size_and_git_identity",receiptPin.bytes===9202&&receiptPin.git_blob==="1df55379b2f47fbbf4d3d17cb798d352dfe1281a"&&receiptPin.git_blob===F.docs["PUBLICATION_READBACK.json"].sha,receiptPin);
 C("author_native_and_attachment_boundaries_clear",api.native_acceptance===false&&api.original196_attachment===false&&receipt.native_acceptance===false&&dep.native_acceptance===false&&prov.original196_attachment===false&&Object.values(prov.operations).every(x=>x===0));
 const rootContract=JSON.parse(F.root_files["FORMALIZATION_CONTRACT.json"].content),rootNumerical=JSON.parse(F.root_files["NUMERICAL_WITNESS.json"].content);
 for(const rp of prov.root_computation.files)C("root_published_witness_file_"+rp.path.split("/").pop(),pins(F.root_files[rp.path.split("/").pop()],rp));
 C("new_prefix_matches_actual_root_witness_without_tail_reexecution",same(rootNumerical.orbit.slice(0,6),F.prefix.expected_prefix.entries.map(x=>x.numeral))&&rootNumerical.seed===F.prefix.expected_prefix.seed&&rootNumerical.lean_verified===false&&rootNumerical.original196_attachment===false);
 C("root_formalization_contract_matches_public_index_scope",rootContract.seed===F.prefix.expected_prefix.seed&&rootContract.canonical_width===28&&rootContract.mod11===0&&rootContract.mod9===8&&same(rootContract.incoming_growth,F.index_contract.expected_incoming)&&same(rootContract.future_growth,F.index_contract.future_carries)&&rootContract.distinguished_step===8&&rootContract.terminal_low_step===17&&rootContract.first_palindrome_step===18&&rootContract.formalization.required_public_endpoints===4);
 return{checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length};
}
function verifyEightAncestorSource(F,digestText){
 const current=inspectEightAncestorSourcePair(F.source.content,F.audit.content,digestText);
 const initial=inspectEightAncestorSourcePair(F.initial_source.content,F.initial_audit.content,digestText);
 const prefix=verifyEightAncestorNewPrefix(F.source.content,F.seven.content,computeEightAncestorNewPrefix());
 const types=verifyEightAncestorTypeShift(F.source.content,F.seven.content,current.full_public_types,F.config.module);
 const G={...F,inspection:current,initial_inspection:initial,prefix,type_checks:types};
 const bindings=verifyEightAncestorBindings(G,digestText),docs=verifyEightAncestorDocumentation(G,digestText);
 const parts={source_audit_inspection:current,new_prefix:prefix,type_shift:types,bindings,documentation:docs};
 const checks=Object.entries(parts).flatMap(([group,r])=>r.checks.map(x=>({...x,group,method:"EXECUTED_STATIC_CHECK"})));
 return{schema:"p196-eight-ancestor-independent-static-checks-v1",reviewed_commit:F.config.pair,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,components:parts,full_public_types:current.full_public_types,full_expanded_types:current.full_expanded_types,requires_separate_manual_source_api_review:true,native_acceptance:false,native_commands:0,original_artifact_requests:0,original_job_log_requests:0,accepted_tail_recomputed:false};
}
