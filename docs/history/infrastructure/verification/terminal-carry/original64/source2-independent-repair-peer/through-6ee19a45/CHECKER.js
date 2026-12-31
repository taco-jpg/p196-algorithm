function checkRootSource2Repair(input,H,ledger){
 const cs=[];const ck=(name,ok,detail=null)=>cs.push({name,ok:!!ok,...(detail===null?{}:{detail})});
 const O=input.original,N=input.fresh,V=input.author_inverse.document,E=input.evidence;
 const ls=(s,p)=>s.split("\n").filter(x=>x.startsWith(p));
 const compactPin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 ck("original_full_pin",H.equal(H.textPin(O.full_source),O.pin));
 ck("fresh_full_pin",H.equal(H.textPin(N.full_source),N.pin));
 ck("source_identity_is_fresh",O.pin.git_blob!==N.pin.git_blob);
 ck("inverse_original_bytes",V.original===O.full_source&&H.equal(V.original_pin,O.pin));
 ck("inverse_fresh_bytes",V.fresh===N.full_source);
 const names=["middle_eighth52","eighth52_two_eleven","ninth52_seven_sixteen"];
 ck("only_three_named_repair_bodies",H.equal(Object.keys(V.before).sort(),[...names].sort())&&H.equal(Object.keys(V.after).sort(),[...names].sort()));
 let current=O.full_source;
 for(const name of names){
  const b=V.before[name],a=V.after[name],at=current.indexOf(b);
  ck(name+".before_body_unique",at>=0&&current.indexOf(b,at+1)<0);
  current=current.replace(b,a);
  ck(name+".statement_literal_exact",b.slice(0,b.indexOf(":= by"))===a.slice(0,a.indexOf(":= by")));
 }
 ck("whole_forward_equals_fresh",current===N.full_source);
 for(const name of [...names].reverse()){
  const a=V.after[name],b=V.before[name],at=current.indexOf(a);
  ck(name+".after_body_unique",at>=0&&current.indexOf(a,at+1)<0);
  current=current.replace(a,b);
 }
 ck("whole_reverse_equals_original",current===O.full_source);
 const block=/^( +)have quotient_cases : [^\n]+ := by omega\n\1have residue_cases : [^\n]+ := by omega\n\1rcases quotient_cases with hq \| hq <;>\n\1  rcases residue_cases with hr \| hr <;> omega/gm;
 const blocks=[...N.full_source.matchAll(block)];
 ck("exactly_five_explicit_case_blocks",blocks.length===5);
 const terminalRestore=N.full_source.replace(block,(_,indent)=>indent+"omega");
 ck("only_five_terminal_omega_blocks_changed",terminalRestore===O.full_source);
 const expectedPairs=[
 ["(y+h)/10","y/10"],
 ["(y+h)/10","(y+1)/10"],
 ["(y+h)/10","y/10"],
 ["(z+h)/10","z/10"],
 ["(z+h)/10","(z+1)/10"]
 ];
 blocks.forEach((m,i)=>{
  ck("block"+i+".exact_input_quotient",m[0].includes(`quotient_cases : ${expectedPairs[i][0]}=0 ∨ ${expectedPairs[i][0]}=1`));
  ck("block"+i+".exact_residue_quotient",m[0].includes(`residue_cases : ${expectedPairs[i][1]}=0 ∨ ${expectedPairs[i][1]}=1`));
  ck("block"+i+".independent_cross_product_cases",m[0].includes("rcases quotient_cases with hq | hq <;>\n"+m[1]+"  rcases residue_cases with hr | hr <;> omega"));
 });
 ck("declaration_count24",O.declarations.length===24&&N.declarations.length===24);
 ck("declaration_names_order_exact",H.equal(O.declarations.map(x=>x.name),N.declarations.map(x=>x.name)));
 let preserved=0;
 for(let i=0;i<O.declarations.length;i++){
  const b=O.declarations[i],a=N.declarations[i],name=b.name;
  ck(name+".kind_visibility_exact",b.kind===a.kind&&b.visibility===a.visibility);
  ck(name+".header_literal_exact",b.full_type===a.full_type);
  ck(name+".before_at_offset",O.full_source.slice(b.start,b.start+b.full_declaration.length)===b.full_declaration);
  ck(name+".after_at_offset",N.full_source.slice(a.start,a.start+a.full_declaration.length)===a.full_declaration);
  ck(name+".before_declaration_pin",H.equal(H.textPin(b.full_declaration),b.identity));
  ck(name+".after_declaration_pin",H.equal(H.textPin(a.full_declaration),a.identity));
  if(!names.includes(name)){ck(name+".unaffected_whole_body_exact",b.full_declaration===a.full_declaration);if(b.full_declaration===a.full_declaration)preserved++;}
 }
 ck("21_unaffected_declarations",preserved===21);
 ck("imports_exact",H.equal(ls(O.full_source,"import "),ls(N.full_source,"import ")));
 ck("options_exact",H.equal(ls(O.full_source,"set_option "),ls(N.full_source,"set_option ")));
 ck("audits11_exact",ls(N.full_source,"#print axioms ").length===11&&H.equal(ls(O.full_source,"#print axioms "),ls(N.full_source,"#print axioms ")));
 ck("no_added_holes",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(N.full_source));
 ck("no_added_execution",!/^#(?:eval|reduce|guard_msgs)/m.test(N.full_source));
 const er=E.stdout.raw.split("\n").filter(x=>x.includes(": error:"));
 const loc=er.map(x=>Number(x.match(/\.lean:(\d+):/)?.[1]));
 ck("five_measured_omega_locations",H.equal(loc,[54,58,117,134,138])&&er.every(x=>x.includes("omega could not prove")));
 for(const line of loc)ck("original_measured_line"+line,O.full_source.split("\n")[line-1].trim()==="omega");
 ck("stdout_pin",H.equal(H.textPin(E.stdout.raw),E.stdout.pin)&&H.equal(E.stdout.pin,V.measured_stdout));
 ck("receipt_raw_pin",H.equal(H.textPin(E.receipt.raw),E.receipt.pin));
 ck("receipt_source",H.equal(E.receipt.data.source,O.pin));
 ck("receipt_rejected_exit1_once",E.receipt.data.status==="REJECTED"&&E.receipt.data.exit_code===1&&E.receipt.data.original_invocations===1);
 ck("receipt_no_provider_entry",E.receipt.data.accepted_provider_invocations===0);
 ck("receipt_stdout_hash",E.receipt.data.stdout.bytes===E.stdout.pin.bytes&&E.receipt.data.stdout.sha256===E.stdout.pin.sha256);
 ck("receipt_empty_stderr",E.receipt.data.stderr.bytes===0&&E.receipt.data.stderr.sha256===H.textPin("").sha256);
 ck("consumed_raw_pin",H.equal(H.textPin(E.consumed.raw),E.consumed.pin));
 ck("consumed_before_entry",E.consumed.data.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&E.consumed.data.reentry_allowed===false);
 ck("consumed_original_source",H.equal(E.consumed.data.target.source,O.pin)&&E.consumed.data.target.index===2);
 ck("consumed_imports",H.equal(E.consumed.data.target.imports,ls(N.full_source,"import ").map(x=>x.slice(7))));
 ck("consumed_audits",H.equal(E.consumed.data.target.literal_ordered_audits,ls(N.full_source,"#print axioms ")));
 const evidencePins={"SOURCE.lean.txt":O.pin,"RECEIPT.json":E.receipt.pin,"SOURCE_CONSUMED.json":E.consumed.pin,"STDOUT.txt":E.stdout.pin,"STDERR.txt":H.textPin("")};
 for(const [suffix,p] of Object.entries(evidencePins)){
  const m=E.manifest_members.find(x=>x.name==="source_2/"+suffix);
  ck("manifest."+suffix,!!m&&H.equal(compactPin(m),p)&&m.is_directory===false);
 }
 for(const s of input.direct_suppliers){
  const r=s.current_registry_row;
  ck(r.module+".current_source_exact",H.equal(r.source,s.pin)&&H.equal(H.textPin(s.raw),s.pin));
  ck(r.module+".historical_source_exact",H.equal(r.source,s.registry_row.source));
  ck(r.module+".current_accepted_object_exact",H.equal(r.object,s.registry_row.object));
  ck(r.module+".direct_import_selected",ls(N.full_source,"import ").includes("import "+r.module));
 }
 ck("exact_reflected_definition",input.reflected_contract.full_declaration==="def reflected (prev cur lo hi : Nat) : Nat :=\n  (cur+lo)%10+(prev+(cur+hi)/10)%10");
 ck("reflected_bound_to_accepted_direct_supplier",input.direct_suppliers.some(x=>H.equal(x.pin,input.reflected_contract.source)&&x.raw.includes(input.reflected_contract.full_declaration)));
 ck("canonical1084_registry_pin",input.current_canonical.registry.git_blob==="414000fb6dcdfb42574df660ee0f4e567b5fe41f");
 ck("canonical773_count",ledger.count===773&&ledger.consumed_source_ids.length===773);
 ck("failed_original_consumed",ledger.consumed_source_ids.includes(O.pin.git_blob));
 ck("fresh_source_not_consumed",!ledger.consumed_source_ids.includes(N.pin.git_blob));
 ck("no_invocation",Object.values(input.execution).every(x=>x===false));
 return {schema:"P196_NATIVE64_SOURCE2_INDEPENDENT_STATIC_CHECKS_V1",checks:cs,counts:{comparisons:cs.length,findings:cs.filter(x=>!x.ok).length,declarations:24,unchanged_headers:24,unchanged_whole_declarations:preserved,changed_theorems:3,changed_terminal_blocks:blocks.length,audits:11},scope:"Static text, identity, declaration, exact original evidence and accepted direct definition binding only. No source/certificate/provider execution."};
}
