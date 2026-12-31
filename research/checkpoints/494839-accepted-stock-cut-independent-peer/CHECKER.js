// Pure immutable text/hash/schema review; no Lean, provider, controller, I/O, or certificate execution.

function checkStockCutSource(M,H){
 const out=[],test=(name,pass,detail)=>out.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const eq=(n,a,b)=>test(n,H.equal(a,b),{actual:a,expected:b}),norm=s=>s.replace(/\s+/g," ").trim();
 const pid=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,peq=(n,a,b)=>eq(n,pid(a),pid(b));
 const A=JSON.parse(M.api.raw),P=JSON.parse(M.provisional.raw),S=M.source.raw,D=M.driver.raw,mod=A.subject.module;
 for(const [name,w]of Object.entries(M)){if(w?.raw!==undefined&&w.pin){peq("input identity "+name,H.textPin(w.raw),w.pin);test("whole readback "+name,w.readback===true);}}
 eq("API full source",A.subject.source_text,S);eq("API full driver",A.driver.source_text,D);
 peq("API source",A.subject.source,M.source.pin);peq("API driver",A.driver.source,M.driver.pin);
 eq("source bytes",M.source.pin.bytes,10792);eq("driver bytes",M.driver.pin.bytes,5986);
 const imports=s=>[...s.matchAll(/^import[ \t]+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 eq("literal project imports",imports(S),A.subject.imports);eq("driver subject import",imports(D),[mod]);
 test("noncomputable driver",D.includes("\nnoncomputable section\n")&&A.driver.noncomputable===true);
 test("autoImplicit disabled",S.includes("set_option autoImplicit false")&&D.includes("set_option autoImplicit false"));
 test("async elaboration disabled",S.includes("set_option Elab.async false"));
 test("no source proof escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"")));
 test("no driver proof escape",!/\b(sorry|admit|native_decide|unsafe|implemented_by)\b/.test(D));
 const scan=[...S.matchAll(/^(private[ \t]+)?(def|theorem)[ \t]+([A-Za-z_][\w']*)/gm)];
 eq("complete named declaration order",scan.map(x=>x[3]),A.own_declarations.map(d=>d.name));eq("14 declarations",scan.length,14);
 const parse=(h,prefix)=>{const r=h.slice(prefix.length).trim();let dep=0,at=-1;for(let j=0;j<r.length;j++){if("({[".includes(r[j]))dep++;else if(")}]".includes(r[j]))dep--;else if(r[j]===":"&&dep===0){at=j;break;}}return at<0?null:{binders:r.slice(0,at).trim(),result:r.slice(at+1).trim()};};
 const argumentsOf=b=>{const args=[];let j=0;while(j<b.length){while(j<b.length&&/\s/.test(b[j]))j++;if(j===b.length)break;const start=j,stack=[b[j++]];while(j<b.length&&stack.length){const c=b[j];if("({[".includes(c))stack.push(c);else if(")}]".includes(c))stack.pop();j++;}if(b[start]==="("){const g=b.slice(start+1,j-1);args.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));}}return args;};
 for(let i=0;i<A.own_declarations.length;i++){const d=A.own_declarations[i],p=(d.visibility==="private"?"private ":"")+d.kind+" "+d.name,t=parse(d.full_header,p);
  eq(d.name+" source offset",d.source_start_utf16,scan[i].index);
  eq(d.name+" full source slice",S.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  test(d.name+" header prefix",d.full_declaration.startsWith(d.full_header));
  peq(d.name+" header hash",H.textPin(d.full_header),d.header_identity);peq(d.name+" whole declaration hash",H.textPin(d.full_declaration),d.declaration_identity);
  peq(d.name+" source pin",d.source,M.source.pin);eq(d.name+" full name",d.qualified_name,mod+"."+d.name);
  eq(d.name+" binders",t?.binders,d.binders);eq(d.name+" result",t?.result,d.return_type);
  eq(d.name+" full quantified type",d.full_type,"∀ "+d.binders+",\n  "+d.return_type);
  eq(d.name+" explicit arguments",argumentsOf(d.binders),d.explicit_arguments);
 }
 const pub=A.own_declarations.filter(d=>d.visibility==="public");
 eq("complete public type rows",A.public_types,pub);eq("11 public types",pub.length,11);eq("3 private helpers",A.own_declarations.length-pub.length,3);
 const examples=[...D.matchAll(/^example\b([\s\S]*?)(?=^example\b|^#print axioms|\nend\b)/gm)].map(m=>m[0].trim());
 eq("11 imported examples",examples.length,11);eq("driver numeric public count",A.driver.public_types,11);
 for(let i=0;i<pub.length;i++){const d=pub[i],e=examples[i],sep=e.indexOf(":= by");test(d.name+" explicit example delimiter",sep>=0);eq(d.name+" imported full type",norm(e.slice(0,sep)),norm("example "+d.binders+" : "+d.return_type));eq(d.name+" exact imported application",norm(e.slice(sep+5)),norm("exact "+d.qualified_name+" "+d.explicit_arguments.join(" ")));}
 const audits=s=>[...s.matchAll(/^#print axioms[ \t]+([^\r\n]+)/gm)].map(m=>m[1].trim());
 eq("source ordered full audits",audits(S).map(n=>mod+"."+n),A.ordered_audits);eq("driver ordered full audits",audits(D),A.ordered_audits);eq("driver API audits",A.driver.ordered_audits,A.ordered_audits);eq("8 audits",A.ordered_audits.length,8);
 peq("provisional exact source",P.source,A.subject.source);peq("provisional exact driver",P.driver,A.driver.source);
 eq("provisional complete declarations",P.own_declarations,A.own_declarations);eq("provisional complete public types",P.public_contracts,A.public_types);eq("provisional exact audits",P.ordered_audits,A.ordered_audits);
 const by=Object.fromEntries(A.own_declarations.map(d=>[d.name,d]));
 test("literal SAME-DFA supplied loop",by.CutLoop.full_declaration.includes("M.run (M.run M.start (inputWindow q 0 cut)) (List.replicate n digit)")&&by.CutLoop.full_declaration.includes("M.run M.start (inputWindow q 0 cut)"));
 test("actual-repeat exact input interval",by.cut_loop_of_actual_repeat.binders.includes("q (cut + j) = digit")&&by.cut_loop_of_actual_repeat.binders.includes("M.run M.start (inputWindow q 0 (cut + n))"));
 test("eighteen has both original anchors",by.actual_eighteen_accepted_cut.binders.includes("(hfirst : q i = 18) (hsecond : q (i + 1) = 18)")&&by.actual_eighteen_accepted_cut.binders.includes("hi : i + 1 < L / 2"));
 test("eighteen positive repeat reserve",by.actual_eighteen_repeated_cut.binders.includes("(hn : 0 < n)")&&by.actual_eighteen_repeated_cut.binders.includes("(hreserve : i + 1 + n ≤ L / 2)"));
 test("nine permits zero repeat",!by.actual_nine_repeated_cut.binders.includes("0 < n")&&by.actual_nine_repeated_cut.binders.includes("(hreserve : i + 1 + n ≤ L / 2)"));
 test("output exact terminal data",by.cutOutput.full_declaration.includes("(terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList")&&by.cutOutput.full_declaration.includes("(terminalCenter (actualState L q (L / 2)) (inputCenter L q))"));
 test("nine original two carry projections",by.actual_nine_accepted_cut.return_type.includes("nineDigit (actualState L q i).low")&&by.actual_nine_accepted_cut.return_type.includes("(actualState L q i).high"));
 eq("zero literal original word",by.cutInput_zero.return_type,"cutInput digit L q cut 0 = foldPrefix L q");
 test("common suffix exact loop orientation",by.cutInput_accepted.full_declaration.includes("common_suffix_distinguishes M")&&by.cutInput_accepted.full_declaration.includes("exact Eq.symm hloop"));
 test("public types do not assert repeat existence",!pub.some(d=>/∃.*CutLoop/.test(d.return_type)));
 eq("official SDK version",M.sdk_list.ref,"v4.19.0");
 test("official replicate element theorem",M.sdk_list.raw.includes("theorem getElem_replicate {a : α} {n : Nat} {i : Nat} (h : i < (replicate n a).length) :\n    (replicate n a)[i] = a :="));
 eq("completion source amendments",A.source_changes_during_packet_completion,0);
 for(const [kind,n]of Object.entries(A.execution))eq("author no execution "+kind,n,0);
 return out;
}

function checkStockCutClosure(M,H){
 const out=[],test=(name,pass,detail)=>out.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const eq=(n,a,b)=>test(n,H.equal(a,b),{actual:a,expected:b}),pid=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,peq=(n,a,b)=>eq(n,pid(a),pid(b)),J=k=>JSON.parse(M[k].raw);
 const A=J("api"),C=J("closure"),U=J("authority"),D=J("contracts"),cache=J("guard16_cache"),adopt=J("guard16_adoption");
 const by=Object.fromEntries(C.nodes.map(n=>[n.module,n])),mod=A.subject.module;
 eq("closure full order",C.order,C.nodes.map(n=>n.module));eq("18 whole source modules",C.nodes.length,18);eq("unique module order",new Set(C.order).size,18);eq("no missing imports",C.missing,[]);
 const imports=s=>[...s.matchAll(/^import[ \t]+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/)),edges=[];
 for(const n of C.nodes){
  peq(n.module+" whole source hash",H.textPin(n.source_text),n.source);eq(n.module+" literal imports",imports(n.source_text),n.imports);
  for(const target of n.imports){const kind=target.startsWith("P196.")?"project":"sdk";edges.push({from:n.module,to:target,kind});if(kind==="project")test(n.module+" earlier supplier "+target,C.order.indexOf(target)>=0&&C.order.indexOf(target)<C.order.indexOf(n.module));}
  if(n.status==="ACTUAL_QUALIFIED_PROVIDER"){
   const p=U.providers.find(p=>p.module===n.module),row=cache.restored_rows.find(r=>r.module===n.module)||adopt.accepted.find(r=>r.module===n.module);
   test(n.module+" actual authority row",!!row&&!!p);peq(n.module+" authority source",p?.source,n.source);peq(n.module+" authority object",p?.object,n.object);
   peq(n.module+" exact row source",row?.source,n.source);peq(n.module+" exact row object",row?.object,n.object);
   eq(n.module+" complete retained authority",n.authority.row,row);peq(n.module+" authority locator",p?.authority_locator,n.authority.pin);eq(n.module+" authority kind",p?.authority_kind,n.authority.kind);
  }else test(n.module+" no historical admitted object",n.object===null);
 }
 eq("all literal edges",C.edges,edges);eq("21 project edges",edges.filter(x=>x.kind==="project").length,21);eq("one SDK edge",edges.filter(x=>x.kind==="sdk").length,1);
 eq("16 historical actual suppliers",U.providers.length,16);eq("16 actual closure nodes",C.nodes.filter(n=>n.status==="ACTUAL_QUALIFIED_PROVIDER").length,16);
 eq("subject whole closure source",by[mod].source_text,M.source.raw);peq("subject closure pin",by[mod].source,M.source.pin);
 eq("25 exact direct contracts",D.length,25);eq("all defining contracts embedded",A.direct_defining_contracts,D);
 const split=(h,prefix)=>{const r=h.slice(prefix.length).trim();let dep=0;for(let j=0;j<r.length;j++){if("({[".includes(r[j]))dep++;else if(")}]".includes(r[j]))dep--;else if(r[j]===":"&&dep===0)return{binders:r.slice(0,j).trim(),result:r.slice(j+1).trim()};}return null;};
 for(const d of D){const n=by[d.module];test(d.qualified_name+" supplier present",!!n);
  peq(d.qualified_name+" exact supplier source",d.source,n.source);
  eq(d.qualified_name+" complete defining source extent",n.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  test(d.qualified_name+" entire header prefix",d.full_declaration.startsWith(d.full_header));
  peq(d.qualified_name+" exact header hash",H.textPin(d.full_header),d.header_identity);peq(d.qualified_name+" exact body extent hash",H.textPin(d.full_declaration),d.declaration_identity);
  eq(d.qualified_name+" public contract",d.visibility,"public");peq(d.qualified_name+" object identity",d.provider_object,n.object);
  eq(d.qualified_name+" historical provider status",d.provider_authority.status,n.status);
  if(n.object)peq(d.qualified_name+" exact supplier authority locator",d.provider_authority.authority,n.authority.pin);
  if(d.kind!=="structure"){const p=split(d.full_header,d.kind+" "+d.name);eq(d.qualified_name+" full binders",p?.binders,d.binders);eq(d.qualified_name+" full result",p?.result,d.return_type);eq(d.qualified_name+" quantified full type",d.full_type,"∀ "+d.binders+",\n  "+d.return_type);}
 }
 peq("API closure pin",A.complete_source_closure,M.closure.pin);peq("API authority pin",A.current_authority,M.authority.pin);
 peq("authority subject pin",U.source,M.source.pin);peq("authority driver pin",U.driver,M.driver.pin);peq("canonical prior cache",U.guard16_cache,M.guard16_cache.pin);peq("canonical prior adoption",U.guard16_adoption,M.guard16_adoption.pin);
 return out;
}

function checkStockCutCustody(M,H){
 const out=[],test=(name,pass,detail)=>out.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const eq=(n,a,b)=>test(n,H.equal(a,b),{actual:a,expected:b}),pid=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,peq=(n,a,b)=>eq(n,pid(a),pid(b)),J=k=>JSON.parse(M[k].raw);
 const A=J("api"),C=J("closure"),U=J("authority"),adopt=J("guard16_adoption"),sel=J("guard17_selection"),mod=A.subject.module;
 const old=adopt.accepted.find(r=>r.module.endsWith(".OriginalEighteenInterior"));
 eq("Original18 complete actual admission",U.original18_exact_admission,old);
 const receipt=J("original18_receipt"),qualified=J("original18_qualified"),types=J("original18_types");
 eq("Original18 actual source PASS",receipt.status,"PASS");eq("Original18 source exit",receipt.exit_code,0);peq("Original18 exact source receipt",receipt.source,old.source);peq("Original18 exact object",receipt.candidate_object,old.object);eq("Original18 source audits",receipt.printed_axioms,old.source_audits);
 eq("Original18 qualification PASS",qualified.status,"PASS");eq("Original18 usable object",qualified.usable_fresh_object,true);eq("Original18 original receipt retained",qualified.original,receipt);eq("Original18 imported receipt retained",qualified.imported_type_audit,types);
 eq("Original18 types PASS",types.status,"PASS");eq("Original18 types exit",types.exit_code,0);eq("Original18 six public types",types.public_type_count,6);eq("Original18 type audits",types.printed_axioms,old.public_types.audits);peq("Original18 type driver",types.source,old.public_types.source);
 eq("Original18 no proof replay",types.original_subject_proof_recompilations,0);eq("Original18 no provider replay",types.accepted_provider_source_invocations,0);
 const nine=U.nine_current,nn=C.nodes.find(n=>n.module===nine.module),na=J("nine_api"),np=J("nine_peer");
 peq("Nine source same as closure",nine.source,nn.source);peq("Nine author API binding",nine.author_api,M.nine_api.pin);peq("Nine source peer binding",nine.independent_peer,M.nine_peer.pin);
 peq("Nine author exact source",na.subject.source,nine.source);peq("Nine peer exact source",np.source,nine.source);eq("Nine source gate closed",np.status,"CLOSED_NO_SOURCE_OR_API_AMENDMENT");
 eq("historical Nine outcome label retained",U.nine_status,"SELECTED_GUARD17_OUTCOME_UNKNOWN");eq("historical Nine object remains null",nn.object,null);
 eq("own historical source-only label retained",U.own_status,"SOURCE_ONLY_OUTSIDE_GUARD17_DISTINCT_PEER_PENDING");
 const selected=sel.build_order.filter(x=>x.module===nine.module);eq("Nine selected once",selected.length,1);peq("Nine selected exact source",selected[0]?.source,nine.source);peq("Nine selected exact driver",selected[0]?.public_type_audit.source,nine.driver);
 test("own source remains outside Guard17",sel.build_order.every(x=>x.module!==mod));peq("Guard17 exact interface",U.current_guard17_interface,M.guard17_interface.pin);peq("Guard17 exact frozen authority",U.fixed_guard17_frozen_authority,M.guard17_frozen_authority.pin);
 const current=J("guard17_adoption"),review=J("guard17_review"),inventory=J("guard17_inventory"),now=current.accepted.find(x=>x.module===nine.module);
 test("current Root adoption includes Nine",!!now);peq("current Nine source unchanged",now?.source,nine.source);
 eq("current Nine actual PASS status",now?.status,"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
 peq("current adoption Root review",current.root_review,M.guard17_review.pin);peq("current adoption original inventory",current.inventory,M.guard17_inventory.pin);
 eq("Root review no findings",review.findings.length,0);
 eq("original Guard17 run",now.original_run.run_id,53006821258);eq("original Guard17 job",now.original_run.job_id,164126485213);eq("original Guard17 attempt",now.original_run.attempt,1);
 eq("inventory same run",inventory.run_id,now.original_run.run_id);eq("inventory same job",inventory.job_id,now.original_run.job_id);eq("inventory same head",inventory.head,now.original_run.head);
 const nr=J("nine_actual_receipt"),nq=J("nine_actual_qualified"),nt=J("nine_actual_types");
 eq("Nine original source receipt PASS",nr.status,"PASS");eq("Nine source exit zero",nr.exit_code,0);peq("Nine original source identity",nr.source,nine.source);peq("Nine original qualified object",nr.candidate_object,now.object);eq("Nine full source audits",nr.printed_axioms,now.source_audits);
 eq("Nine original qualified PASS",nq.status,"PASS");eq("Nine original object usable",nq.usable_fresh_object,true);eq("Nine full original source receipt",nq.original,nr);eq("Nine full imported receipt",nq.imported_type_audit,nt);
 eq("Nine original imported PASS",nt.status,"PASS");eq("Nine imported exit zero",nt.exit_code,0);eq("Nine original eleven types",nt.public_type_count,11);peq("Nine original driver identity",nt.source,nine.driver);eq("Nine original eight audits",nt.printed_axioms,now.public_types.audits);
 eq("Nine original no proof replay",nt.original_subject_proof_recompilations,0);eq("Nine original no provider replay",nt.accepted_provider_source_invocations,0);
 test("Nine allowed-only source axioms",nr.printed_axioms.every(x=>x.axioms.every(y=>["propext","Quot.sound","Classical.choice"].includes(y))));
 test("Nine allowed-only type axioms",nt.printed_axioms.every(x=>x.axioms.every(y=>["propext","Quot.sound","Classical.choice"].includes(y))));
 const evidence=Object.entries(now.member_pins).filter(([key])=>key!=="object").map(([key,p])=>({path:now.original_members[key],pin:p})).concat(now.public_types.original_members.filter(x=>!x.path.endsWith(".olean")));
 for(const e of evidence){const w=M.nine_actual_texts[e.pin.git_blob];test("Nine actual whole text "+e.path,!!w&&w.readback);if(w)peq("Nine actual text identity "+e.path,H.textPin(w.raw),e.pin);const row=inventory.files.find(x=>x.path===e.path);test("Nine inventory member present "+e.path,!!row);if(row)peq("Nine exact inventory member "+e.path,row.pin,e.pin);}
 test("new adoption never claims own source pass",current.accepted.every(x=>x.module!==mod));
 return out;
}

function checkStockCutInverseDelivery(M,H){
 const out=[],test=(name,pass,detail)=>out.push({name,pass:!!pass,...(!pass?{detail}: {})});
 const eq=(n,a,b)=>test(n,H.equal(a,b),{actual:a,expected:b}),pid=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,peq=(n,a,b)=>eq(n,pid(a),pid(b)),J=k=>JSON.parse(M[k].raw);
 const A=J("api"),inv=J("history_inverse"),add=J("addition_inverse"),map=J("map"),index=J("index"),S=M.source.raw;
 eq("four sequential source-history operations",inv.operations.length,4);peq("before source hash",H.textPin(inv.before.text),inv.before.pin);peq("after source hash",H.textPin(inv.after.text),inv.after.pin);eq("inverse after is exact current source",inv.after.text,S);
 let f=inv.before.text;for(let i=0;i<inv.operations.length;i++){const o=inv.operations[i];eq("forward exact region "+i,f.slice(o.before_start_utf16,o.before_start_utf16+o.before.length),o.before);f=f.slice(0,o.before_start_utf16)+o.after+f.slice(o.before_start_utf16+o.before.length);}eq("whole source forward inverse",f,S);
 let r=S;for(let i=inv.operations.length-1;i>=0;i--){const o=inv.operations[i];eq("reverse exact region "+i,r.slice(o.after_start_utf16,o.after_start_utf16+o.after.length),o.after);r=r.slice(0,o.after_start_utf16)+o.before+r.slice(o.after_start_utf16+o.after.length);}eq("whole source reverse inverse",r,inv.before.text);
 const oldNames=[...inv.before.text.matchAll(/^(?:private[ \t]+)?(?:def|theorem)[ \t]+([A-Za-z_][\w']*)/gm)].map(x=>x[1]);eq("ten historical declarations",oldNames.length,10);
 for(const n of oldNames){const d=A.own_declarations.find(d=>d.name===n);test("literal previous declaration "+n,!!d&&inv.before.text.includes(d.full_declaration));}
 const audits=s=>[...s.matchAll(/^#print axioms[ \t]+([^\r\n]+)/gm)].map(x=>x[1].trim()),oldAudits=audits(inv.before.text);
 eq("five historical audits",oldAudits.length,5);eq("historical audit relative order",audits(S).filter(x=>oldAudits.includes(x)),oldAudits);
 eq("two-file addition inverse",add.operations.length,2);
 for(let i=0;i<2;i++){const o=add.operations[i],w=i===0?M.source:M.driver,path=i===0?"P196/OriginalArithmeticGuard/AcceptedStockCut.lean":"P196/OriginalArithmeticGuard/AcceptedStockCutTypes.lean";
 eq("addition kind "+i,o.kind,"add_exact_file_if_absent");eq("addition absent old file "+i,o.before,null);eq("addition path "+i,o.path,path);eq("addition complete text "+i,o.after.utf8,w.raw);peq("addition exact identity "+i,o.after.identity,w.pin);eq("addition exact reverse "+i,o.inverse,"delete_only_if_exact_after_identity");}
 eq("parent sources unchanged",add.parent_sources_unchanged,true);peq("source history link",add.source_history_inverse,M.history_inverse.pin);
 const roles={source:"source",driver:"driver",api:"api",whole_source_closure:"closure",direct_contracts:"contracts",current_authority:"authority",provisional_full_types:"provisional",source_history_inverse:"history_inverse",new_module_addition_inverse:"addition_inverse"};
 for(const [key,role]of Object.entries(roles))peq("INDEX binding "+key,index[key],M[role].pin);
 eq("15 exact author paths",map.entries.length,15);eq("15 unique author paths",new Set(map.entries.map(x=>x.path)).size,15);test("no activation in author map",map.includes_activation===false&&map.entries.every(x=>!x.path.endsWith("ACTIVATE.json")));
 for(const e of map.entries){const w=M.map_readbacks[e.sha];test("whole author readback "+e.path,!!w&&w.readback===true);if(w){peq("author identity "+e.path,w.pin,{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});peq("author exact bytes "+e.path,H.textPin(w.raw),w.pin);}}
 peq("map API linkage",map.api,M.api.pin);peq("map INDEX linkage",map.index,M.index.pin);peq("map HANDOFF linkage",map.handoff,M.handoff.pin);
 return out;
}

function reviewAcceptedStockCut(M,H) { const sections = {source:checkStockCutSource(M,H),closure:checkStockCutClosure(M,H),custody:checkStockCutCustody(M,H),inverse_delivery:checkStockCutInverseDelivery(M,H)}; const checks=Object.values(sections).flat(); return {sections,comparisons:checks.length,findings:checks.filter(c=>!c.pass)}; }
