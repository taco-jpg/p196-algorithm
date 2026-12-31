function checkRenewal(H,input){
 const {source,driver,api,expected,program,map,familyPeer,pins,sourceMap}=input;
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass});
 for(const [key,raw]of Object.entries({source,driver,program}))add("hash."+key,H.equal(H.textPin(raw),pins[key]));
 add("api.source",H.equal(api.subject.source,pins.source)&&api.subject.source_text===source);
 add("api.driver",H.equal(api.public_type_audit.source,pins.driver)&&api.public_type_audit.source_text===driver);
 add("api.expected",H.equal(api.expected_computational_output,pins.expected));
 add("source.only_parent_import",H.equal(api.subject.imports,["P196.OriginalArithmeticGuard.GrowingCollarFamily"]));
 add("source.literal_import",source.startsWith("import "+api.subject.imports[0]+"\n"));
 add("parent.full_hash",H.equal(H.textPin(api.parent.source_text),api.parent.source));
 add("parent.current",api.parent.source.git_blob==="8244736ee83a78ef0dc27c1e876f0809084cec4a");
 add("parent.peer",H.equal(familyPeer.source,api.parent.source)&&familyPeer.open_findings===0);
 add("parent.pending",api.parent.status==="GUARD9_PENDING"&&familyPeer.status==="CLOSED_SOURCE_REPAIR_UNCOMPILED");
 add("core.full_hash",H.equal(H.textPin(api.core.source_text),api.core.source));
 add("core.current",H.equal(api.core.source,sourceMap[api.core.module].source)&&api.core.source_text===sourceMap[api.core.module].source_text);
 add("core.actual_object",api.core.object.git_blob==="991117fb8acf87706cff0ff42e7723cde178c480");
 add("declarations.count",api.own_declarations.length===4);
 add("theorems.none",api.theorem_count===0&&!/^(?:private\s+)?theorem\b/m.test(source));
 add("audits.none",api.ordered_audits.length===0&&api.public_type_audit.audits.length===0&&!source.includes("#print axioms")&&!driver.includes("#print axioms"));
 add("eval.exact",api.computational_command==="#eval rows"&&(source.match(/^#eval /gm)||[]).length===1&&source.includes("\n#eval rows\n"));
 const names=["scan","caps","stocks","rows"];
 const types=["Agent107.FoldedTransducer.Word → Nat → Bool × Option Nat","List (Nat × Nat)","List Nat","List (Nat × Nat × Nat × Bool × Option Nat)"];
 for(const [i,d]of api.own_declarations.entries()){
  add("decl."+i+".name",d.qualified_name===api.subject.module+"."+names[i]&&d.kind==="def");
  add("decl."+i+".source",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add("decl."+i+".header_hash",H.equal(H.textPin(d.full_header),d.header_identity));
  add("decl."+i+".body_hash",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  add("decl."+i+".explicit_type",d.explicit_type===types[i]);
  add("decl."+i+".driver",driver.includes("example : "+types[i]+" := "+(i===0?"@":"")+names[i]));
 }
 add("driver.type_count",api.public_type_audit.public_type_count===4&&(driver.match(/^example /gm)||[]).length===4);
 add("driver.child_namespace",driver.includes("namespace "+api.subject.module+"\n"));
 add("driver.explicit_Word",driver.includes("Agent107.FoldedTransducer.Word → Nat"));
 add("scan.zero",source.includes("| 0 => (decide (Ready w), if decide (FiniteBad w) then some 0 else none)"));
 add("scan.stop_first_bad",source.includes("if decide (FiniteBad w) then (decide (Ready w), some 0)"));
 add("scan.exact_original_step",source.includes("let tail := scan (stepWord w) fuel"));
 add("scan.all_inspected_ready",source.includes("(decide (Ready w) && tail.1, tail.2.map (fun t => t + 1))"));
 add("source_word.literal",api.parent.source_text.includes("⟨(a + 9) :: (alternating (9 - a) a k ++ [9 - a, h]), none⟩"));
 add("scope.rows_exact_source",source.includes("scan (sourceWord ah.1 ah.2 k) 60"));
 const caps=[[6,5],[7,5],[8,5],[9,5],[8,7],[9,7],[9,8]],stocks=[0,1,2,3,4,5,8,16];
 add("caps.literal",source.includes("[(6,5),(7,5),(8,5),(9,5),(8,7),(9,7),(9,8)]"));
 add("stocks.literal",source.includes("[0,1,2,3,4,5,8,16]"));
 const expectedKeys=caps.flatMap(([a,h])=>stocks.map(k=>[a,h,k]));
 add("expected.count",expected.rows.length===56&&expected.scope.cases===56);
 add("expected.bound",expected.scope.further_transitions===60);
 add("expected.source",H.equal(expected.lean,pins.source));
 add("expected.program",H.equal(expected.program,pins.program));
 add("expected.not_compiled",expected.status==="JAVASCRIPT_ONLY_LEAN_NATIVE_PENDING");
 add("expected.no_unbounded",expected.unbounded_claim===false&&api.global_P196==="OPEN");
 for(const [i,r]of expected.rows.entries()){
  add("row."+i+".literal_input",H.equal([r.a,r.h,r.k],expectedKeys[i]));
  add("row."+i+".ready_annotation",r.ready===true);
  add("row."+i+".bounded_result",r.first_bad===null||(Number.isInteger(r.first_bad)&&r.first_bad>=0&&r.first_bad<=60));
 }
 add("expected.bad_count8",expected.rows.filter(r=>r.first_bad!==null).length===8);
 add("expected.nohit_count48",expected.rows.filter(r=>r.first_bad===null).length===48);
 add("expected.ready_summary",expected.all_inspected_ready===expected.rows.every(r=>r.ready===true));
 add("program.original_step",program.includes("const t=x+carry;d.push(t%10);carry=Math.floor(t/10);")&&program.includes("x+d[d.length-1-i]"));
 add("program.stops_on_bad",program.includes("if(firstBad!==null)break;w=originalStep(w);"));
 add("program.bound_inclusive",program.includes("for(let t=0;t<=bound;t++)"));
 for(const k of ["source","driver","api","program","expected"])
  add("map."+k,map.entries.some(e=>e.sha===pins[k].git_blob));
 add("scope.computational_only",api.status==="SOURCE_COMPLETE_UNCOMPILED_COMPUTATIONAL_ONLY"&&api.scope.includes("not a kernel theorem of safety")&&api.scope.includes("None is bounded no-hit only"));
 add("scope.no_author_source_execution",api.source_execution===false||api.source_execution===0);
 return {schema:"P196_RENEWAL_PROBE_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),source_or_provider_execution:0,trajectory_reexecution:0,expected_output_numbers:"Only existing row metadata and bounds were checked; no trajectory was recomputed."};
}