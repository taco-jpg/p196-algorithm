function validateFactoredRepair2(F,input,H){
 let count=0;const groups=[];let start=0;const need=(v,m)=>{if(++count>20000)throw Error("Metadata bound");if(!v)throw Error(m);},eq=(a,b,m)=>need(JSON.stringify(a)===JSON.stringify(b),m),json=p=>JSON.parse(F[p]);
 function group(name){groups.push({name,checks:count-start,status:"PASS"});start=count;}
 const sourcePath="lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileFactoredNumericCorrespondence.lean.txt",
 oldRoot="history/previous_resource_repair_source/",s=F[sourcePath],old=F[oldRoot+sourcePath],
 request=json("review_request.json"),manifest=json("source_manifest.json"),priorManifest=json(oldRoot+"source_manifest.json"),
 deriv=json("source_derivation.json"),inventory=json("dependency_inventory.json"),oldInventory=json(oldRoot+"dependency_inventory.json"),
 endpoint=json("endpoint_plan.json"),priorEndpoint=json(oldRoot+"endpoint_plan.json"),progress=json("declaration_progress_contract.json"),
 assessment=json("resource_assessment.json"),oldReview=json("reference/previous_resource_repair_review.json"),receipt=json("reference/current_compile_receipt.json");
 need(input.subject_commit==="fe5e1cc403ff9be66eab83b5e9c81eb3c647241f"&&input.tree.sha==="e9fc7c551bd6cffcf9104cfa67f99afaae0c289f"&&!input.tree.truncated,"Exact immutable scoped tree");
 const remote=input.tree.tree.filter(r=>r.type==="blob");need(remote.length===108&&manifest.files.length===107&&manifest.total_packet_files===108,"Exact 108 source files");
 for(const r of manifest.files){const entry=remote.find(x=>x.path===r.path);need(!!entry,"Manifest path");need(entry.sha===r.git_blob&&entry.size===r.bytes,"Manifest remote identity "+r.path);need(/^[a-f0-9]{64}$/.test(r.sha256),"Manifest content digest");}
 need(new Set(manifest.files.map(r=>r.path)).size===107,"Unique source paths");
 for(const row of input.raw_files){need(typeof F[row.path]==="string","Raw source fixture "+row.path);const h=H(F[row.path]);need(h.sha256===row.sha256&&h.bytes===row.bytes,"Actual raw identity "+row.path);const tree=remote.find(r=>r.path===row.path);need(tree&&tree.sha===row.git_blob&&tree.size===row.bytes,"Raw/tree equality "+row.path);}
 const priorFiles=[...priorManifest.files,{path:"source_manifest.json",git_blob:input.raw_files.find(r=>r.path===oldRoot+"source_manifest.json").git_blob,bytes:H(F[oldRoot+"source_manifest.json"]).bytes}];
 need(priorFiles.length===71,"All prior source files retained");
 for(const row of priorFiles){const r=remote.find(x=>x.path===oldRoot+row.path);need(r&&r.sha===row.git_blob&&r.size===row.bytes,"Preserved prior source "+row.path);}
 need(request.source.sha256===H(s).sha256&&request.source.bytes===22414&&request.previous_source.sha256===H(old).sha256&&request.previous_source.bytes===19315,"Exact old/new Lean source");
 need(oldReview.status===request.required_status&&oldReview.source_sha256===H(old).sha256&&H(F["reference/previous_resource_repair_review.json"]).sha256===request.previous_source_review.sha256,"Adopt exact prior independent source/API review");
 group("immutable current and complete historical source identities");
 let text=old,replacements=0;const steps=[];
 for(const e of deriv.operations){need(e.before.length>0&&e.replacements<=4096,"Bounded nonempty inverse input");const positions=[];for(let pos=text.indexOf(e.before);pos>=0;pos=text.indexOf(e.before,pos+e.before.length)){positions.push(pos);need(positions.length<=4096,"Finite occurrence bound");}
  eq(positions,e.offsets_before,"Exact original literal offsets");need(positions.length===e.replacements,"Exact occurrence count");const outputPositions=positions.map((p,i)=>p+i*(e.after.length-e.before.length));steps.push({before:e.before,after:e.after,outputPositions});text=text.split(e.before).join(e.after);replacements+=positions.length;}
 eq(text,s,"Exact complete 27-edit forward source");
 for(const e of steps.slice().reverse())for(const pos of e.outputPositions.slice().reverse()){need(text.slice(pos,pos+e.after.length)===e.after,"Exact inverse output anchor");text=text.slice(0,pos)+e.before+text.slice(pos+e.after.length);}
 eq(text,old,"Exact complete inverse including deletion");
 need(deriv.operation_count===27&&deriv.operations.length===27&&deriv.replacement_count===27&&replacements===27&&deriv.exact_inverse===true,"Exact 27 operations/substitutions");
 need(deriv.parent.sha256===H(old).sha256&&deriv.derived.sha256===H(s).sha256,"Derivation actual raw identities");
 function declaration(t,name){need(/^[A-Za-z_][A-Za-z_0-9.]*$/.test(name),"Restricted declaration name");const ls=t.split("\n"),at=ls.findIndex(l=>new RegExp("^(?:private )?(?:inductive|def|theorem) "+name.split(".").join("\\.")+"(?: |\\{|\\(|$)").test(l));need(at>=0,"Declaration "+name);let end=at+1;while(end<ls.length&&(ls[end]===""||/^\s/.test(ls[end])))end++;return ls.slice(at,end).join("\n").trimEnd();}
 const unchanged=json("unchanged_declarations.json");need(unchanged.length===21,"Exactly21unchanged mathematical declarations");
 for(const row of unchanged){const body=declaration(s,row.name);eq(body,declaration(old,row.name),"Exact unchanged body "+row.name);const h=H(body);need(h.sha256===row.sha256&&h.bytes===row.bytes,"Exact declared body digest "+row.name);}
 function statement(body){const p=body.indexOf(":=");need(p>0,"Theorem proof delimiter");return body.slice(0,p).trimEnd();}
 const statements=json("unchanged_endpoint_statements.json");need(statements.length===4,"Four public endpoints");
 for(const row of statements){const value=statement(declaration(s,row.name));eq(value,statement(declaration(old,row.name)),"Exact endpoint type "+row.name);need(H(value).sha256===row.sha256&&H(value).bytes===row.bytes,"Recorded endpoint type digest");}
 eq(statement(declaration(s,"valid_row_holds")),statement(declaration(old,"valid_row_holds")),"Private proof statement exact");
 eq(s.match(/^import .+$/gm),old.match(/^import .+$/gm),"All original imports exact");
 eq(s.match(/^#print axioms .+$/gm),old.match(/^#print axioms .+$/gm),"All original ordered axiom reports exact");
 eq(inventory.modules,oldInventory.modules,"All87accepted source/object/import rows unchanged");
 eq(inventory.canonical_path_aliases,oldInventory.canonical_path_aliases,"Canonical aliases unchanged");
 need(inventory.modules.length===87&&inventory.accepted_dependency_modules===87&&inventory.prospective_total_module_closure===88,"Unchanged87/88scope");
 eq(endpoint.endpoints,priorEndpoint.endpoints,"Exact ordered four qualified endpoints");
 need(endpoint.source_sha256===H(s).sha256&&endpoint.source_bytes===22414&&endpoint.endpoint_count===4,"Current endpoint source binding");
 need(inventory.source_sha256===H(s).sha256&&inventory.source_bytes===22414,"Current inventory source binding");
 group("exact source inverse, unchanged mathematics and accepted closure");

 const opacityNames=["IncomingProfile.Table.rep","IncomingProfile.Quotient.Table.sourceGroups","IncomingProfile.Quotient.Table.applications","IncomingProfile.Quotient.Table.targetInputPairs","IncomingProfile.Quotient.Table.targetApplications"];
 const opacity="attribute [local irreducible]\n  "+opacityNames.join("\n  ");
 need(s.split(opacity).length===2&&s.indexOf(opacity)<s.indexOf("inductive Key"),"Exact early five-definition local opacity");
 need(!opacityNames.includes("IncomingProfile.Quotient.Table.rep"),"Quotient rep alias remains reducible");
 need(F["reference/IncomingProfileTable.lean.txt"].includes("def rep (i : Nat) : Nat :="),"Accepted underlying rep definition");
 const qt=F["reference/IncomingProfileQuotientTable.lean.txt"],qr=F["reference/IncomingProfileQuotient.lean.txt"];
 need(qt.includes("abbrev rep := Agent104.DFASafety.NativeVendor.IncomingProfile.Table.rep"),"Exact retained quotient abbreviation");
 for(const name of ["sourceGroups","applications","targetInputPairs","targetApplications"])need(new RegExp("^def "+name+"\\b","m").test(qt),"Accepted concrete table definition "+name);
 need(/^import Lean$/m.test(qt),"Imported accepted table provides Lean metaprogramming API");
 const tableName="P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotientTable";
 const reached=new Set(),byModule=new Map(inventory.modules.map(r=>[r.module,r]));let queue=inventory.direct_imports.slice();
 for(let cursor=0;cursor<queue.length;cursor++){need(cursor<1000,"Bounded accepted import walk");const name=queue[cursor];if(reached.has(name))continue;const row=byModule.get(name);need(!!row,"Actual accepted dependency "+name);reached.add(name);for(const dep of row.direct_p196_imports||[])queue.push(dep);}
 need(reached.size===87&&reached.has(tableName),"Full actual accepted closure includes exact Lean-importing table");
 for(const table of json("api_locators.json").accepted_tables){const row=byModule.get(table.module);need(row&&row.source_git_blob===table.git_blob&&row.source_sha256===table.sha256&&row.source_bytes===table.bytes,"Actual accepted API source identity "+table.module);}
 const body=declaration(s,"valid_row_holds"),cases=[...body.matchAll(/^  \| (\w+)(?: | =>)/gm)].map(m=>m[1]);
 eq(cases,["initial","collect","output","route","input","short","long","lastOutput","groupReverse","routeReverse"],"All ten original row shapes");
 need((body.match(/exact implication_clause /g)||[]).length===2,"Exactly two explicit one-premise helpers");
 need((body.match(/exact implication2_clause /g)||[]).length===5,"Exactly five explicit two-premise helpers");
 need((body.match(/exact reverse_clause /g)||[]).length===2,"Exactly two explicit reverse helpers");
 need(body.includes("List.Mem.head [], hrows.initial"),"Initial singleton constructor and unchanged seed");
 const coordinates=[
 "(Key.rc i a b) (Key.group sources a b)",
 "(Key.group sources a b) (Key.d b out successor)\n        (Key.z sources out a successor)",
 "(Key.z sources out a b) (Key.route target letter a b)",
 "(Key.route target letter a b) (Key.d a letter successor)\n        (Key.rc target successor b)",
 "(Key.rc (IncomingProfile.Quotient.Table.rep i) a b)\n        (Key.e a slot) (Key.e b finish.slot)",
 "(Key.rc (IncomingProfile.Quotient.Table.rep i) a b)\n        (Key.e a slot) (Key.last out finish.slot b)",
 "(Key.last out slot b) (Key.d b out successor) (Key.e successor slot)",
 "(Key.group sources a b) sources (fun i => Key.rc i a b)",
 "(Key.route target letter a b)\n        (IncomingProfile.Quotient.Table.targetApplications (target, letter))\n        (fun application => Key.z application.1 application.2 a b)"
 ];
 for(const t of coordinates)need(body.includes(t),"Explicit existing key coordinates "+t);
 need((body.match(/\(Meaning M rc z last\)/g)||[]).length===11,"Same actual witness meaning throughout private statement/body");
 const apiChecks=[
 [qt,"sources ∈ sourceGroups ↔ ActiveGroup rep sources"],
 [qt,"(sources, out) ∈ applications ↔ Application rep sources out"],
 [qt,"(target, letter) ∈ targetInputPairs ↔ TargetInput rep target letter"],
 [qt,"Triple rep target letter out ∧ sources = qSourceSet rep target letter out"],
 [qt,"collectedRoute z (target, letter) a b ↔ routesFromZ rep z target letter a b"],
 [qr,"initial : qrc (rep 0) M.start M.start"],
 [qr,"collect_sources : ∀ sources, ActiveGroup rep sources → ∀ i, i ∈ sources →"],
 [qr,"group sources a b → M.step b out = p' → z sources out a p'"],
 [qr,"z (qSourceSet rep target letter out) out a p' → y target letter a p'"],
 [qr,"y target letter a p' → M.step a letter = p → qrc target p p'"],
 [qr,"qrc (rep i) a b → M.final a (slotCenter slot) = true →"],
 [qr,"last out slot b → M.step b out = p → M.final p (slotCenter slot) = true"]
 ];
 for(const [raw,text] of apiChecks)need(raw.includes(text),"Pinned membership/Rows API "+text);
 for(const text of [
 "((IncomingProfile.Quotient.Table.sourceGroups_mem_iff sources).mp hv.1)",
 "i hv.2.2 a b",
 "((IncomingProfile.Quotient.Table.applications_mem_iff sources out).mp hv)",
 "(fun hz => hrows.route target letter out ht a b (hs ▸ hz))",
 "((IncomingProfile.Quotient.Table.targetInputPairs_mem_iff target letter).mp hv)",
 "hrows.short i hv.1 slot hv.2.1 finish hv.2.2.1 hv.2.2.2 a b",
 "hrows.long i hv.1 slot hv.2.1 finish hv.2.2.1 out hv.2.2.2 a b",
 "hrows.last_output out slot hv b successor",
 "(fun hg => hg)",
 "z target letter a b).mpr hy)"
 ])need(body.includes(text),"Actual guard and direction preserved "+text);
 const publicBody=declaration(s,"same_witness_factored_numeric_rows");
 need(publicBody.includes("(hinterpretation : ∀ row ∈ rows,\n      InterpretsClause ids assignment M rc z last (row.clause M))"),"Actual numeric interpretation remains an explicit premise");
 need(publicBody.includes("valid_row_holds M rc z last hrows row (hvalid row hm)"),"One same-witness valid-row composition");
 group("early opacity and all explicit private-proof API obligations");
 const command='elab "factored_decl_progress " label:str : command => do\n  Lean.Elab.Command.liftIO do\n    let stream ← IO.getStderr\n    stream.putStrLn ("P196_FACTORED_DECL " ++ label.getString)\n    stream.flush';
 need(s.split(command).length===2,"Exact bounded diagnostic command");
 need(s.indexOf("set_option stderrAsMessages false")<s.indexOf(command)&&s.includes("set_option Elab.async false"),"Capture disabled before ordered commands");
 const calls=[...s.matchAll(/^factored_decl_progress "([^"\n]+)"$/gm)];
 need(calls.length===24&&progress.markers.length===24&&progress.maximum_calls===24,"Exactly24 literal progress calls");
 const labels=calls.map(m=>m[1]);eq(labels,progress.markers.map(m=>m.label),"Exact marker order");
 let markerBytes=0;
 for(let i=0;i<progress.markers.length;i++){const row=progress.markers[i];need(row.ordinal===i,"Marker ordinal");markerBytes+=H("P196_FACTORED_DECL "+row.label+"\n").bytes;
  if(i<22){const d=declaration(s,row.declaration),pos=s.indexOf(d);need(calls[i].index<pos&&pos<calls[i+1].index,"Marker immediately brackets original declaration "+row.declaration);}
  else if(i===22)need(calls[i].index<s.indexOf("#print axioms lookup_key_meaning"),"Axiom report marker precedes original reports");
  else need(calls[i].index>s.lastIndexOf("#print axioms "),"Completion marker follows original axiom reports");
 }
 need(markerBytes===1062&&progress.maximum_raw_marker_bytes===1062,"Exact maximum raw fixed output");
 need(progress.fixed_path===null&&progress.mode==="EXISTING_STDERR_STREAM"&&progress.actual_emission_observed===false&&progress.compiler_calls===0,"No emitted-output observation asserted");
 for(const pattern of [/^#eval\b/m,/^\s*(?:unsafe )?axiom\b/m,/\bIO\.Process\b/,/\bIO\.FS\.(?:Handle|writeFile|readFile|withFile)\b/,/^set_option profiler/m])need(!pattern.test(s),"No evaluation, axiom, file/process, or profiler extension "+pattern);
 const harness=F["reference/accepted_compile_new_module.py"];
 need(harness.includes("stdout=log,stderr=subprocess.STDOUT"),"Fixed existing compiler log receives stderr");
 const primaryMap={
 official_io:"reference/lean_4_19/Init_System_IO.lean.txt",
 official_command:"reference/lean_4_19/Lean_Elab_Command.lean.txt",
 official_language:"reference/lean_4_19/Lean_Language_Lean.lean.txt",
 official_core:"reference/lean_4_19/Lean_CoreM.lean.txt",
 official_list:"reference/lean_4_19/Init_Data_List_Basic.lean.txt",
 official_eval:"reference/lean_4_19/Lean_Elab_BuiltinEvalCommand.lean.txt"
 };
 for(const [role,path] of Object.entries(primaryMap)){const pin=input.primary_references.find(r=>r.role===role);need(pin&&pin.sha256===H(F[path]).sha256&&pin.bytes===H(F[path]).bytes,"Retained file equals independently retrieved official API "+role);}
 const version=JSON.parse(F["reference/lean_4_19/version_ref.json"]);
 need(version.object.sha==="6caaee842e9495688c1567e78c0e68dbb96942aa","Exact official Lean4.19.0 source commit");
 const io=F[primaryMap.official_io],cmd=F[primaryMap.official_command],lang=F[primaryMap.official_language],core=F[primaryMap.official_core],list=F[primaryMap.official_list];
 need(io.includes("opaque getStderr : BaseIO FS.Stream"),"Existing stderr API");
 need(/flush\s*:\s*IO Unit/.test(io),"FS.Stream flush API");
 need(/def (?:Stream\.)?putStrLn \(strm : (?:FS\.)?Stream\) \(s : String\) : IO Unit/.test(io),"Stream.putStrLn API");
 need(io.includes("strm.putStr (s.push '\\n')"),"Exactly one newline per marker");
 need(cmd.includes("def liftIO {α} (x : IO α) : CommandElabM α"),"Command liftIO API");
 need(core.includes("register_builtin_option stderrAsMessages : Bool"),"Registered diagnostic-capture option");
 need(lang.includes("isolateStderr := Core.stderrAsMessages.get scope.opts"),"Frontend honors option");
 need(cmd.includes("Core.stderrAsMessages.get (← getOptions)"),"Command wrapper honors option");
 need(list.includes("| head (as : List α) : Mem a (a::as)"),"Exact core singleton membership constructor");
 group("24 bounded stderr markers and independently retrieved Lean4.19 APIs");
 need(receipt.source_sha256===H(old).sha256&&receipt.status==="TIMEOUT"&&receipt.returncode===null,"Preserved actual previous compile failure");
 need(H(F["reference/current_compile_receipt.json"]).sha256===request.original_compile_receipt.sha256&&H(F["reference/current_compiler.log"]).sha256===request.original_compiler_log.sha256,"Exact published original small log and receipt");
 need(receipt.compiler_log_sha256===request.original_compiler_log.sha256,"Original receipt/log linkage");
 need(receipt.timeout_seconds===60&&receipt.virtual_memory_limit_bytes===8589934592&&receipt.command.includes("-j1")&&receipt.command.includes("-s262144"),"Actual unchanged compiler resource bounds");
 need(receipt.official_replay===false&&receipt.old_import_build===false,"Previous operation had no old proof call");
 need(Object.keys(receipt.protected_inputs_before).length===2369&&Object.keys(receipt.protected_inputs_after).length===2369&&receipt.protected_inputs_unchanged===true,"Original protection counts retained");
 eq(receipt.protected_inputs_before,receipt.protected_inputs_after,"All2369original protected keys and values unchanged");
 need(assessment.observations.length===2&&assessment.observations[0].status==="COMPILER_ERROR"&&assessment.observations[1].status==="TIMEOUT","Both distinct original failures preserved");
 need(assessment.observations.every(x=>x.object===null&&x.original_intake_closed===true),"No original object or reopened intake inferred");
 need(assessment.hotspot_located===false&&assessment.resource_behavior==="UNOBSERVED"&&assessment.status==="UNCOMPILED_HYPOTHESIS_NOT_MEASURED","Resource cause and cure remain unmeasured");
 need(assessment.limits.wall_seconds===60&&assessment.limits.address_space_bytes===8589934592&&assessment.limits.jobs===1&&assessment.limits.stack_kib===262144&&assessment.limits.limits_increased===false,"New source retains exact original bounds");
 need(s.includes("set_option maxRecDepth 10000")&&s.includes("set_option maxHeartbeats 4000000"),"Original Lean limits retained");
 for(const name of ["actual_compile_receipt","actual_object","actual_official_acceptance"])need(assessment[name]===null&&request.dynamic_review_fields[name]===null,"Future genuine evidence remains unbound "+name);
 for(const field of ["target_compile_calls","old_proof_replays","old_import_compiles","old_import_replays","target_official_calls"])need(inventory[field]===0,"Source inventory zero execution "+field);
 group("exact previous failure, held original evidence, and unchanged resource limits");
 return {schema:"p196-factored-resource-repair2-independent-source-metadata-result-v1",status:"PASS",subject_commit:input.subject_commit,source_sha256:H(s).sha256,source_bytes:H(s).bytes,checks:count,groups,source_files:108,raw_files:input.raw_files.length,complete_historical_source_files:71,exact_operations:27,exact_substitutions:27,unchanged_mathematical_declarations:21,unchanged_public_statements:4,accepted_dependencies:87,target_closure:88,diagnostic_markers:24,diagnostic_raw_bytes:1062,subject_calls:0,AST_calls:0,target_compiler_calls:0,old_proof_replays:0,original_intake_calls:0,resource_behavior:"UNOBSERVED",execution_authorized:false};
}
