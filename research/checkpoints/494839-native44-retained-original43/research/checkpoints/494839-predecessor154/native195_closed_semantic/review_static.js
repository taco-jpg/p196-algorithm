function reviewNative195Core(input,H){
 function C(v){if(Array.isArray(v))return "["+v.map(C).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+C(v[k])).join(",")+"}";return JSON.stringify(v);}
 function sourcePrints(s){if(s.source_print_commands===null)return true;return s.source_print_commands.length===s.axiom_commands.length&&s.source_print_commands.every((x,j)=>{const n=x.slice(14);return x.startsWith("#print axioms ")&&(s.axiom_commands[j]===n||s.axiom_commands[j].endsWith("."+n));});}
 const checks=[];function ck(n,p,e){checks.push({name:n,pass:p,...e===undefined?{}:{evidence:e}});if(!p)throw Error(n);}
 function blocks(t){const a=[...t.matchAll(/^(?:async )?(?:def|class)\s+([A-Za-z_]\w*)\b/gm)];return [{name:"__preamble__",text:t.slice(0,a[0]?.index??t.length)},...a.map((m,i)=>({name:m[1],text:t.slice(m.index,a[i+1]?.index??t.length)}))];}
 for(const [k,v]of Object.entries(input))if(v?.text&&v.pin)ck("complete input pin "+k,C(H.pin(v.text))===C(v.pin));
 const old=blocks(input.baseline.text),now=blocks(input.controller.text),comp=now.map(b=>{const a=old.find(x=>x.name===b.name);return{name:b.name,status:a?(a.text===b.text?"EXACT":"CHANGED"):"ADDED",before:a?{full:a.text,pin:H.pin(a.text)}:null,after:{full:b.text,pin:H.pin(b.text)}};});
 ck("35 baseline and36 current complete blocks",old.length===35&&now.length===36);
 ck("27 exact complete blocks",comp.filter(x=>x.status==="EXACT").length===27);
 ck("eight changed blocks",C(comp.filter(x=>x.status==="CHANGED").map(x=>x.name))===C(["__preamble__","validate_scope","select_official_originals","authenticate_std2_original","restore_foundation","audit_axioms","emit_retained_text","main"]));
 ck("one new helper",C(comp.filter(x=>x.status==="ADDED").map(x=>x.name))===C(["authenticate_recent_originals"]));
 let t=input.baseline.text;for(const[i,o]of input.inverse.value.operations.entries()){ck("inverse before "+i,t.split(o.before).length===2,o.label);t=t.replace(o.before,o.after);}ck("whole20 forward",input.inverse.value.operations.length===20&&t===input.controller.text);
 for(const[i,o]of [...input.inverse.value.operations].reverse().entries()){ck("inverse after "+i,t.split(o.after).length===2,o.label);t=t.replace(o.after,o.before);}ck("whole20 inverse",t===input.baseline.text);
 const m=input.restoration.value,a=input.api.value,c=input.config.value,names=m.subjects.map(x=>x.module),orig=[...m.foundation_bundle.selected,...m.original_objects].map(x=>x.module);
 const tuples=[...input.controller.text.match(/SUBJECTS = \(\n([\s\S]*?)\n\)\n/)[1].matchAll(/\("([^"]+)", "([0-9a-f]{40})"\)/g)].map(x=>[x[1],x[2]]);
 ck("exact195 tuples",tuples.length===195&&C(tuples)===C(m.subjects.map(x=>[x.module,x.source.git_blob])));
 ck("unique195 subjects",new Set(names).size===195);ck("104+105 disjoint209 originals",m.foundation_bundle.selected.length===104&&m.original_objects.length===105&&new Set(orig).size===209&&!names.some(x=>orig.includes(x)));
 const seen=new Set(),active=new Set();function visit(n){if(/^(?:Std|Lean|Init)(?:\.|$)/.test(n))return;if(seen.has(n))return;ck("graph node "+n,Array.isArray(m.imports[n]));ck("acyclic "+n,!active.has(n));active.add(n);for(const q of m.imports[n])visit(q);active.delete(n);seen.add(n);}names.forEach(visit);
 ck("exact404 closure",seen.size===404&&C([...seen].sort())===C([...names,...orig].sort()));
 for(let i=0;i<m.subjects.length;i++){const s=m.subjects[i];ck("subject order "+s.module,m.imports[s.module].filter(x=>names.includes(x)).every(x=>names.indexOf(x)<i));ck("source path "+s.module,s.stored_source==="source/"+s.module.replaceAll(".","/")+".lean.txt");ck("source prints "+s.module,C(s.axiom_commands)===C(s.printed_declarations)&&sourcePrints(s));}
 ck("193+2 prior statuses",m.subjects.filter(s=>s.prior_status==="NOT_INVOKED").length===193&&C(m.subjects.filter(s=>s.prior_status==="UNKNOWN").map(s=>s.module).sort())===C(["P196.W20ScalarT240.Terminal21IncomingTwelfth","P196.W20ScalarT240.Terminal22ThirteenPrefixScaffold"]));
 const mappings=m.subjects.flatMap(s=>s.axiom_commands.map(command=>({module:s.module,command,expected:command.startsWith(s.module.replace(/^P196\./,"")+".")||command.startsWith("W20ScalarT240.")?command:s.module.replace(/^P196\./,"")+"."+command})));
 ck("771 exact source names",mappings.length===771&&mappings.every(x=>x.expected===x.command));
 ck("current config bindings",C(c.controller)===C(input.controller.pin)&&C(c.restoration)===C(input.restoration.pin)&&C(c.recent_originals_api)===C(input.api.pin));ck("scope exact",C(c.scope)===C(m.scope));
 ck("inert required37",c.ready===false&&c.required_synthetic_tests===37);
 ck("metadata18 exact",Object.keys(a.metadata_bindings).length===18&&C(c.recent_authentication_metadata)===C(a.metadata_bindings));
 for(const[f,p]of Object.entries(a.metadata_bindings))ck("metadata path/pin "+f,/^[A-Z][A-Z0-9_]*\.json$/.test(f)&&/^[0-9a-f]{40}$/.test(p.git_blob)&&p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256));
 ck("selected65 exact",a.selected_modules.length===65&&C(a.selected_modules)===C([...new Set(a.selected_modules)].sort())&&C(c.selected_recent_modules)===C(a.selected_modules)&&C(m.selected_recent_modules)===C(a.selected_modules));
 ck("recent histories exact",C(m.prior_recent_verifications)===C(a.batches)&&C(m.recent_originals)===C(a.original_objects));
 const seenRecent=new Set();for(const[batch,count]of Object.entries({native7:5,std58:58,phase27:1,global96:1})){const b=a.batches[batch];ck("batch "+batch,b.modules.length===count&&C(b.modules)===C([...new Set(b.modules)].sort())&&C(b.original_result)===C(a.metadata_bindings[b.result_file]));for(const mod of b.modules){ck("disjoint recent "+mod,!seenRecent.has(mod));seenRecent.add(mod);const row=a.original_objects.find(x=>x.module===mod);ck("manifest row "+mod,C(row)===C(m.original_objects.find(x=>x.module===mod)));ck("transport "+mod,row.transport.retained_commit===b.custody.commit&&row.transport.retained_path.startsWith(b.custody.prefix+"/")&&row.transport.kind===(batch==="phase27"?"raw":"gzip"));ck("original successful bounds "+mod,row.original_execution.returncode===0&&row.original_execution.termination===null&&row.original_execution.wall_limit_seconds===1200&&row.original_execution.address_space_limit_bytes===6442450944);ck("no replay qualification "+mod,row.new_compile_requested===false&&row.proof_replay_requested===false&&typeof row.qualification==="string"&&row.qualification.length>0);}}
 ck("complete recent coverage",C([...seenRecent].sort())===C(a.selected_modules));
 return{schema:"p196-native195-independent-controller-core-comparison-v1",status:"CORE_REVIEW_COMPLETE_FIXTURE_AND_FINAL_BINDINGS_PENDING",inputs:Object.fromEntries(Object.entries(input).filter(([,v])=>v?.pin).map(([k,v])=>[k,v.pin])),checks,blocks:comp,axiom_name_mappings:mappings,scope:m.scope,summary:{checks:checks.length,unchanged:27,changed:8,added:1,inverse_regions:20,subjects:195,originals:209,nodes:404,prints:771},qualification:{python:0,fixtures:0,Lean:0,payload_actions:0,full_executable_peer_closed:false}};
}

function reviewNative195Fixture(fixture,baseline,inverse,controller,restoration,H){
 const checks=[];function ck(n,p,e){checks.push({name:n,pass:p,...e===undefined?{}:{evidence:e}});if(!p)throw Error(n);}
 function C(v){if(Array.isArray(v))return "["+v.map(C).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+C(v[k])).join(",")+"}";return JSON.stringify(v);}
 function methods(t){const a=[...t.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)],end=t.indexOf("\ndef main(");return a.map((m,i)=>({name:m[1],text:t.slice(m.index,a[i+1]?.index??(end<0?t.length:end))}));}
 for(const[k,v]of Object.entries({fixture,baseline,inverse,controller}))ck("fixture complete input "+k,C(H.pin(v.text))===C(v.pin));
 let t=baseline.text;for(const o of inverse.value.operations){ck("fixture before "+o.label,t.split(o.before).length===2);ck("fixture before region pin "+o.label,C(H.pin(o.before))===C(o.before_pin));t=t.replace(o.before,o.after);}ck("fixture11 whole forward",inverse.value.operations.length===11&&t===fixture.text);
 for(const o of [...inverse.value.operations].reverse()){ck("fixture after "+o.label,t.split(o.after).length===2);ck("fixture after region pin "+o.label,C(H.pin(o.after))===C(o.after_pin));t=t.replace(o.after,o.before);}ck("fixture11 whole inverse",t===baseline.text);
 const old=methods(baseline.text),now=methods(fixture.text);function key(n){const q=n.match(/^test_(\d+)_/);return q?"case"+Number(q[1]):n;}
 const comparisons=now.map(b=>{const a=old.find(x=>key(x.name)===key(b.name));return{key:key(b.name),before_name:a?.name??null,after_name:b.name,status:a?(a.text===b.text?"EXACT":"CHANGED"):"ADDED",before:a?{full:a.text,pin:H.pin(a.text)}:null,after:{full:b.text,pin:H.pin(b.text)}};});
 ck("all36 old case numbers retained",old.filter(x=>x.name.startsWith("test_")).every(x=>now.some(y=>key(y.name)===key(x.name))));
 ck("exact37 case numbers",C(now.filter(x=>x.name.startsWith("test_")).map(x=>Number(x.name.slice(5,7))))===C(Array.from({length:37},(_,i)=>i+1)));
 ck("28 old test bodies exact",comparisons.filter(x=>x.key.startsWith("case")&&x.status==="EXACT").length===28);
 ck("seven helper methods exact",comparisons.filter(x=>!x.key.startsWith("case")&&x.status==="EXACT").length===7);
 ck("only eight old case bodies changed",C(comparisons.filter(x=>x.status==="CHANGED").map(x=>x.key))===C(["case10","case18","case21","case22","case32","case34","case35","case36"]));
 ck("sole new case37",C(comparisons.filter(x=>x.status==="ADDED").map(x=>x.key))===C(["case37"]));
 const oldMain=baseline.text.slice(baseline.text.indexOf("\ndef main(")),newMain=fixture.text.slice(fixture.text.indexOf("\ndef main("));
 ck("main complete exact",oldMain===newMain);ck("required37 constant",fixture.text.includes("EXPECTED_TESTS = 37\n"));
 const named=n=>now.find(x=>key(x.name)==="case"+n).text;
 ck("case18 exact AST selection",named(18).includes('ast.parse(Path(C.__file__).read_text())')&&named(18).includes('node.body[0].value.func.id == "audit_axioms"')&&named(18).includes("self.assertEqual(len(blocks), 1)")&&named(18).includes('compile(isolated, str(Path(C.__file__)) + ":synthetic-audit-block", "exec")'));
 ck("case18 six synthetic paths",named(18).includes('("success", None)')&&named(18).includes('("audit", RuntimeError')&&named(18).includes('("chmod", PermissionError')&&named(18).includes('("keyboard", KeyboardInterrupt())')&&named(18).includes('("system", SystemExit(9))')&&named(18).includes('("signal", RuntimeError("controller interrupted by signal 15"))'));
 ck("case18 no false PASS on rejection",named(18).includes('self.assertNotIn(module, passed)')&&named(18).includes('self.assertEqual(events, [("chmod", 0o444, False)])')&&named(18).includes('destination.unlink.assert_called_once_with()'));
 ck("case21 exact771 and743",named(21).includes("self.assertEqual(total, 771)")&&named(21).includes("self.assertEqual(shared_namespace, 743)")&&named(21).includes('for subject in manifest["subjects"]'));
 ck("case22 rejects qualified order/identity/axioms/count",named(22).includes('commands[1]')&&named(22).includes("sorryAx")&&named(22).includes("with self.subTest(qualified_log=log), self.assertRaises(RuntimeError)"));
 ck("case32 exact404 shared root",named(32).includes('self.assertEqual(receipt["original_imports"], 209)')&&named(32).includes('self.assertEqual(receipt["new_subject_destinations"], 195)')&&named(32).includes('self.assertEqual(len(receipt["links"]), 404)'));
 ck("case34 selected two official originals",named(34).includes("Terminal45TenNineCut")&&named(34).includes("Terminal45TwelveFourteenCut")&&named(34).includes('"selection_reordered"')&&named(34).includes('receipt["historical_originals_authenticated"], 4'));
 ck("case35 bounded complete text protocol",named(35).includes("P196_FIVE_ROOTS_NEXT_COLUMN_RETAINED_BEGIN_BASE64=")&&named(35).includes("P196_FIVE_ROOTS_NEXT_COLUMN_RETAINED_PART_BASE64=")&&named(35).includes("P196_FIVE_ROOTS_NEXT_COLUMN_RETAINED_END_BASE64=")&&named(35).includes("COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY"));
 ck("case36 separate Std2 remains",named(36).includes('list(C.SELECTED_OFFICIAL_MODULES)')&&named(36).includes('EXACT_SELECTED_STD2_ORIGINAL_METADATA_AUTHENTICATED_RAW_DECODE_PENDING')&&named(36).includes('"raw_decode_completed": False'));
 const q=named(37);const changes=q.match(/            changes = \(([\s\S]*?)\)\n            for change in changes:/);
 const negatives=[...changes[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
 ck("case37 exact61 unique negative variants",negatives.length===61&&new Set(negatives).size===61);
 ck("case37 exact18 pinned JSONs",q.includes('for filename, expected in api["metadata_bindings"].items():')&&q.includes('C.verify_bytes(raw, expected')&&q.includes("self.assertEqual(len(metadata), 18)"));
 ck("case37 preserves two UNKNOWN",q.includes('r["prior_status"] == "UNKNOWN"')&&q.includes("Terminal22ThirteenPrefixScaffold")&&q.includes("Terminal21IncomingTwelfth")&&q.includes('== "NOT_INVOKED" for r in manifest["subjects"]), 193'));
 ck("case37 forbids all network/payload/native helpers",["git_blob","api_json","bounded_gzip","decode_object","copy_original","run_process"].every(n=>q.includes('mock.patch.object(C, "'+n+'"')));
 ck("case37 actual full original source/object/execution/axioms",['row["source"], original["source"]','row["object"], original["retained_original_object"]','row["original_execution"], original["execution"]','row["printed_axioms"], original["axioms"]'].every(x=>q.includes(x)));
 ck("case37 local58 stays qualified",q.includes('self.assertIs(result["official_hosted_acceptance"], False)')&&q.includes('row["qualification"], result["qualification"]')&&q.includes('for r in receipt["objects"]), 58)'));
 ck("case37 exact receipt retains raw pending",q.includes('"status": "EXACT_65_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING"')&&q.includes('"raw_verification_completed": False')&&q.includes('"new_compile_count": 0')&&q.includes('"proof_replay_count": 0'));
 ck("case37 all4 batch subject-overlap negatives",q.includes('for batch_name in ("native7", "std58", "phase27", "global96"):')&&q.includes('self.subTest(successful_subject_overlap=batch_name)'));
 const defs=[...controller.text.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)/gm)].map(x=>x[1]);
 const calls=[...new Set([...fixture.text.matchAll(/\bC\.([A-Za-z_]\w*)\s*\(/g)].map(x=>x[1]))].sort();
 for(const n of calls)ck("called controller helper exists "+n,defs.includes(n));
 return{schema:"p196-native195-independent-fixture-source-comparison-v1",status:"SOURCE_API_PASS_NOT_EXECUTED",inputs:{fixture:fixture.pin,baseline:baseline.pin,inverse:inverse.pin,controller:controller.pin},checks,methods:comparisons,main:{full:newMain,pin:H.pin(newMain)},called_controller_helpers:calls,negative_variants_case37:negatives,summary:{checks:checks.length,cases:37,old_cases_retained:36,old_test_bodies_exact:28,helpers_exact:7,changed_old_cases:8,new_cases:1,whole_inverse_regions:11,called_helpers:calls.length},qualification:{fixture_invocations:0,python_invocations:0,Lean_invocations:0,payload_actions:0}};
}

function reviewNative195ControlFlow(blocks,parser,w){
 const by=n=>blocks.find(x=>x.name===n).text,checks=[];function ck(name,pass){checks.push({name,pass});if(!pass)throw Error(name);}function before(t,a,b){return t.indexOf(a)>=0&&t.indexOf(b)>t.indexOf(a);}
 const m=by("main"),a=by("audit_axioms"),r=by("authenticate_recent_originals");
 ck("raw original copy precedes audit",before(m,'retained_object = directory / "ORIGINAL.olean.bin"',"audit = audit_axioms"));
 ck("raw identity verified before audit",before(m,'require(pin_file(retained_object) == row["object"]',"audit = audit_axioms"));
 ck("chmod before PASS before passed membership",before(m,"object_path.chmod(0o444)",'row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"')&&before(m,'row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"',"passed.add(module)"));
 ck("rejection discards passed membership",before(m,"passed.discard(module)",'row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED"'));
 ck("signal exceptions propagate",m.includes('isinstance(error, (KeyboardInterrupt, SystemExit))')&&m.includes('str(error).startswith("controller interrupted by signal ")')&&m.includes("                        raise\n                    passed.discard(module)"));
 ck("axiom gate whitelist count identity",a.includes("set(axioms) <= ALLOWED_AXIOMS")&&a.includes("len(records) == len(commands)")&&a.includes('name == expected or name.endswith("." + expected)'));
 ck("bounded subjects only",m.includes('run_process([str(lean), "-j1", "-o", str(object_path), relative.as_posix()]')&&m.includes("1200, 6442450944, 67108864, 33554432"));
 ck("raw verification before install",before(m,"original = decode_object","copy_original(original")&&before(m,"copy_original(original","installed_recent.append"));
 ck("authentication keeps raw verification pending",r.includes('"raw_verification_completed": False')&&r.includes("EXACT_65_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING"));
 ck("local qualification explicit",r.includes('result["status"] == "LOCAL_QUALIFIED_STD58_PASS"')&&r.includes('result["official_hosted_acceptance"] is False')&&r.includes('row["qualification"] == result["qualification"]'));
 ck("complete original execution and audit identity",r.includes('original["execution"] == row["original_execution"]')&&r.includes('original["axioms"] == row["printed_axioms"]'));
 ck("successful originals excluded",r.includes('not set(selected).intersection(dict(SUBJECTS))'));
 ck("finally truthful invocation uncertainty",m.includes('result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])')&&m.includes('atomic_json(output / "RESULT.json", result)'));
 const prefix=parser.match(/native195: \{prefix: "([^"]+)"/)[1],suffix=parser.match(/\[\["RESULT", "([^"]+)"/)[1];
 ck("result marker exact parser grammar",m.includes(prefix+"_"+suffix)&&prefix+"_"+suffix==="P196_FIVE_ROOTS_NEXT_COLUMN_SOURCE_RESULT_BASE64=");
 ck("push-only dedicated workflow",w.includes("  push:\n    branches:\n      - ci/494839-five-roots-next-column-source-verification"));
 ck("read-only repository permission",w.includes("permissions:\n  contents: read"));
 ck("37 fixtures before subjects",before(w,"Verify frozen files and run 37 synthetic","Restore exact original imports")&&w.includes('cfg["required_synthetic_tests"] != 37'));
 ck("fixture120s2GiB",w.includes("--kill-after=5s 120s")&&w.includes("(2147483648, 2147483648)"));
 ck("controller185m job200m",w.includes("timeout-minutes: 200")&&w.includes("--kill-after=15s 185m"));
 ck("unbuffered tee preserves both statuses",w.includes("python3 -u")&&w.includes('controller_pipeline=("${PIPESTATUS[@]}")')&&w.includes('stdout_tee_rc="${controller_pipeline[1]}"')&&w.includes('exit "$stdout_tee_rc"'));
 ck("always retain complete files and outputs",w.includes("if: always()")&&w.includes("source-work/new-lib/")&&w.includes("overwrite: false")&&w.includes("retention-days: 90"));
 return checks;
}
