function reviewGuard4Core(x,H) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const canon=v=>JSON.stringify(v,(_k,w)=>w&&typeof w==="object"&&!Array.isArray(w)?Object.fromEntries(Object.keys(w).sort().map(k=>[k,w[k]])):w),eq=(a,b)=>canon(a)===canon(b);
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),occ=(s,t)=>t?s.split(t).length-1:0;
 const pre=v=>typeof v==="string"?v:v.text;
 for(const [name,f] of Object.entries(x.files))add("file-pin:"+name,eq(H.pin(f.text),pin(f.pin)));
 function inverseText(label,old,cur,inv){
   add(label+":old-pin",eq(inv.baseline,old.pin));add(label+":current-pin",eq(inv.current,cur.pin));
   let a=old.text;
   for(const [i,o] of inv.operations.entries()){
     add(label+":forward-occurrences:"+i,occ(a,o.before)===(o.count??1));
     a=o.replace_all?a.split(o.before).join(o.after):a.replace(o.before,o.after);
   }
   add(label+":whole-forward",a===cur.text);
   let b=cur.text;
   for(const [i,o] of [...inv.operations].reverse().entries()){
     add(label+":reverse-occurrences:"+i,occ(b,o.after)===(o.count??1));
     b=o.replace_all?b.split(o.after).join(o.before):b.replace(o.after,o.before);
   }
   add(label+":whole-reverse",b===old.text);
 }
 function inverseJSON(label,old,cur,inv){
   add(label+":old-pin",eq(inv.baseline,old.pin));add(label+":current-pin",eq(inv.current,cur.pin));
   let a=JSON.parse(old.text);
   for(const o of inv.operations){
     const before=o.before_present??o.had_before??true,after=o.after_present??true;
     add(label+":before:"+o.key,Object.prototype.hasOwnProperty.call(a,o.key)===before&&(!before||eq(a[o.key],o.before)));
     if(after)a[o.key]=o.after;else delete a[o.key];
   }
   add(label+":whole-forward-value",eq(a,cur.value));
   add(label+":whole-forward-raw",JSON.stringify(a,null,2)+"\n"===cur.text);
   let b=JSON.parse(cur.text);
   for(const o of [...inv.operations].reverse()){
     const before=o.before_present??o.had_before??true,after=o.after_present??true;
     add(label+":after:"+o.key,Object.prototype.hasOwnProperty.call(b,o.key)===after&&(!after||eq(b[o.key],o.after)));
     if(before)b[o.key]=o.before;else delete b[o.key];
   }
   add(label+":whole-reverse-value",eq(b,old.value));add(label+":whole-reverse-raw",JSON.stringify(b,null,2)+"\n"===old.text);
   add(label+":exact-field-set",eq(Object.keys({...old.value,...cur.value}).filter(k=>!eq(old.value[k],cur.value[k])).sort(),inv.operations.map(o=>o.key).sort()));
 }
 inverseText("bb10-to-guard2",x.files.base_controller,x.files.guard2_controller,x.files.guard2_controller_inverse.value);
 inverseText("guard2-to-guard4",x.files.guard2_controller,x.files.controller,x.files.controller_inverse.value);
 inverseJSON("restoration-base-to-guard2",x.files.base_restoration,x.files.guard2_restoration,x.files.guard2_restoration_inverse.value);
 inverseJSON("restoration-guard2-to-guard4",x.files.guard2_restoration,x.files.restoration,x.files.restoration_inverse.value);
 inverseText("parser-guard2-entry",x.files.parser_base,x.files.parser_guard2,x.files.parser_guard2_inverse.value);
 inverseText("parser-guard4-entry",x.files.parser_guard2,x.files.parser,x.files.parser_inverse.value);
 add("controller-eight-plus-five-regions",x.files.guard2_controller_inverse.value.operations.length===8&&x.files.controller_inverse.value.operations.length===5);
 add("restoration-nineteen-plus-fifteen-fields",x.files.guard2_restoration_inverse.value.operations.length===19&&x.files.restoration_inverse.value.operations.length===15);
 for(const [label,api,old,cur] of [["guard2",x.files.guard2_api.value,x.files.base_controller,x.files.guard2_controller],["guard4",x.files.api.value,x.files.guard2_controller,x.files.controller]]){
   add(label+":API-before-whole",pre(api.constant_prefix.before)+api.functions.map(f=>f.before.text).join("")===old.text);
   add(label+":API-after-whole",pre(api.constant_prefix.after)+api.functions.map(f=>f.after.text).join("")===cur.text);
   for(const side of ["before","after"])if(typeof api.constant_prefix[side]==="object")add(label+":prefix-pin:"+side,eq(H.pin(api.constant_prefix[side].text),pin(api.constant_prefix[side].pin)));
   const names=[...cur.text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)].map(m=>m[1]);
   add(label+":complete-block-order",eq(names,api.functions.map(f=>f.name)));
   for(const f of api.functions){
     for(const side of ["before","after"]){
       const s=f[side],text=side==="before"?old.text:cur.text;
       add(label+":block-pin:"+f.name+":"+side,eq(H.pin(s.text),pin(s.pin)));
       add(label+":block-span:"+f.name+":"+side,occ(text,s.text)===1);
       add(label+":block-head:"+f.name+":"+side,s.text.split("\n")[0]===s.declaration_line);
     }
     add(label+":block-status:"+f.name,f.status===(f.before.text===f.after.text?"UNCHANGED":"CHANGED"));
   }
 }
 const a=x.files.api.value,a2=x.files.guard2_api.value;
 add("guard2-block-counts",eq(a2.counts,{total:33,unchanged:28,changed:5})||eq(a2.counts,{before:33,after:33,unchanged:28,changed:5}));
 add("guard4-block-counts",eq(a.counts,{before:33,after:33,unchanged:29,changed:4}));
 add("guard4-four-changed-functions",eq(a.functions.filter(f=>f.status==="CHANGED").map(f=>f.name),["validate_scope","select_official_originals","emit_retained_text","main"]));
 add("guard4-base-five-changed-functions",eq(a.functions.filter(f=>a2.functions.find(q=>q.name===f.name).before.text!==f.after.text).map(f=>f.name),["validate_scope","select_official_originals","restore_foundation","emit_retained_text","main"]));
 const r=x.files.restoration.value,r2=x.files.guard2_restoration.value,base=x.files.base_restoration.value,c=x.files.contract.value,p=x.files.proposal.value,basis=x.files.original_basis.value;
 add("contract-scope",eq(r.scope,c.scope)&&eq(r.scope,p.scope));
 add("fixed-scope",eq(r.scope,{subjects:4,original_dependencies:25,accepted191_dependencies:25,other_original_dependencies:0,total_modules:29,new_source_axiom_commands:18,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false}));
 add("inert",r.ready===false&&c.ready===false&&x.files.handoff.value.ready===false);
 add("fixed35",r.required_synthetic_cases===35&&c.required_synthetic_cases===35&&a.fixture_cases===35);
 add("contract-current-controller",eq(c.current_controller,x.files.controller.pin));
 add("subjects-complete-contract",eq(r.subjects,c.subjects)&&eq(r.subjects,p.subjects));
 add("old-two-subjects-unchanged",eq(r.subjects.slice(0,2),r2.subjects));
 add("all25-foundations-unchanged",eq(r.foundation_bundle,r2.foundation_bundle));
 add("no-research-originals",eq(r.original_objects,[])&&eq(c.original_objects,[])&&eq(r.selected_official_modules,[]));
 add("selected25-only",r.foundation_bundle.selected.length===25&&new Set(r.foundation_bundle.selected.map(v=>v.module)).size===25);
 for(const row of r.foundation_bundle.selected){
   add("original-whole-row:"+row.module,eq(row,basis.foundation_bundle.selected.find(v=>v.module===row.module)));
   add("original-qualification:"+row.module,row.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY");
 }
 const bundle={...r.foundation_bundle},basisBundle={...basis.foundation_bundle};delete bundle.selected;delete basisBundle.selected;
 add("original-whole-archive-basis",eq(bundle,basisBundle));
 const oldBundle={...base.foundation_bundle};delete oldBundle.selected;add("original-baseline-archive-unchanged",eq(bundle,oldBundle));
 for(const k of ["prior_official","official_success_authentication_basis","limits","selected_official_modules","original_objects","external","source_checkpoint","source_checkpoint_role","source_checkpoint_note","source_checkpoint_provenance","original_order"]){
   add("guard4-invariant:"+k,eq(r[k],r2[k]));
 }
 add("limits-contract",eq(r.limits,c.limits)&&eq(r.limits,base.limits));
 add("checkpoint-base-only",r.source_checkpoint==="409b4da14083d01b2a474efd702864beeb9c1bb2"&&r.source_checkpoint_role==="BASE_ONLY");
 const foundationNames=new Set(r.foundation_bundle.selected.map(v=>v.module)),subjectNames=r.subjects.map(v=>v.module),subjects=new Set(subjectNames),ext=new Set(r.external),seen=new Set(),missing=new Set();
 function visit(m){if(ext.has(m)||seen.has(m))return;seen.add(m);if(!r.imports[m]){missing.add(m);return;}r.imports[m].forEach(visit);}
 subjectNames.forEach(visit);
 add("exact29-import-closure",seen.size===29&&missing.size===0&&Object.keys(r.imports).length===29&&[...seen].every(m=>subjects.has(m)||foundationNames.has(m)));
 add("contract-imports",eq(r.imports,c.imports)&&eq(r.imports,p.imports));
 add("original-import-lists-unchanged",[...foundationNames].every(m=>eq(r.imports[m],r2.imports[m])&&eq(r.imports[m],basis.imports[m])));
 add("forbidden-originals-absent",![...seen].some(m=>m==="P196.W20ScalarT240.ActualPrefixForward"||m.includes("Terminal22Selected16Phase53FourGuardPartition")||m.includes("Terminal22Selected16Forced24HeadsPhase53Partition")));
 add("topological-order-count",r.dependency_order.length===29&&new Set(r.dependency_order).size===29&&eq(r.dependency_order,c.dependency_order));
 const positions=new Map(r.dependency_order.map((m,i)=>[m,i]));
 for(const m of r.dependency_order)add("topological:"+m,r.imports[m].every(d=>ext.has(d)||positions.has(d)&&positions.get(d)<positions.get(m)));
 add("original-order",eq(r.original_order,r.dependency_order.filter(m=>foundationNames.has(m))));
 const edges=r.subjects.flatMap(s=>r.imports[s.module].filter(d=>subjects.has(d)).map(d=>({from:s.module,to:d})));
 add("exact-two-subject-edges",eq(edges,c.subject_dependency_edges)&&edges.length===2);
 add("first-three-independent",r.subjects.slice(0,3).every(s=>!r.imports[s.module].some(m=>subjects.has(m))));
 const dataModule="P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData",carryModule="P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards",contextModule="P196.W20ScalarT240.Terminal22Selected16Phase53InitialContexts";
 add("context-only-carry-data",eq(r.imports[contextModule],[dataModule,carryModule]));
 add("data-zero-prints",eq(r.subjects.find(s=>s.module===dataModule).axiom_commands,[])&&c.zero_print_data_subject===dataModule);
 const prefix=pre(a.constant_prefix.after);
 add("header-subjects",eq([...prefix.matchAll(/^    \("(P196[^"]+)", "([0-9a-f]{40})"\),$/gm)].map(m=>[m[1],m[2]]),r.subjects.map(s=>[s.module,s.source.git_blob])));
 add("header-all-first",prefix.includes('PREVIOUS_SOURCE_PINS = dict(SUBJECTS)')&&prefix.includes('SUBJECT_PRIOR_STATUS = {module: "NOT_INVOKED" for module, _ in SUBJECTS}'));
 const sourceFiles=x.sources;
 for(const s of r.subjects){
   const f=sourceFiles[s.source.git_blob],ns=[...f.text.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]);
   add("source-pin:"+s.module,eq(s.source,f.pin)&&eq(H.pin(f.text),f.pin));
   add("source-imports:"+s.module,eq([...f.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),r.imports[s.module])&&eq(s.imports,r.imports[s.module]));
   add("source-prints:"+s.module,ns.length===1&&eq([...f.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1].startsWith("W20ScalarT240.")?m[1]:ns[0]+"."+m[1]),s.axiom_commands));
   add("source-history:"+s.module,s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED"&&s.verification_kind==="CURRENT_SOURCE_FIRST_INVOCATION"&&eq(s.previous_source,s.source));
 }
 add("source-print-partition",eq(r.subjects.map(s=>s.axiom_commands.length),[4,8,0,6]));
 add("source-reviews-contract",eq(r.source_reviews,c.source_peers)&&r.source_reviews.some(v=>v.git_blob===x.files.split_review.pin.git_blob));
 add("split-peer-exact",r.source_reviews.some(v=>eq(v,x.files.split_review.pin)));
 const block=n=>a.functions.find(f=>f.name===n).after.text,main=block("main"),scope=block("validate_scope"),restore=block("restore_foundation");
 add("scope-source-literals",scope.includes("len(foundation) == 25")&&scope.includes("len(reached) == 29")&&scope.includes('== 18, "eighteen source axiom commands"'));
 add("scope-full-values",scope.includes('"subjects": 4')&&scope.includes('"original_dependencies": 25')&&scope.includes('"total_modules": 29'));
 add("main-four-subject-success",main.includes('"official_subjects": 4')&&main.includes('len(passed) == 4 else "SUBJECT_FAILURES_PRESERVED"')&&main.includes("exit_code = 0 if len(passed) == 4 else 1"));
 add("main-source-blocking",main.includes('prerequisites = subject_names.intersection(manifest["imports"][module])')&&main.includes("if not prerequisites <= passed:")&&main.includes('row.update(status="BLOCKED_BY_FAILED_SUBJECT", unmet_dependencies=sorted(prerequisites-passed))'));
 add("main-before-native-source-pins",main.indexOf('verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")')<main.indexOf("process = run_process"));
 add("main-raw-count-before-native",main.includes('result["restored_original_count"] = 25')&&main.indexOf('"exact25 restored import files"')<main.indexOf("process = run_process"));
 add("main-foundation-before-native",main.indexOf("result[\"foundation\"] = restore_foundation")<main.indexOf("process = run_process"));
 add("foundation-selected25",restore.includes('inventory["selected_object_files"] == 25')&&restore.includes('progress.update(status="EXACT_25_ORIGINALS_RESTORED", selected_objects=25)'));
 add("foundation-full-bundle-gates",["retained whole ZIP identity","inner container hash","foundation restoration totals","original restoration wall limit"].every(s=>restore.includes(s)));
 add("native-limits-unmodified",main.includes("1200, 6442450944, 67108864, 33554432")&&restore.includes("300, 2147483648, 536870912"));
 add("zero-print-audit-retained",block("audit_axioms").includes('require(len(records) == len(commands), "axiom-print count")'));
 add("all-axiom-failures-remain-rejected",main.includes('row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED", audit_error=str(error))')&&main.includes("passed.discard(module)")&&block("audit_axioms").includes("set(axioms) <= ALLOWED_AXIOMS"));
 add("interrupt-propagation-retained",main.includes('isinstance(error, (KeyboardInterrupt, SystemExit))')&&main.includes('str(error).startswith("controller interrupted by signal ")'));
 add("failed-object-preservation",main.includes('directory / "PARTIAL_UNACCEPTED.olean.bin"')&&main.includes('result["status"] = "STOPPED_WITH_PRESERVED_EVIDENCE"'));
 add("activation-attempt-once",block("validate_activation").includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"')&&block("validate_activation").includes('"activation exact two paths"'));
 add("no-subject-object-before-invocation",main.includes('require(not (new_library / module_file(module, ".olean")).exists(), "subject object already exists")'));
 for(const [name,key] of [["BRANCH","branch"],["WORKFLOW","workflow"],["GATE","owned_prefix"]])add("route:"+name,prefix.includes(name+' = "'+c.runtime_routes[key]+'"'));
 add("protocol-result-marker",main.includes('print("'+c.runtime_routes.protocol_prefix+'_SOURCE_RESULT_BASE64="'));
 add("protocol-retained-markers",["BEGIN","PART","END"].every(k=>block("emit_retained_text").includes(c.runtime_routes.protocol_prefix+"_RETAINED_"+k+"_BASE64=")));
 const parser=x.files.parser.text,parserBase=x.files.parser_base.text,protocolLine='    phase53_actual_guards_four: {prefix: "P196_PHASE53_ACTUAL_GUARDS_FOUR", schema: "p196-phase53-actual-guards-four-retained-text-parts-v1"},\n';
 add("parser-143-added-bytes",x.files.parser.pin.bytes-x.files.parser_guard2.pin.bytes===143&&H.utf8(protocolLine).length===143);
 add("parser-entry-once",occ(parser,protocolLine)===1);
 add("parser-controller-schema-match",block("emit_retained_text").includes('"schema": "p196-phase53-actual-guards-four-retained-text-parts-v1"'));
 const protocolLines=t=>t.slice(t.indexOf("  const protocols = {\n"),t.indexOf("\n  };",t.indexOf("  const protocols = {\n"))).split("\n").slice(1).map(l=>l.match(/^\s+([A-Za-z0-9_]+):/)?.[1]).filter(Boolean);
 add("parser-protocol-counts",protocolLines(parserBase).length===21&&protocolLines(x.files.parser_guard2.text).length===22&&protocolLines(parser).length===23);
 add("parser-protocol-unique",new Set(protocolLines(parser)).size===23);
 add("parser-inner-whole-unchanged",parser.slice(parser.indexOf("\n  };"))===parserBase.slice(parserBase.indexOf("\n  };")));
 const left=a2.constant_prefix.after,oldP=pre(left),newP=prefix;
 let expected=oldP.replace('"""Verify two independent Phase53 actual guards using25 immutable original imports."""','"""Verify four Phase53 guard/context sources using25 immutable original imports."""').split("phase53-actual-guards-two").join("phase53-actual-guards-four").split("phase53_actual_guards_two").join("phase53_actual_guards_four");
 const start=expected.indexOf("SUBJECTS = (\n"),end=expected.indexOf("\n)\n",start)+3;
 const newStart=newP.indexOf("SUBJECTS = (\n"),newEnd=newP.indexOf("\n)\n",newStart)+3;
 expected=expected.slice(0,start)+newP.slice(newStart,newEnd)+expected.slice(end);
 add("prefix-only-description-routes-subjects",expected===newP);
 return {schema:"p196-phase53-guard4-independent-combined-core-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,subjects:4,originals:25,modules:29,prints:18,required_fixtures:35,controller_old_to_guard2_regions:8,controller_guard2_to_guard4_regions:5,restoration_old_to_guard2_fields:19,restoration_guard2_to_guard4_fields:15,controller_blocks:33,unchanged_from_guard2:29,unchanged_from_first_baseline:28},failed:checks.filter(c=>!c.pass),checks,execution:{controller_invocations:0,parser_factory_invocations:0,parser_invocations:0,fixture_invocations:0,python_ast_calls:0,native_invocations:0,original_endpoint_calls:0,raw_object_actions:0,activation:0},remaining:["fixed35 fixture and independent review","final templates/configuration bindings","immutable candidate and Root release","hosted AST/fixtures and native outcomes"]};
}