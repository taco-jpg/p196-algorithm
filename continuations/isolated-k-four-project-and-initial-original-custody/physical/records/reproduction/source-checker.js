return function checkMain38(H,T,E,inputs,project,backlog,outerPair,overlay,baseTrees,coverage,proposal,originalProof,historicalActuals,template){
 const checks=[],models=[],ck=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Object.assign(new Error(check),{checks,models});};
 const J=JSON.stringify,eq=(a,b)=>J(a)===J(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),same=(a,b)=>eq(pin(a),pin(b));
 const files=project.files,manifest=project.manifest;
 for(const r of Object.values(inputs))ck("input-whole/"+r.path,same(H.pin(r.complete_utf8),r.identity));
 for(const f of Object.values(files)){ck("current-whole/"+f.path,same(H.pin(f.complete_utf8),f.identity));ck("current-regular-mode/"+f.path,f.mode==="100644"&&f.type==="blob");ck("safe-project-path/"+f.path,!f.path.startsWith("/")&&!f.path.split("/").some(x=>x===".."||x===""||x==="."));}
 ck("exact-project-file-count",Object.keys(files).length===56);
 ck("no-executable-legacy-path",!Object.keys(files).some(x=>/^P196\/Agent/.test(x)));
 ck("no-text-substitute",!Object.keys(files).some(x=>/\.lean\.txt$/.test(x)));
 ck("no-inherited-native-product",!Object.keys(files).some(x=>/\.(olean|ilean|o|so)$/.test(x)));
 ck("exact-current-native-domain",Object.keys(files).filter(x=>x.endsWith(".lean")).length===26);
 ck("fixed-source-order",manifest.modules.length===14&&new Set(manifest.modules.map(x=>x.module)).size===14);
 ck("fixed-audit-domain",manifest.audits.length===12);
 const originalNames=coverage.proposed_project.build_order, currentNames=originalNames.map(x=>x==="P196.Agent104P620Witness.PalindromeBridge"?"P196.Prefixes.Decimal196.Prefix739.PalindromeBridge":x);
 ck("current-order-derived",eq(manifest.modules.map(x=>x.module),currentNames));
 let originalBytes=0,currentBytes=0,literal=0,edges=0,changedNames=0;
 const completed=new Set();
 for(const row of manifest.modules){
  const original=coverage.coverage.find(x=>x.module===row.original_module),input=inputs["source/"+original.relative_path],body=files[row.path];
  ck("original-module-identity/"+row.original_module,same(row.original_identity,input.identity)&&same(original.source,input.identity));
  ck("current-module-identity/"+row.module,same(row.identity,body.identity)&&row.path===row.module.replaceAll(".","/")+".lean");
  ck("unchanged-public-body/"+row.module,row.original_module==="P196.Direct196Nongrowth.KFourOuterStepImage"?body.complete_utf8===input.complete_utf8.replace("import P196.Agent104P620Witness.PalindromeBridge","import P196.Prefixes.Decimal196.Prefix739.PalindromeBridge"):body.complete_utf8===input.complete_utf8);
  const actualImports=[...body.complete_utf8.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("whole-import-list/"+row.module,eq(actualImports,row.imports));
  for(const imported of actualImports){ck("topological-closure/"+row.module+"/"+imported,imported==="Std"||completed.has(imported));if(imported!=="Std")edges++;}
  ck("fixed-axiom-query-count/"+row.module,row.axiom_queries===[...body.complete_utf8.matchAll(/^\s*#print\s+axioms\b/gm)].length&&row.axiom_queries===original.source_axiom_query_count);
  ck("fresh-required/"+row.module,row.fresh_verification_required===true);
  originalBytes+=input.identity.bytes;currentBytes+=body.identity.bytes;literal+=body.complete_utf8===input.complete_utf8?1:0;changedNames+=row.module!==row.original_module?1:0;completed.add(row.module);
 }
 ck("14-original-source-bytes",originalBytes===421131);
 ck("14-current-source-bytes",currentBytes===421141);
 ck("13-source-bodies-literal",literal===13);
 ck("15-internal-edges",edges===15);
 ck("one-module-identity-change",changedNames===1);
 for(const row of manifest.audits){
  const original=coverage.coverage.find(x=>x.module===row.module),body=files[row.path],input=inputs[row.path];
  ck("literal-audit/"+row.module,body.complete_utf8===input.complete_utf8&&same(row.identity,original.audit));
  ck("audit-import/"+row.module,body.complete_utf8.startsWith("import "+row.module+"\n"));
  ck("audit-query-count/"+row.module,row.axiom_queries===[...body.complete_utf8.matchAll(/^\s*#print\s+axioms\b/gm)].length);
 }
 ck("no-invented-support-audits",manifest.audits.every(x=>x.module.startsWith("P196.Direct196Nongrowth.")));
 for(const row of coverage.coverage.filter(x=>x.admission)){
  const name=row.module.split(".").pop()+".json";ck("literal-historical-admission/"+row.module,files["evidence/admissions/"+name].complete_utf8===inputs["historical/admissions/"+name].complete_utf8);
 }
 for(const row of proposal.selected_origins.filter(x=>["actual","independent_actual"].includes(x.role))){
  const name=row.module.split(".").pop()+".json";ck("literal-selected-decision/"+row.module+"/"+row.role,files["evidence/"+row.role+"/"+name].complete_utf8===inputs["historical/"+row.role+"/"+name].complete_utf8);
 }
 for(const [current,old]of [["evidence/A6-ACCEPTANCE.json","historical/A6-acceptance.json"],["evidence/HISTORICAL-COVERAGE.json","inputs/coverage-assessment.json"],["evidence/NATIVE-SOURCE-CONTEXT.json","inputs/native-source-context.json"],["evidence/CP217-ORIGINAL-PROPOSAL.json","inputs/original-proposal.json"]])ck("literal-historical-record/"+current,files[current].complete_utf8===inputs[old].complete_utf8);
 E.verifyPair(outerPair);E.verifyPair(backlog);
 ck("sole-import-pair",outerPair.forward.length===1&&outerPair.inverse.length===1&&outerPair.forward[0].offset_utf8===0&&outerPair.forward[0].before==="import P196.Agent104P620Witness.PalindromeBridge"&&outerPair.forward[0].after==="import P196.Prefixes.Decimal196.Prefix739.PalindromeBridge");
 ck("Root-derived-Outer-pin",outerPair.after.identity.git_blob==="55ccdbc862aa82c618c33e96bb28545cdadcec69"&&outerPair.after.identity.bytes===3041&&outerPair.after.identity.sha256==="24c2274743f7534c7474defbbc134c4ac48dfac889bf05d9dead962d5116ab95");
 ck("backlog-one-additive-row",backlog.forward.length===1&&backlog.forward[0].before===""&&backlog.forward[0].after.split("\n").length===2&&backlog.after.identity.bytes-backlog.before.identity.bytes===800);
 ck("complete-import-pair-preserved",eq(JSON.parse(files["evidence/OUTER-IMPORT-CORRESPONDENCE.json"].complete_utf8).pair,outerPair));
 const paths=JSON.parse(files["ORIGINAL-PATHS.json"].complete_utf8);
 ck("exact-selected-original-count",paths.selected_checkpoint_identities.length===15);
 ck("exact-source-audit-mapping-count",paths.source_and_audit_rows.length===26);
 let repoIdentities=0,aliases=0;
 for(const row of paths.selected_checkpoint_identities){
  const old=proposal.selected_origins.find(x=>x.module===row.module&&x.role===row.role);
  ck("selected-original-pin/"+row.module+"/"+row.role,same(row.original_identity,old.identity));
  if(row.repository_origins.length)repoIdentities++;
  aliases+=row.repository_origins.length;
  ck("selected-path-alias-list/"+row.module+"/"+row.role,eq(row.repository_origins.map(x=>x.path),old.checkpoint_original_paths.map(x=>x.path)));
  for(const origin of row.repository_origins)ck("original-exact-typed-proof/"+origin.path,origin.commit==="1e1d05bc35b5827abe40bb4c1e04b8230c880ba2"&&origin.tree==="5d799fb807a208ab629f0ee6691975a51c5e85c8"&&originalProof.original_paths.some(p=>p.original.path===origin.path&&p.original.git_blob===origin.identity.git_blob));
  const current=row.current_path.slice(project.root.length+1);
  ck("selected-current-body/"+row.module+"/"+row.role,same(row.current_identity,files[current].identity));
 }
 ck("13-repository-attributed-identities",repoIdentities===13);
 ck("16-repository-path-aliases",aliases===16);
 ck("two-standalone-decisions",paths.selected_checkpoint_identities.filter(x=>x.repository_origins.length===0).every(x=>x.module==="P196.Direct196Nongrowth.KFourUnitFourReverseDepartureCore"&&["admission","independent_actual"].includes(x.role)));
 ck("complete-original-proof-checks",originalProof.checks.length===297&&originalProof.checks.every(x=>x.pass));
 ck("manifest-original-byte-count",manifest.counts.original_source_bytes===originalBytes&&manifest.counts.current_source_bytes===currentBytes);
 ck("complete-current-input-file-list",manifest.files.length===54&&manifest.files.every(x=>same(x.identity,files[x.path].identity)));
 ck("manifest-new-run-values-null",manifest.execution_authority===null&&manifest.actual_project_runtime===null&&manifest.actual_Main38_commit===null&&manifest.runtime.approved_runtime_library_inventory===null);
 ck("active-canonical-registration-false",manifest.active_canonical_registration===false&&manifest.active_7492_verification===false);
 ck("toolchain-exact",files["lean-toolchain"].complete_utf8==="leanprover/lean4:v4.19.0\n");
 ck("isolated-Lake-lib",files["lakefile.toml"].complete_utf8==='name = "p196_k_four_unit_four"\nversion = "1.0.0"\ndefaultTargets = ["P196"]\n\n[[lean_lib]]\nname = "P196"\nglobs = ["P196.+"]\n');
 const tool=files["verify.py"].complete_utf8;
 ck("entrypoint-one-pinned-render",template.split("__MANIFEST_PIN__").length===2&&tool===template.replace("__MANIFEST_PIN__",J(files["SOURCE-MANIFEST.json"].identity)));
 const imports=[...tool.matchAll(/^(?:import ([A-Za-z_]+)|from ([A-Za-z_]+) import)/gm)].map(m=>m[1]||m[2]);
 ck("stdlib-only-imports",eq(imports,["argparse","hashlib","json","os","pathlib","re","resource","selectors","signal","stat","subprocess","sys","time"]));
 ck("exact-three-required-CLI-fields",(tool.match(/parser\.add_argument/g)||[]).length===3&&["lean","checker","output"].every(x=>tool.includes('parser.add_argument("--'+x+'", required=True)')));
 ck("no-embedded-native-grant",!tool.includes("GITHUB_TOKEN")&&!tool.includes("urllib")&&!tool.includes("requests.")&&!tool.includes("socket."));
 ck("fresh-output-directory",tool.includes('need(not output.exists() and output.parent.is_dir(), "Output must be new")')&&tool.includes('output.mkdir(mode=0o700)'));
 ck("isolated-import-path",tool.includes('"LEAN_PATH": str(output / "objects") + os.pathsep + str(library)')&&tool.includes('not (library / "P196").exists()'));
 ck("full-source-before-after",tool.includes('before = project_inventory(root, manifest)')&&tool.includes('after = project_inventory(root, manifest)')&&tool.includes('receipt["source_unchanged"] = after == before'));
 ck("runtime-before-after",tool.includes('runtime_after == runtime_before')&&tool.includes('library_after == library_before'));
 ck("fresh-output-identity",tool.includes('need(objects == produced_objects, "Native objects changed after creation")'));
 ck("exact-default-checker-argv",tool.includes('[str(checker), row["module"]]')&&!tool.includes('"--fresh"')&&!tool.includes('"--trust"'));
 ck("same-compile-and-audit-flags",(tool.match(/\[str\(lean\), \*FLAGS, "-o"/g)||[]).length===2);
 ck("source-declared-limits",["(8 * GIB, 8 * GIB)","(64 * MIB, 64 * MIB)","(cpu, cpu + 1)","STREAM_LIMIT = 4 * MIB","FILE_WALL = 1200","TERM_SECONDS = 10","REAP_SECONDS = 5","OBJECT_TOTAL_LIMIT = 2 * GIB","LIBRARY_TOTAL_LIMIT = 4 * GIB"].every(x=>tool.includes(x)));
 ck("separate-stream-pipes",tool.includes("stdout=subprocess.PIPE, stderr=subprocess.PIPE")&&tool.includes('observed = {"stdout": 0, "stderr": 0}'));
 ck("overflow-is-failure",tool.includes('if observed[name] > STREAM_LIMIT:')&&tool.includes('record["complete_streams"] = not select.get_map() and not record["overflow"]')&&tool.includes('and not record["overflow"]'));
 ck("timeout-before-success-break",tool.indexOf('if now - start >= wall:')<tool.indexOf('if proc.poll() is not None and not select.get_map():'));
 ck("cleanup-single-deadline",tool.includes("until = min(term_at + TERM_SECONDS + REAP_SECONDS, kill_at + REAP_SECONDS)")&&!tool.includes("wait(timeout=REAP_SECONDS)"));
 ck("nonzero-status-on-failure",tool.includes('return 0 if receipt["passed"] else 1')&&tool.includes('raise SystemExit(main())'));
 ck("terminal-input-boundaries-required",tool.includes('["source_unchanged", "runtime_unchanged", "library_unchanged"]'));
 ck("explicit52outputs41commands",tool.includes('len(receipt["commands"]) == 41 and len(objects) == 52'));
 ck("axiom-set-exact",tool.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}')&&tool.includes('set(names) <= ALLOWED_AXIOMS')&&tool.includes('len(groups) + empty == expected'));
 const root=project.root;
 const normalize=p=>{const out=[];for(const x of p.split("/")){if(x==="."||x==="")continue;if(x==="..")out.pop();else out.push(x);}return out.join("/");};
 const links=[];
 for(const [origin,raw]of [[root+"/README.md",files["README.md"].complete_utf8],["docs/OPEN_PROBLEMS.md",backlog.forward[0].after]]){
  for(const match of raw.matchAll(/\[[^\]]*\]\(([^)]+)\)/g)){
   const href=match[1];if(/^[a-z]+:/.test(href))continue;const [path,anchor]=href.split("#"),target=normalize(origin.slice(0,origin.lastIndexOf("/")+1)+path);
   ck("introduced-link/"+origin+"/"+href,target==="docs/OPEN_PROBLEMS.md"||target.startsWith(root+"/")&&!!files[target.slice(root.length+1)]);
   if(anchor)ck("introduced-link-anchor/"+anchor,target==="docs/OPEN_PROBLEMS.md"&&anchor==="authoritative-obligation-table"&&backlog.after.complete_utf8.includes("## Authoritative obligation table"));
   links.push({origin,href,target,anchor:anchor||null});
  }
 }
 ck("README-execution-pending",files["README.md"].complete_utf8.includes("prepared but unrun")&&files["README.md"].complete_utf8.includes("No execution of this entrypoint"));
 ck("README-legacy-alias-forbidden",files["README.md"].complete_utf8.includes("No executable Agent104 alias"));
 ck("README-historical-unboundary",files["README.md"].complete_utf8.includes("original-29 unbound and P196 undecided"));
 const parseAxioms=text=>{const groups=[...text.matchAll(/depends on axioms:\s*\[([^\]]*)\]/gs)].map(m=>m[1]),empty=[...text.matchAll(/does not depend on any axioms/g)].length,names=[...new Set(groups.flatMap(g=>g.split(",").map(x=>x.trim()).filter(Boolean)))].sort();return{count:groups.length+empty,names};};
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]),model=(name,pass,scope)=>{const r={name,pass:!!pass,qualification:scope};models.push(r);ck("qualified-JS-model/"+name,pass);};
 model("stream-empty",0<=4194304,"Arithmetic model only, not Python execution");
 model("stream-exact-cap",4194304<=4194304,"Arithmetic model only, not Python execution");
 model("stream-cap-plus-one",4194305>4194304,"Arithmetic model only, not Python execution");
 model("zero-exit-only",[0,1,-9].map(x=>x===0).join(",")==="true,false,false","Predicate model only");
 model("wall-boundary",[1199.99,1200,1200.01].map(x=>x>=1200).join(",")==="false,true,true","Deadline arithmetic only");
 model("cleanup-bound",Math.min(100+10+5,110+5)===115&&Math.min(100+10+5,112+5)===115,"Single cleanup deadline arithmetic only");
 for(const [name,text,expected,valid]of [
  ["allowed-wrapped","'x' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n",1,true],
  ["empty","'x' does not depend on any axioms\n",1,true],
  ["forbidden","'x' depends on axioms: [sorryAx]\n",1,false],
  ["missing-report","",1,false]
 ]){const parsed=parseAxioms(text),ok=parsed.count===expected&&parsed.names.every(x=>allowed.has(x));model("axioms-"+name,ok===valid,"Exact grammar source model, not a Lean run");}
 const historicalParser=[];
 for(const actual of historicalActuals){
  for(const result of actual.doc.results||[]){
   if(!["compile","full_imported_audit"].includes(result.kind))continue;
   const expected=(result.axiom_reports||[]).length;
   if(typeof result.stdout!=="string"||expected===0)continue;
   const parsed=parseAxioms(result.stdout);
   ck("saved-historical-stdout-grammar/"+actual.pin.git_blob+"/"+result.id,parsed.count===expected&&parsed.names.every(x=>allowed.has(x)));
   historicalParser.push({actual:actual.pin,command:result.id,kind:result.kind,reports:parsed.count,scope:"Saved historical stdout parsing only; no new Lean execution"});
  }
 }
 for(const pair of overlay.raw_directory_pairs){
  ck("complete-predicted-raw-tree/"+pair.path,T(H,pair.after.entries).sha===pair.after.tree);
  if(pair.before)ck("complete-before-raw-tree/"+pair.path,T(H,pair.before.entries).sha===pair.before.tree);
 }
 ck("overlay-all-checks",overlay.checks.every(x=>x.pass));
 ck("exact57ops56A1M",overlay.operations.length===57&&overlay.counts.additions===56&&overlay.counts.modifications===1&&overlay.counts.deletions===0);
 for(const op of overlay.operations){
  const f=op.path==="docs/OPEN_PROBLEMS.md"?{identity:backlog.after.identity}:files[op.path.slice(root.length+1)];
  ck("all-current-physical-leaves/"+op.path,!!f&&same({bytes:op.after.bytes,sha256:op.after.sha256,git_blob:op.after.sha},f.identity));
 }
 ck("exact-parent-order",eq(overlay.ordered_parents,["50e559037ac17fb49343a0d35ec6447c672e143e","1e1d05bc35b5827abe40bb4c1e04b8230c880ba2"]));
 ck("actual-candidate-inert",overlay.candidate.commit===null&&overlay.scope.native_runtime===null);
 ck("derived-not-measured-census",overlay.counts.derived_files===41877&&overlay.counts.fresh_census===false);
 return{schema:"p196.Main38.complete-source-checks.v1",status:"PASS_STATIC_SOURCE_ONLY",checks,qualified_models:models,introduced_links:links,saved_historical_parser_checks:historicalParser,source_check_count:checks.length,overlay_checks:overlay.checks.length,original_path_checks:originalProof.checks.length,Python_executions:0,native_executions:0,fresh_build:null,fresh_replay:null,fresh_audit:null,main_or_ref_changes:0,qualification:"Author-side complete byte, provenance, source and typed-tree checks. The new Python entrypoint has not been parsed or executed by Python and requires independent review and a fresh authorized run."};
};