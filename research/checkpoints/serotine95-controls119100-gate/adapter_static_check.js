// Pure V8 static integrity validator. Inputs are exact immutable controller/source/evidence bytes; no Python, Lean, checker or workflow is run. Independent mathematical review is consumed unchanged.
function reviewControl4Adapter(H,enc,baseline,candidate,deltas,workflow,scope,closure,intake,originalTar,source,audit,provider,reviewRaw){
 const checks=[];function check(name,passed,details){checks.push({name,passed:!!passed,...(details===undefined?{}:{details})});}
 const sha=s=>H.sha256(enc(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("exact reviewed Head117 controller baseline",sha(baseline)==="7033b880b434b7c720c8d7602958e3cafac1917af5627b5707f35f6ac26a404a");
 let reconstructed=baseline;for(const d of deltas){check("exact delta multiplicity: "+d.label,reconstructed.split(d.old).length-1===d.occurrences);reconstructed=reconstructed.split(d.old).join(d.new);}
 check("complete controller equals explicit ordered delta",reconstructed===candidate);
 const section=(s,start,end)=>s.slice(s.indexOf(start),s.indexOf(end,s.indexOf(start)));
 check("original Foundation/Prefix restoration byte-identical",section(candidate,"def restore_original_imports(","def restore_original_temporal(")===section(baseline,"def restore_original_imports(","def prepare():"));
 let nativeExpected=section(baseline,"def native_limits():","def collect():");
 nativeExpected=nativeExpected.replaceAll("R95_HEAD117","R95_CONTROLS119100").replace('self.bound["old_module_count"]==2 and len(self.bound["dependencies"])==2','self.bound["old_module_count"]==3 and len(self.bound["dependencies"])==3').replace('"endpoint_count":3,"explicit_imported_types":3','"endpoint_count":4,"explicit_imported_types":4').replace('"old_source_object_files_unchanged":4','"old_source_object_files_unchanged":6');
 check("native engine identical except labels and exact scope counts",section(candidate,"def native_limits():","def collect():")===nativeExpected);
 check("unchanged original runtime provider",sha(provider)==="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59");
 check("one fixed new target and four endpoints",scope.targets.length===1&&scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.targets[0].endpoints.length===4);
 check("three old dependencies, six context files",scope.old_module_count===3&&closure.project_module_count===3&&closure.modules.length===3&&closure.project_order.length===3&&candidate.includes('"source_object_files":6,"lake_trace_synthesized":False'));
 check("no pending119 dependency",eq(scope.pending119_dependencies,[])&&eq(closure.project_order,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Agent119EightFamilies.TemporalResidues"]));
 check("frozen mathematical source exact",sha(source)==="21813ac0869d0da0baffade52945191c49d6c4913367f7b7cd788689c7300714"&&scope.targets[0].source_sha256===sha(source)&&scope.targets[0].source_bytes===enc(source).length);
 check("frozen expanded audit exact",sha(audit)==="f63c731dc26c7beae0b3a960e84af1a08c3fbc4dc183fe52802fbcbbc03713ff"&&scope.targets[0].audit_sha256===sha(audit)&&scope.targets[0].audit_bytes===enc(audit).length);
 check("full public endpoint/audit exact scope",eq([...source.matchAll(/^theorem (\w+)/gm)].map(m=>scope.targets[0].module+"."+m[1]),scope.targets[0].endpoints)&&(audit.match(/^example\b/gm)||[]).length===4&&(audit.match(/^#print axioms /gm)||[]).length===4);
 check("unfrozen, inactive, fail-closed source-review slot",scope.status==="UNFROZEN"&&scope.activation_base===null&&candidate.includes('assert scope["status"]=="FROZEN"')&&candidate.includes('assert scope["source_api_review"]=="SOURCE_API_PASS_NATIVE_PENDING"'));
 check("three actual native stages only",candidate.includes('assert len(self.receipts)==3 and len(self.accepted)==1')&&candidate.includes('"strict_compilations":1,"official_same_object_replays":1,"native_processes":3'));
 check("one CPU, 8GiB, aggregate1200s",workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200')&&workflow.includes('ulimit -v 8388608')&&workflow.includes('ulimit -t 1200')&&candidate.includes("CAP=8*1024**3\nBUDGET=1200"));
 check("unchanged strict flags and allowed axioms",candidate.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&candidate.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
 check("full original failure evidence and both uploads",candidate.includes('record("phase-"+command+"-failure.json"')&&candidate.includes('record("stages/"+name+".json",receipt)')&&(workflow.match(/if: always\(\)/g)||[]).length===3&&workflow.includes("include-hidden-files: true"));
 check("separate standalone context prohibits trace and ledger",candidate.includes('assert not list(CONTEXT.rglob("*.trace"))')&&candidate.includes('assert not list(CONTEXT.rglob("kernel-replay-ok.json"))')&&candidate.includes('"trace":None,"canonical_replay_key":None'));
 const t=intake.temporal,a=t.archive,files=originalTar.entries,manifest=JSON.parse(H.decodeUtf8(files[a.manifest_member]));
 check("original Temporal archive all85 files",Object.keys(files).length===a.original_members&&a.original_members===85);
 check("original complete manifest hash and length",files[a.manifest_member].length===a.manifest_bytes&&H.sha256(files[a.manifest_member])===a.manifest_sha256);
 check("all84 original member names match manifest",eq(Object.keys(manifest.files).sort(),Object.keys(files).filter(n=>n!==a.manifest_member).sort()));
 for(const [n,p]of Object.entries(manifest.files))check("original manifest digest "+n,H.sha256(files[n])===p);
 const parsed=n=>JSON.parse(H.decodeUtf8(files[n])),receipt=parsed(t.acceptance_member),row=closure.modules[2];
 check("original canonical receipt is genuine exact bytes",H.sha256(files[t.acceptance_member])===t.acceptance_sha256&&receipt.status===t.acceptance_status&&receipt.source_commit===a.source_commit&&receipt.module===row.module&&receipt.source_git_blob_sha===t.source_git_blob);
 check("original enclosing failed report retained honestly",parsed("r95-consumers-verification.json").status===t.original_consumer_report_status&&t.original_consumer_report_status==="failed"&&parsed("r95-consumers-verification.json").source_commit===a.source_commit);
 check("no original mathematical credit or type change",receipt.new_mathematical_credit===0&&receipt.ledger_manually_changed===false&&receipt.declaration_types_changed===false);
 check("exact original accepted endpoint axioms",eq(receipt.observed_axioms,t.original_observed_axioms)&&Object.values(receipt.observed_axioms).every(x=>x.every(a=>["propext","Quot.sound"].includes(a))));
 for(const [n,p]of Object.entries(t.files))check("Temporal source or original companion "+n,files[n].length===p.bytes&&H.sha256(files[n])===p.sha256);
 check("source and all seven companion pins equal actual original receipt",eq(t.files,receipt.files)&&Object.keys(t.files).length===8);
 check("restored repaired Temporal source imports only Foundation",eq(H.decodeUtf8(files[row.source_member]).split(/\n/).filter(l=>/^import /.test(l)),["import P196.Foundations.LychrelDigitSums"]));
 for(const role of ["source","object","trace"])check("actual original Temporal "+role+" binding",files[row[role+"_member"]].length===row[role+"_bytes"]&&H.sha256(files[row[role+"_member"]])===row[role+"_sha256"]&&receipt[role+"_sha256"]===row[role+"_sha256"]);
 const tc=enc("leanprover/lean4:v4.19.0"),ob=files[row.object_member],tr=files[row.trace_member],cat=new Uint8Array(tc.length+ob.length+tr.length);cat.set(tc);cat.set(ob,tc.length);cat.set(tr,tc.length+ob.length);
 check("original canonical key independently matches original object/trace",H.sha256(cat)===receipt.actual_replay_key&&receipt.actual_replay_key===row.original_accepted_key&&receipt.actual_replay_key===t.original_accepted_key);
 for(const s of t.stages){
   for(const role of ["receipt","log","started"])check("unchanged original stage member "+s[role+"_member"],H.sha256(files[s[role+"_member"]])===s[role+"_sha256"]);
   const r=parsed(s.receipt_member);check("genuine successful original stage "+s.name,r.returncode===0&&r.timeout===false&&r.interrupted===false&&eq(r.command,s.command)&&r.cwd===s.cwd&&r.log_sha256===s.log_sha256);
 }
 const originalImports=parsed(t.import_context_member);
 check("exact authentic original Temporal import context",H.sha256(files[t.import_context_member])===t.import_context_sha256&&originalImports.status==="PASS"&&originalImports.head===a.source_commit);
 check("same original92 context and genuine Temporal acceptance",originalImports.archive_sha256===intake.archive.sha256&&originalImports.original_source_commit===intake.archive.source_commit&&originalImports.source_count===5&&originalImports.companion_count===35&&originalImports.temporal_native_verification_performed===true&&originalImports.temporal_acceptance_sha256===t.acceptance_sha256&&originalImports.ledger_generated===false);
 for(const dependency of closure.modules){
  check("original context canonical key "+dependency.module,originalImports.accepted_keys[dependency.module]===dependency.original_accepted_key);
  check("original context source declaration "+dependency.module,parsed("r95-consumers-verification.json").source_modules_sha256[dependency.module]===dependency.source_sha256);
  for(const role of ["source","object","trace"]){
   const name=dependency[role+"_member"].replace(/^actual-files\//,"");
   check("original accepted context "+role+" "+dependency.module,eq(originalImports.files[name],{bytes:dependency[role+"_bytes"],sha256:dependency[role+"_sha256"]}));
  }
 }
 const checker=parsed(t.checker_member);
 check("authentic checker receipt matches unchanged runtime",H.sha256(files[t.checker_member])===t.checker_sha256&&checker.source_commit===closure.runtime.checker_commit&&checker.executable_sha256===closure.toolchain.checker.sha256&&checker.toolchain==="leanprover/lean4:v4.19.0");
 check("original ledger bytes unchanged and no Temporal key",H.sha256(files[t.ledger_member])===t.ledger_sha256&&receipt.ledger_original_sha256===t.ledger_sha256&&Object.keys(parsed(t.ledger_member)).length===2&&!Object.hasOwn(parsed(t.ledger_member),row.module));
 check("actual original strict audit source exact",H.sha256(files[t.actual_original_audit_source.member])===t.actual_original_audit_source.sha256);
 const helper=section(candidate,"def restore_original_temporal(","def prepare():");
 check("Temporal helper starts no subprocess",!/(subprocess|Popen|NativeGate|\.stage\(|provider\.|\.execute\()/.test(helper));
 check("Temporal original provenance not relabeled standalone",helper.includes('"canonical_provenance_reinterpreted_as_standalone":False')&&helper.includes('"status":"REUSED_ORIGINAL_CANONICAL_TEMPORAL_ACCEPTANCE"'));
 check("same original2 restoration plus exact Temporal, no f9 import",candidate.includes('old=restore_original_imports(original_two,intake)')&&candidate.includes('old.update(restore_original_temporal(closure,intake))')&&candidate.includes('assert set(old)=={FOUNDATION,PREFIX,TEMPORAL}'));
 if(scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING"){
  const r=JSON.parse(reviewRaw),pin=scope.original_source_review,target=scope.targets[0];
  check("authentic independent review bytes and hash",enc(reviewRaw).length===pin.bytes&&sha(reviewRaw)===pin.sha256);
  check("authentic independent review exact original commit/blob",pin.commit==="b19a0239340eb9a3bc8381553a593420e0cd532d"&&pin.git_blob==="2902517fe35a9256b1f17d02a363675b80ab2df8"&&pin.sha256==="60394cd2bfb762afb155af7e72f7058d978b5a2fd6761eae6413400238c39fa3");
  check("independent review status and exact source packet",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===scope.source_commit&&r.module===target.module&&eq(r.pending119_imports,[]));
  for(const role of ["source","audit"])check("independent review "+role+" pins",r[role].bytes===target[role+"_bytes"]&&r[role].sha256===target[role+"_sha256"]&&r[role].git_blob_sha1===target[role+"_git_blob"]);
  check("source review bound without reperforming mathematical review",pin.new_review_required===false&&pin.review_owner==="root/gate_prepare");
 }
 return {schema:"p196-r126-control4-adapter-static-v1",status:checks.every(x=>x.passed)?"STATIC_ORIGINAL_INPUT_AND_DELTA_PASS_NATIVE_UNEXECUTED":"STATIC_REVIEW_FAILED",check_count:checks.length,checks,failures:checks.filter(c=>!c.passed),python_syntax_executed:false,native_commands_executed:0,mathematical_source_changed:false,active_workflow_ref_main_changed:false,source_review_pending:scope.source_api_review!=="SOURCE_API_PASS_NATIVE_PENDING"};
}
