export function run(I) {
 const pin=new Function(I.integrity_source+";return pin;")();
 const checks=[]; const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canonical=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canonical):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]))):x;
 const equal=(a,b)=>eq(canonical(a),canonical(b));
 const core=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
 const hex=(s,n)=>typeof s==="string"&&new RegExp("^[a-f0-9]{"+n+"}$").test(s);
 const valid=p=>p&&Number.isInteger(p.bytes)&&p.bytes>0&&hex(p.sha256,64)&&hex(p.git_blob??p.blob,40);
 const expected={
  "original_runner": "d845cd584d1dc174e5c2d4e54bb2c4612d1d83c7",
  "original_candidate_runner": "4342a742eda19306cb8c909ce9f9b3675c200f54",
  "selected_runner": "a0230becf86c9a92aac53e3724c9c8a734aeb204",
  "original_candidate_workflow": "63e620c53689f929dd13f6cfb3907d4edd09a518",
  "selected_workflow": "b018f89df2bff046ea3e186deba596fc274a7cb9",
  "original_candidate_activation": "772573d7914b79453af92e7d79a248ebe2a670a3",
  "selected_activation": "924d298bdba2b40c8975ebcf58c69eac0a034a08",
  "correction": "28ffab8dcc32a8e826b8cc716c6611d84189edd5",
  "closure": "37031d44789d405567b2a497a11a42dba8e04271",
  "custody": "eb23508c8fe7476b186c954bba25dacaf346214d",
  "aliases": "9662a36e76a7835b53317ef50a1da4cfb2dc0ef0",
  "targets": "92ea86d7a86df4e3a75ba514aad02581a2cea23f",
  "target_descriptor": "9974a21c6d9e23cc256ee27028457b9f2f27420c",
  "target_prepass": "4d65663e7ef4505e9785bf9bdd6f72c3d32a98af",
  "source_review": "e72b1d6454bf63e1a68f2a65c7b97e9357fabafe"
};
 for(const [key,id]of Object.entries(expected)){const f=I.files[key],got=pin(f.body);
  add("complete exact input: "+key,got.blob===id&&equal(got,f.pin));}
 add("integrity implementation identity",pin(I.integrity_source).blob==="c7dcb20debc24beb27582cf4915ddbb644453bbd");
 const body=k=>I.files[k].body,json=k=>JSON.parse(body(k));
 const S=body("selected_runner"),O=body("original_runner"),OLD=body("original_candidate_runner"),W=body("selected_workflow");
 const A=json("selected_activation"),OA=json("original_candidate_activation"),D=json("correction"),C=json("closure"),P=json("custody"),T=json("targets"),AL=json("aliases");
 function section(text,name,indent){const re=new RegExp("^"+" ".repeat(indent)+"def "+name+"\\(","m"),m=re.exec(text);if(!m)return null;const start=m.index,after=text.indexOf("\n",start)+1,rest=text.slice(after),next=new RegExp("^ {0,"+indent+"}(?:def|class|if __name__)\\b","m").exec(rest);return text.slice(start,next?after+next.index:text.length);}
 const includes=(label,s,tokens)=>{for(const token of tokens)add(label+": "+token,s.includes(token));};
 const once=(s,x)=>s.split(x).length-1===1;
 let repaired=OLD;
 for(const [index,row]of D.exact_changes.entries()){add("repair unique old span "+index,once(repaired,row.before));repaired=repaired.replace(row.before,row.after);}
 add("exact four-edit forward repair",repaired===S);
 let inverse=S;for(const [index,row]of [...D.exact_changes].reverse().entries()){add("repair unique new span "+index,once(inverse,row.after));inverse=inverse.replace(row.after,row.before);}
 add("exact whole inverse restores original runner",inverse===OLD);
 add("repair record status and zero-native boundary",D.finding==="B3410-RESTORE-01"&&D.status==="SOURCE_LEVEL_REPAIR_NO_NATIVE_FAILURE_OBSERVED"&&D.native_actions===0);
 add("workflow only dependent runner hash substitution",body("original_candidate_workflow").split(I.files.original_candidate_runner.pin.sha256).join(I.files.selected_runner.pin.sha256)===W);
 const expectedA=JSON.parse(JSON.stringify(OA));expectedA.approved_runner_sha256=I.files.selected_runner.pin.sha256;expectedA.approved_workflow_sha256=I.files.selected_workflow.pin.sha256;
 add("activation only dependent runner/workflow hash substitutions",equal(expectedA,A));
 const free=["require","sha_bytes","fingerprint","bind_raw","bind_file","atomic_json","exact_write","unique_json","seconds","safe_member","git_blob_sha1","module_path","parse_queries","emit_leaf_failure_excerpt"];
 const methods=["remaining","check_lease","download","native_environment","stop_group","stage","fetch_source"];
 for(const [indent,names]of [[0,free],[4,methods]])for(const name of names){const a=section(O,name,indent),b=section(S,name,indent);add("healthy257 literal function body: "+name,!!a&&!!b&&a.trimEnd()===b.trimEnd());}
 add("fixed target array preserved",equal(JSON.parse(S.slice(S.indexOf("TARGETS = ")+10,S.indexOf("\nSTANDARD_PINS =")).replace(/\bFalse\b/g,"false").replace(/\bTrue\b/g,"true").replace(/\bNone\b/g,"null")),T));
 add("one exact target",T.length===1&&T[0].module==="P196.Direct196Overflow.BThreeFourTenSaturated");
 add("reused complete target prepass only",json("target_prepass").finding_count===0&&json("target_prepass").full_controller_review_complete===false);
 add("selected source and audit are frozen original",T[0].source_git_sha1==="a2c2e667cbc7f03915fe482694ceb6036cebd7ac"&&T[0].audit_git_sha1==="89d723ed818acb749f5918f31e11b6935b0881ea");
 add("imported audit frozen",T[0].imported_axiom_git_sha1==="da6b58d6714aaf9c56acdfeaae3487d5879e157c");
 add("declared query counts 5/0/5/5",equal([T[0].source_queries.length,0,T[0].imported_axiom_queries.length,T[0].audit_queries.length],[5,0,5,5])&&T[0].literal_declarations===5);
 add("disabled candidate remains disabled",A.enabled===false&&A.status==="DISABLED_CURRENT_CONTROL_REVIEW_AND_ACTUAL_OWNER797_CLAIM_REQUIRED");
 for(const key of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])add("unclaimed activation field: "+key,A[key]===null);
 add("disabled dedup fields stay false",["selected_target_scope_checked","no_other_selected_target_launch_active","no_observed_selected_target_acceptance"].every(k=>A.deduplication[k]===false));
 add("bound source review",equal(A.current_source_review_pin,[I.files.source_review.pin.bytes,I.files.source_review.pin.sha256]));
 add("bound exact closure",equal(A.closed_manifest_pin,[I.files.closure.pin.bytes,I.files.closure.pin.sha256]));
 add("bound exact custody",A.physical_custody_sha256===I.files.custody.pin.sha256&&A.source_plan===I.files.custody.pin.blob);
 add("selected script and raw workflow identity join",A.approved_runner_sha256===I.files.selected_runner.pin.sha256&&A.approved_workflow_sha256===I.files.selected_workflow.pin.sha256&&W.includes(I.files.selected_runner.pin.sha256));
 add("single target activation scope",equal(A.target_order,T.map(t=>t.module))&&A.maximum_new_targets===1);
 add("exact proposed resource limits",equal(A.limits,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&A.runner_budget_seconds===750);
 add("new official-source runtime qualification explicit",A.new_route===true&&A.historical_runtime.entry_count===4617&&A.historical_runtime.stage_seconds===1200&&A.fresh_runtime.standard_files===1471&&A.fresh_runtime.total_expected_bindings===1476&&A.fresh_runtime.stage_seconds===600&&A.fresh_runtime.historical_checker_binary_equality_required===false&&A.fresh_runtime.actual_runtime_overlap===null);
 add("official checker source fixed",A.fresh_runtime.official_checker_source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
 add("unknown historical cost retained",A.prior_accounting.prior_consumed_seconds===null&&A.prior_accounting.all_research_seconds===null&&A.prior_accounting.original30107_status==="UNKNOWN_NOT_REPEATED"&&A.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED"&&A.prior_accounting.selected_known_lower_bound_seconds==="1200.193038010");
 add("zero provider actions asserted",equal(A.provider_restoration,{mode:"EXACT_ACCEPTED_SOURCE_AND_OBJECT_BYTES_ONLY",accepted_modules:129,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 add("four required actions",equal(A.required_leaf_actions,["compile","default_replay","imported_axiom_audit","full_literal_audit"]));


 const graph=P.graph,providerNames=Object.keys(P.providers),target=T[0].module;
 add("129 accepted and no pending providers",P.accepted_provider_count===129&&P.pending_provider_count===0&&providerNames.length===129&&P.node_count===130&&equal(P.standard_runtime_roots,["Lean","Std"]));
 add("transport exact set and target",C.provider_count===129&&C.module===target&&C.rows.length===129&&new Set(C.rows.map(r=>r.module)).size===129&&equal(C.rows.map(r=>r.module).sort(),providerNames.slice().sort()));
 const selectedLiteral=JSON.parse(S.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);add("runner provider set exactly custody",equal(selectedLiteral.slice().sort(),providerNames.slice().sort()));
 add("graph node set exactly selected",equal(Object.keys(graph).sort(),[...providerNames,target].sort()));
 add("valid 130-node order",P.topological_order.length===130&&new Set(P.topological_order).size===130&&equal([...P.topological_order].sort(),Object.keys(graph).sort()));
 const pos=Object.fromEntries(P.topological_order.map((v,i)=>[v,i])),std=new Set(["Lean","Std"]);
 add("graph actual target imports",equal(graph[target],T[0].source_imports));
 add("transport topological provider order literal",equal(C.topological_order,P.topological_order.filter(m=>m!==target)));
 let totalEdges=0,providerEdges=0;for(const [name,deps]of Object.entries(graph)){
  add("graph import record: "+name,equal(deps,name===target?T[0].source_imports:P.providers[name].imports));
  add("graph prior-provider resolution: "+name,deps.every(d=>std.has(d)||(d in pos&&pos[d]<pos[name])));
  totalEdges+=deps.filter(d=>!std.has(d)).length;if(name!==target)providerEdges+=deps.filter(d=>!std.has(d)).length;
 }
 const seen=new Set;function visit(m){if(std.has(m)||seen.has(m))return;seen.add(m);for(const d of graph[m]??[])visit(d);}visit(target);
 add("minimal transitive graph",equal([...seen].sort(),Object.keys(graph).sort()));
 add("197 provider and 200 complete project edges",providerEdges===197&&totalEdges===200);
 const physical=new Map(C.physical_git_inputs.map(p=>[p.pin.git_blob,p]));
 add("exact 90 distinct physical metadata pins",physical.size===90&&C.physical_git_inputs.length===90);
 const alias=new Map(AL.entries.map(e=>[e.sha,e]));
 add("90 exact carrier aliases, no new physical-availability claim",alias.size===90&&AL.entries.length===90&&C.authority_policy.receiver_current_availability_established===false);
 for(const [id,x]of physical){const a=alias.get(id);
  add("carrier full raw pin shape: "+id,valid(x.pin)&&x.pin.bytes<=16*1024**2);
  add("alias mode/path/type/fullpin: "+id,!!a&&a.mode==="100644"&&a.type==="blob"&&a.path==="carriers/git/"+id+".bin"&&equal(core(a.expected_pin),core(x.pin)));
 }
 const routeKinds={},codecKinds={};let sourceTotal=0,objectTotal=0;
 const safePath=p=>typeof p==="string"&&!p.startsWith("/")&&!p.split("/").includes("..")&&!p.includes("\\");
 function routeOK(route,raw,kind){
  if(!route||!valid(raw))return false;
  if(route.kind==="git_utf8_blob")return physical.has(route.physical.git_blob)&&equal(core(route.physical),core(raw));
  if(route.kind==="ordinary_git_file")return route.repository==="taco-jpg/p196-algorithm"&&route.ref==="01d0d35da774b830313f7a4b0f15cb5c2c220a06"&&safePath(route.path)&&route.path.startsWith("research/checkpoints/direct196-5c8c/m203-original-object-routes/")&&equal(core(route.raw_pin),core(raw));
  if(route.kind==="actions_artifact_member")return route.archive==="original334_actions"&&safePath(route.member)&&equal(core(route.raw_pin),core(raw));
  if(route.kind==="accepted_zip_member")return ["349","1018"].includes(route.archive)&&safePath(route.member)&&equal(core(route.raw_pin),core(raw));
  if(route.kind==="historical_encoded_object")return kind==="object"&&["base64-gzip","concat-base64-gzip","json-zlib-base64-file","json-zlib-base64-payload"].includes(route.codec)&&Array.isArray(route.physical)&&route.physical.length>=1&&route.physical.length<=128&&route.physical.every(p=>physical.has(p.git_blob)&&equal(core(p),core(physical.get(p.git_blob).pin)))&&equal(core(route.raw_pin),core(raw));
  return false;
 }
 for(const r of C.rows){const selected=P.providers[r.module],prefix=r.module.replaceAll(".","/");
  add("literal complete provider authority row: "+r.module,equal(r.selected_record,selected));
  add("literal source/object/import triple: "+r.module,equal(core(r.raw_source),core(selected.source))&&equal(core(r.raw_object),core(selected.object))&&equal(r.imports,selected.imports));
  add("full hierarchical owned destinations: "+r.module,r.destination.source.endsWith(prefix+".lean")&&r.destination.object.endsWith(prefix+".olean")&&safePath(r.destination.source)&&safePath(r.destination.object));
  add("exact selected source transport: "+r.module,routeOK(r.source_transport,r.raw_source,"source"));
  add("exact selected object transport: "+r.module,routeOK(r.object_transport,r.raw_object,"object"));
  add("retained authority and no new receiver claim: "+r.module,!!r.original_authority&&Object.keys(r.original_authority).length>0&&r.current_receiver_bytes_verified===false&&r.raw_source.bytes<=67108864&&r.raw_object.bytes<=67108864);
  sourceTotal+=r.raw_source.bytes;objectTotal+=r.raw_object.bytes;
  routeKinds[r.object_transport.kind]=(routeKinds[r.object_transport.kind]??0)+1;
  if(r.object_transport.codec)codecKinds[r.object_transport.codec]=(codecKinds[r.object_transport.codec]??0)+1;
  if(r.object_transport.codec==="json-zlib-base64-payload"){
   const rt=r.object_transport,ob=r.observed_member_receipt.object;
   add("RESTORE-01 selected encoded/compressed fallback exists: "+r.module,valid(rt.encoded||ob.observed_encoded)&&valid(rt.compressed||ob.observed_compressed));
  }
 }
 add("exact source/object raw totals",sourceTotal===1546751&&objectTotal===102177776&&sourceTotal===C.raw_totals.provider_sources&&objectTotal===C.raw_totals.provider_objects);
 add("route category partition",equal(routeKinds,{actions_artifact_member:84,historical_encoded_object:38,accepted_zip_member:2,ordinary_git_file:5}));
 add("codec category partition",equal(codecKinds,{"json-zlib-base64-file":10,"base64-gzip":6,"concat-base64-gzip":13,"json-zlib-base64-payload":9}));
 add("no historical gate upgrade",C.authority_policy.historical_fourth_gate_imputed===false&&C.authority_policy.extra_M203_qualification.git_blob==="3bb3262031d1ae872b89be6ac332344ad1f7dbb0");
 add("349 reproduction qualification preserved",C.authority_policy.original_qualification_counts.BYTE_IDENTICAL_POST_HOST_LOSS_FOUR_GATE_REPRODUCTION_NOT_A_NEW_ORIGINAL===1);
 const oldArchive=C.archives.original334_actions;
 add("fixed original Actions route",oldArchive.repository==="taco-jpg/p196-algorithm"&&oldArchive.run_id===52100455722&&oldArchive.run_attempt===1&&oldArchive.job_id===161099927304&&oldArchive.artifact_id===17973092001&&oldArchive.bytes===472674181&&oldArchive.sha256==="37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc"&&oldArchive.archive_get_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17973092001/zip");
 for(const key of ["349","1018"]){const a=C.archives[key];add("accepted ZIP full layer pins: "+key,valid(a.archive)&&a.archive.bytes<=4*1024**2&&a.parts.length>=1&&a.parts.length<=16&&a.parts.every(p=>physical.has(p.pin.git_blob)&&equal(core(p.pin),core(physical.get(p.pin.git_blob).pin))));}
 const pzero=C.rows.find(r=>r.module==="P196.Actual196TwoFourteenPZeroAOneObstruction");
 add("original RESTORE-01 trigger metadata retained",pzero.object_transport.encoded===null&&pzero.object_transport.compressed===null&&pzero.observed_member_receipt.object.observed_encoded.git_blob==="978802a795a33ddcef0e4fbbebc28d4b8bca9de8"&&pzero.observed_member_receipt.object.observed_compressed.git_blob==="a24b3424eea2e34e966ac56d6f82300b9fa2ce60");


 const V=section(S,"validate_activation",0),M=section(S,"main",0),EX=section(S,"execute",4),R=section(S,"restore_providers",4),F=section(S,"finalize",4),ST=section(S,"stage",4),DE=section(S,"decode_historical",4),AR=section(S,"original_actions_archive",4),PUB=section(S,"emit_public_admitted_evidence",0);
 includes("activation checks",V,[
  'activation["enabled"] is True','ROOT_APPROVED_DIRECT196_B3410_EXACT129_FOUR_GATES',
  'os.environ.get("GITHUB_EVENT_NAME") == "push"','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
  'activation["approved_runner_sha256"] == fingerprint(script_path)["sha256"]',
  'activation["maximum_new_targets"] == 1','task["owner"] == "bowen" and task["agentNumber"] == 797',
  'task["taskId"] == activation["approved_task_id"]','task["status"] == "active"',
  'task["resultEventId"] is None','int(time.time() * 1000) < task["expiresAt"]',
  'dedup["no_other_selected_target_launch_active"] is True','dedup["no_observed_selected_target_acceptance"] is True',
  '"current_control_review_pin"','"current_source_review_pin"','"permission": "actions:read"'
 ]);
 includes("prelaunch exact inputs",M,[
  'validate_activation(activation, Path(__file__).resolve())',
  'bind_raw(closure_raw, tuple(activation["closed_manifest_pin"])',
  'bind_raw(custody_raw, PHYSICAL_CUSTODY','git_blob_sha1(custody_raw) == PHYSICAL_CUSTODY_GIT',
  'bind_raw(review_raw, tuple(activation["current_control_review_pin"])',
  'bind_raw(source_review_raw, tuple(activation["current_source_review_pin"])',
  'validate_closed_manifest(closure, custody)','ACTIVATION_CONSUMED.json','FAILED_PREACTIVATION_NO_NATIVE'
 ]);
 add("all bindings precede Run construction",M.indexOf("bind_raw(source_review_raw")<M.indexOf("run = Run(")&&M.indexOf("validate_closed_manifest(")<M.indexOf("run = Run("));
 add("bootstrap starts whole 750-second charge",section(S,"__init__",4).includes('self.start_ns = bootstrap["started_monotonic_ns"]')&&S.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&S.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 add("fresh owned exclusive work root",section(S,"__init__",4).includes('self.work.mkdir(exist_ok=False)')&&W.includes('root.mkdir(exist_ok=False)'));
 includes("stage resource and rejection checks",ST,[
  "self.check_lease()","self.remaining() - FINAL_RESERVE_NS",'min(LIMITS["wall_seconds"] * 10**9, available)',
  "os.setsid()","os.sched_setaffinity(0, {self.cpu})","resource.RLIMIT_AS","resource.RLIMIT_STACK",
  "resource.RLIMIT_CPU, (600, 600)","resource.RLIMIT_FSIZE","os.wait4(proc.pid",
  '"SIGTERM"','"SIGKILL"','"SIGKILL_REMAINING_GROUP"','"protected_input_changed"',
  'row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600',
  '"FAILED_QUERY_VALIDATION"','parse_queries(log.read_bytes(), queries)','row["status"] = "PASS"'
 ]);
 add("native environment excludes token",!section(S,"native_environment",4).includes("TOKEN")&&section(S,"native_environment",4).includes('("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")'));
 add("exact six controlled calls with only four target proof stages",equal([...EX.matchAll(/self\.stage\([^\n]*,\s*"(tooling|leaf|provider)",\s*"([^"]+)"/g)].map(m=>[m[1],m[2]]),[["tooling","unpack"],["tooling","build_checker"],["leaf","compile"],["leaf","default_replay"],["leaf","imported_axiom_audit"],["leaf","full_literal_audit"]]));
 add("no provider stage in restoration",!R.includes("self.stage(")&&!section(S,"restore_one",4).includes("self.stage(")&&!DE.includes("self.stage("));
 includes("target strict source and audits",EX,[
  'raw.decode("utf-8", errors="strict")','spec[kind + "_commands"]','spec[kind + "_imports"]','spec["literal_declarations"]',
  'os.chmod(destination, 0o444)','"-j1", "-s65536", "-DElab.async=false"',
  '"-DwarningAsError=true", "-DautoImplicit=false"','module_path(module, ".olean")',
  '[*strict, "-o", str(target), spec["source_path"]]',
  '[str(checker), module]','spec["imported_axiom_path"]','spec["audit_path"]',
  'fingerprint(target) == pin','"FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED"'
 ]);
 add("acceptance prefix appended after four actions",EX.indexOf('component_verified_prefix"].append(module)')>EX.indexOf('"_full_literal_audit"'));
 includes("official runtime checks",EX,[
  '"/v4.19.0/lean-4.19.0-linux.tar.zst"'.slice(1,-1),
  'fingerprint(lean)["sha256"] == LEAN_SHA','libleanshared.so','libleanshared_1.so','libInit_shared.so',
  '"https://codeload.github.com/leanprover/lean4checker/tar.gz/" + CHECKER_REF',
  'parts[0] == "lean4checker-" + CHECKER_REF','not member.issym() and not member.islnk()',
  '"leanprover/lean4:v4.19.0"','"build", "Lean4Checker", "lean4checker"',
  'len(standard_pins) == 1471','len({row["path"] for row in observed_runtime}) == 1471',
  '"historical_checker_binary_equality_required": False','self.runtime_records = observed_runtime'
 ]);
 includes("final binding admission",F,[
  'for row in self.runtime_records:','for row in self.report["restored_accepted_objects"]:',
  'source_got != row["source_identity"]','got["permissions"] != 0o444',
  'self.report["runtime_inputs_unchanged"] is True',
  'len(self.report["restored_accepted_objects"]) == 129',
  'self.report["accepted_modules"] = list(prefix) if final_ok else []',
  '"FOURPASS_REJECTED_FINAL_INPUT_BINDINGS"','self.report["canonical_pool_admission"] = False'
 ]);
 includes("artifact exact and credential isolation",AR,[
  'self.check_lease()','"B3410_ACTIONS_TOKEN"','class NoRedirect','return None',
  '"Authorization": "Bearer " + token','parsed.scheme == "https"',
  'parsed.hostname.endswith(".blob.core.windows.net")','storage_request = urllib.request.Request(location, headers={',
  '"authorization_forwarded": False','"redirect_url_recorded": False',
  'count <= spec["bytes"] <= LIMITS["tooling_file_bytes"]',
  'count == spec["bytes"] and digest.hexdigest() == spec["sha256"]',
  'from None'
 ]);
 add("storage redirect request does not carry authorization",!AR.slice(AR.indexOf("storage_request ="),AR.indexOf("response = opener.open(storage_request")).includes("Authorization"));
 includes("selected ZIP bounds",section(S,"zip_member",4),[
  'len(matches) == 1','not entry.is_dir()','not (entry.flag_bits & 1)','not stat.S_ISLNK',
  'entry.file_size == pin["bytes"] <= LIMITS["output_file_bytes"]','inp.read(pin["bytes"] + 1)','bind_identity(raw, pin'
 ]);
 includes("decoder selected checks",DE,[
  'observed = row["observed_member_receipt"].get("object", {})',
  'route.get("encoded") or observed.get("observed_encoded")',
  'route.get("compressed") or observed.get("observed_compressed")',
  'require(isinstance(expected_pin, dict)','base64.b64decode(encoded, validate=True)',
  'zlib.decompressobj(31 if codec in ("base64-gzip", "concat-base64-gzip") else 15)',
  'decoder.decompress(compressed, expected + 1)',
  'decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data',
  'bind_identity(raw, row["raw_object"]'
 ]);
 add("fallback assigned before embedded comparison",DE.indexOf("observed =")<DE.indexOf("for key, expected_pin"));
 includes("physical alias exact bindings",section(S,"physical_carrier",4),[
  'os.environ["GITHUB_SHA"]','PACKET + "/carriers/git/" + key + ".bin"','bind_identity(raw, pin'
 ]);
 includes("workflow fixed scope",W,[
  "branches:\n      - main","paths:\n      - research/checkpoints/direct196-5c8c/b3410-hosted-native-adapter/ACTIVATION.json",
  "permissions:\n  actions: read","group: p196-direct196-b3410-single-root-custody",
  "cancel-in-progress: false","timeout-minutes: 14","timeout-minutes: 13",
  'os.environ["GITHUB_RUN_ATTEMPT"]=="1"',
  'assert hashlib.sha256(workflow).hexdigest()==activation["approved_workflow_sha256"]',
  'assert [len(body),hashlib.sha256(body).hexdigest()]==expected',
  "if: always()","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02",
  "compression-level: 0","retention-days: 90"
 ]);
 add("no ref write or dispatch permission in workflow",!/\bcontents:\s*write\b|\bactions:\s*write\b|workflow_dispatch|git push/.test(W));
 add("only exact Actions-read token declared",W.match(/secrets\.[A-Za-z0-9_]+/g)?.join(",")==="secrets.GITHUB_TOKEN");
 includes("bounded public evidence",PUB,[
  "O_NOFOLLOW","MAX_BUNDLE = 16 * 1024 * 1024","MAX_RECORD = 600000","RAW_CHUNK = 32768",
  "deadline = tt.monotonic() + 10","read_fixed","reject_credentials",
  'not (set(names) & set(provider_modules))','receipt["accepted_provider_stage_reruns_started"] == 0',
  'receipt["accepted_provider_replays_started"] == 0','receipt["accepted_source_recompilations_started"] == 0',
  'stage["status"] == "PASS"','stage["protected_unchanged"] is True',
  '"admitted_leaf_object"','"event": "BEGIN"','"event": "END"',
  'need(sum(map(len, lines)) <= MAX_BUNDLE)'
 ]);
 add("public exporter remains post-finalization",M.indexOf("complete = run.finalize()")<M.indexOf("emit_public_admitted_evidence("));
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196.b3410.disabled-controller-actual-checks.v1",status:failures.length?"CHECK_FINDINGS":"PASS_SOURCE_METADATA_ONLY",check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,failures,derived:{providers:providerNames.length,nodes:Object.keys(graph).length,provider_project_edges:providerEdges,total_project_edges:totalEdges,physical_carrier_metadata:physical.size,route_kinds:routeKinds,codecs:codecKinds,raw_source_bytes:sourceTotal,raw_object_bytes:objectTotal,leaf_query_counts:[5,0,5,5]},native_actions:0,python_execution:0,provider_actions:0,carrier_reads:0,object_reads:0,ref_actions:0};
}
