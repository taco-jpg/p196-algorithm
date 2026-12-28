function explicitArgs(t){let i=0,out=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function deepEq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>deepEq(v,b[i]));const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return deepEq(ka,kb)&&ka.every(k=>deepEq(a[k],b[k]));}
function checkParserReview(I,H){
 const checks=[],C=(group,id,pass)=>checks.push({group,id,pass:pass===true}),eq=deepEq,refs=new Map(I.references.map(r=>[r.alias,r]));
 const T=k=>{const r=refs.get(k);if(!r||typeof r.text!=="string")throw Error("Missing whole input "+k);return r.text;},J=k=>JSON.parse(T(k));
 const P=T("core/native_transcript_parser.cjs"),B=T("runtime/baseline_parser"),S=J("core/STATIC_INPUTS.json"),D=J("core/PARSER_DELTA.json"),K=J("core/PARSER_CONTRACT.json"),bind=J("bound/ACTUAL_PARSER_BINDING.json");
 const scope=J("runtime/scope"),types=J("runtime/full"),providers=J("runtime/providers"),controller=T("runtime/controller"),workflow=T("runtime/workflow"),inputTemplate=J("core/ACTUAL_INPUT_TEMPLATE.json");
 const contains=t=>P.includes(t);
 C("inputs","29 complete ordinary references",I.references.length===29&&refs.size===29);
 for(const r of I.references)C("inputs","whole input pin "+r.alias,eq(H(r.text),r.pin));
 C("inputs","source-only execution boundary",I.actual_parser_invocations===0&&I.synthetic_parser_invocations===0&&I.author_checker_reexecutions===0&&I.old_suite_reexecutions===0&&I.ordinary_boundary.includes("No original transcript"));
 const cm=J("metadata/core-meta"),nm=J("metadata/runtime-meta"),am=J("metadata/author-meta"),cd=J("metadata/core-diff"),ad=J("metadata/author-diff"),dir=J("metadata/directory"),finalDir=J("metadata/final-directory"),runtimeDir=J("metadata/runtime-directory");
 C("authority","actual parser core/tree",cm.sha===I.source_core&&cm.tree.sha===I.source_tree);
 C("authority","sole parser parent",eq(cm.parents.map(p=>p.sha),["399db5835690daa76e355a6991590a2d746ad9df"]));
 C("authority","actual corrected runtime/tree",nm.sha===I.native_source&&nm.tree.sha===I.native_tree&&I.native_source==="680e2620881dc58408a2f455e89d929e63eb0072");
 C("authority","native metadata author record exact",eq(J("core/AUTHOR_INPUTS.json").native_metadata,nm));
 C("authority","actual author final/tree",am.sha===I.author_final&&am.tree.sha===I.author_tree);
 C("authority","author sole parser parent",eq(am.parents.map(p=>p.sha),[I.source_core]));
 C("authority","additive binding source",bind.source_commit===I.source_core&&bind.source_tree===I.source_tree&&bind.source_parent===cm.parents[0].sha);
 C("authority","additive binding runtime",bind.native_source_commit===I.native_source&&bind.native_source_tree===I.native_tree);
 C("authority","binding exact parser/static pins",eq(bind.parser_pin,H(P))&&eq(bind.static_pin,H(T("core/STATIC_INPUTS.json"))));
 C("authority","all thirteen core files added",I.core_files.length===13&&cd.files.filter(f=>f.filename.startsWith(I.prefix+"/")).length===13&&cd.files.filter(f=>f.filename.startsWith(I.prefix+"/")).every(f=>f.status==="added"));
 C("authority","only two parser documentary additions",eq(ad.files.filter(f=>f.filename.startsWith(I.prefix+"/")).map(f=>[f.filename.slice(I.prefix.length+1),f.status]).sort(),[["ACTUAL_PARSER_BINDING.json","added"],["PUBLICATION_READBACK.json","added"]]));
 C("authority","fifteen current parser files",finalDir.length===15);
 for(const name of I.core_files){
  const r=refs.get("core/"+name),a=dir.find(f=>f.name===name),b=finalDir.find(f=>f.name===name),d=cd.files.find(f=>f.filename===I.prefix+"/"+name),claim=bind.actual_files.tree.find(f=>f.path===name);
  C("authority","actual complete current leaf "+name,!!a&&!!b&&!!d&&!!claim&&a.sha===r.pin.git_blob&&a.size===r.pin.bytes&&b.sha===a.sha&&b.size===a.size&&d.sha===a.sha&&claim.sha===a.sha&&claim.size===a.size);
 }
 for(const name of ["scope","full","controller","workflow","providers"]){
  const r=refs.get("runtime/"+name),leaf=runtimeDir.find(f=>f.path===r.path);
  C("authority","actual runtime input leaf "+name,!!leaf&&leaf.sha===r.pin.git_blob&&leaf.size===r.pin.bytes&&r.commit===I.native_source);
 }
 C("authority","provider body reuse explicit",refs.get("runtime/providers").body_read_at!==undefined&&refs.get("runtime/providers").actual_current_leaf.sha===H(T("runtime/providers")).git_blob);
 C("delta","exact baseline and current full pins",eq(H(B),D.baseline_pin)&&eq(H(P),D.current_pin));
 C("delta","ten declared exact frames",D.frames.length===10&&D.frames.reduce((n,f)=>n+f.count,0)===19);
 let forward=B;for(const f of D.frames){const n=forward.split(f.before).length-1;C("delta","forward occurrence "+f.label,n===f.count);forward=forward.split(f.before).join(f.after);}
 C("delta","whole current parser recovered",forward===P);
 let reverse=P;for(const f of [...D.frames].reverse()){const n=reverse.split(f.after).length-1;C("delta","inverse occurrence "+f.label,n===f.count);reverse=reverse.split(f.after).join(f.before);}
 C("delta","whole previous parser recovered",reverse===B);
 const generic=P.slice(0,P.indexOf("\n\n/* Fixed")),oldGeneric=B.slice(0,B.indexOf("\n\n/* Fixed"));
 C("delta","literal generic25151",generic===oldGeneric&&eq(H(generic),D.generic_pin)&&H(generic).bytes===25151&&eq(H(generic),K.generic_prefix_pin)&&eq(H(generic),bind.generic_pin));
 C("delta","only current wrapper exported",contains("module.exports = {\n  verifyNextThreeFifteenFourNativeTranscript,\n  NEXT_THREE_FIFTEEN_FOUR_STATIC_PIN,\n  NEXT_THREE_FIFTEEN_FOUR_BASELINE_PIN\n};")&&!contains("verifyNextFourNativeTranscript"));
 const expectedCounts={modules:3,endpoints:7,native_stages:9,retained_providers:126,prospective_modules:129};
 C("static","exact compiled static pin",contains("const NEXT_THREE_FIFTEEN_FOUR_STATIC_PIN = "+JSON.stringify(H(T("core/STATIC_INPUTS.json")))+";")&&eq(K.static_packet_pin,H(T("core/STATIC_INPUTS.json"))));
 C("static","exact static schema","p196-next-three-two-ten-fifteen-four-union126-parser-static-v1"===S.schema&&contains('fixed.schema === "'+S.schema+'"'));
 C("static","current runtime exact fixed source",S.source_core===I.native_source&&K.current_native_source===I.native_source&&contains('fixed.source_core === "'+I.native_source+'"'));
 C("static","exact cardinalities",eq(S.fixed_counts,expectedCounts)&&eq(K.fixed_counts,expectedCounts)&&contains("{modules:3,endpoints:7,native_stages:9,retained_providers:126,prospective_modules:129}"));
 C("static","complete exact scope",eq(S.scope_template,scope));
 C("static","complete exact type inventory",eq(S.fullTypes,types));
 C("static","three ordered modules",scope.targets.length===3&&types.modules.length===3&&eq(scope.targets.map(t=>t.module),types.modules.map(t=>t.module)));
 C("static","seven endpoints",scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===7&&scope.new_endpoint_count===7&&types.new_endpoint_count===7);
 C("static","scope precise nine stages126 retained",scope.new_module_count===3&&scope.new_native_stages===9&&scope.old_module_count===126);
 C("static","prepared source remains unarmed",scope.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&K.activation_ready===false&&K.acceptance_claimed===false);
 const expectedModules=["TwoTenFifteenFourReturnFrontier","TenFourThreeNineObstruction","TwoTenFifteenFourLowSecondSelection"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 C("static","exact chosen modules",eq(scope.targets.map(t=>t.module),expectedModules));
 for(let i=0;i<3;i++){
  const t=scope.targets[i],f=types.modules[i];
  C("interfaces","module order "+i,t.module===f.module&&eq(t.endpoints,f.endpoints)&&t.explicit_imported_types===t.endpoints.length);
  C("interfaces","current origin strings "+i,/^[0-9a-f]{40}$/.test(t.source_origin_commit)&&/^[0-9a-f]{40}$/.test(t.audit_origin_commit)&&t.source_or_audit_edited===false&&t.source_origin_path.endsWith(".lean.txt")&&t.audit_origin_path.endsWith(".lean.txt"));
  C("interfaces","source and audit complete pins "+i,t.source_bytes>0&&t.audit_bytes>0&&/^[0-9a-f]{64}$/.test(t.source_sha256)&&/^[0-9a-f]{64}$/.test(t.audit_sha256)&&/^[0-9a-f]{40}$/.test(t.source_git_blob)&&/^[0-9a-f]{40}$/.test(t.audit_git_blob));
  C("interfaces","axiom endpoint inventory "+i,eq(t.source_axiom_resolved_endpoints,t.endpoints)&&eq(t.audit_axiom_commands,t.endpoints));
  C("interfaces","import topology "+i,t.imports.every(m=>m==="Std"||Object.prototype.hasOwnProperty.call(S.expectedOldObjects,m)||expectedModules.slice(0,i).includes(m))&&new Set(t.imports).size===t.imports.length);
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
   C("interfaces",map+" exact endpoint keys "+i,eq(Object.keys(f[map]).sort(),[...t.endpoints].sort()));
  for(const e of t.endpoints){
   const raw=f.raw_public_types[e],args=explicitArgs(raw);
   C("interfaces","complete raw source/audit type "+e,typeof raw==="string"&&raw.length>0&&raw===f.raw_expanded_types[e]&&f.full_public_types[e]===raw.trim()&&f.full_expanded_types[e]===raw.trim());
   C("interfaces","complete explicit ordered caller "+e,eq(args,f.argument_order[e])&&eq(args,t.argument_order[e])&&args.length===f.explicit_argument_counts[e]&&args.length===t.explicit_argument_counts[e]);
  }
 }
 C("providers","complete selected126 metadata",providers.providers.length===126&&providers.provider_count===126&&Object.keys(S.expectedOldObjects).length===126&&eq(S.provider_union_pin,H(T("runtime/providers"))));
 C("providers","exact selected module keys",eq(Object.keys(S.expectedOldObjects).sort(),providers.providers.map(p=>p.module).sort()));
 for(const p of providers.providers)C("providers","exact old object identity "+p.module,eq(S.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256})&&p.object.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256)&&!expectedModules.includes(p.module));
 C("providers","Task19 and Task26 received metadata",["NongrowingReturnObstructions","FiveTwoNineReturnFrontier"].every(n=>providers.providers.some(p=>p.module.endsWith("."+n)&&p.source.received_commit==="e2fe3c8a3e3a7df406f3e9737accab00b4ecaa3c"&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT")));
 C("providers","no new target object promoted",expectedModules.every(m=>!Object.prototype.hasOwnProperty.call(S.expectedOldObjects,m)));
 C("providers","official checker exact accepted metadata",providers.providers.some(p=>p.acceptance?.record?.checker?.sha256===S.expectedCheckerSha256)&&S.expectedCheckerSha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 C("controller","complete current controller pin",eq(S.controller_pin,H(controller)));
 const start=controller.indexOf("    def stage("),re=/^    def [A-Za-z_]+\(/gm;re.lastIndex=start+1;const end=re.exec(controller).index,stage=controller.slice(start,end);
 C("controller","exact complete strict stage5290",eq(H(stage),S.native_stage_pin)&&H(stage).bytes===5290&&S.native_stage_pin.sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
 C("controller","same strict flags",controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&contains('const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];'));
 C("controller","native exact three stages per target",controller.includes('assert len(self.receipts)==9 and len(self.accepted)==3')&&controller.includes('"endpoint_count":7,"explicit_imported_types":7')&&controller.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 C("controller","literal stage marker",stage.includes('print("R95_HEAD117_STAGE "+json.dumps(')&&contains('const stagePrefix="R95_HEAD117_STAGE ",acceptPrefix="R95_HEAD117_MODULE_ACCEPTED ";'));
 C("controller","receipt serialization contract",controller.includes('put(EVIDENCE/relative(name),(json.dumps(value,indent=2,sort_keys=True)+"\\n").encode())')&&contains('hash(pythonRecord(receipt,event.decoded.numbers)+"\\n")'));
 C("workflow","workflow exact name",workflow.startsWith("name: "+S.expected_workflow_name+"\n"));
 C("workflow","job and active path",S.expected_job_name==="standalone"&&workflow.includes("\n  standalone:\n")&&controller.includes('WORKFLOW="'+S.expected_workflow_path+'"'));
 for(const [role,name] of Object.entries(S.expected_step_names))C("workflow","actual unique named step "+role,workflow.split("- name: "+name+"\n").length===2);
 C("workflow","named order",Object.values(S.expected_step_names).map(n=>workflow.indexOf("- name: "+n+"\n")).every((n,i,a)=>i===0||n>a[i-1]));
 C("workflow","original bundle member",S.transport_member==="r95-affine-nine-consumers-evidence.tar.gz"&&workflow.includes(S.transport_member)&&controller.includes('bundle=TEMP/"'+S.transport_member+'"'));
 C("workflow","126 restoration and no current-target expansion",S.expected_step_names.prepare==="Restore the exact126 accepted provider subset"&&K.selected_subset_qualification.includes("Exactly126 retained dependencies"));
 const freeze=["status","source_commit","activation_base","root_control_review","independent_control_review"];
 C("wrapper","five exact activation fields",eq(S.freeze_fields,freeze)&&contains(".filter(([key]) => !fixed.freeze_fields.includes(key))")&&contains("H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))"));
 C("wrapper","actual frozen source and activation base",contains('scope.status === "FROZEN" &&\n      scope.source_commit === fixed.source_core && H.hex(scope.activation_base,40)'));
 C("wrapper","two distinct current control origins",contains("origin(scope.root_control_review)")&&contains("origin(scope.independent_control_review)")&&contains("scope.root_control_review.path !== scope.independent_control_review.path"));
 C("wrapper","pin checked before static interpretation",P.indexOf("!H.eq(pin(staticText), NEXT_THREE_FIFTEEN_FOUR_STATIC_PIN)")<P.indexOf("fixed = H.parseRecord(staticText).value"));
 C("wrapper","runtime source checked before generic",P.indexOf('check("fixed_current_source"')<P.indexOf("base = verifyNativeTranscript({"));
 C("wrapper","two-field raw terminal pin",contains("H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256})")&&eq(Object.keys(inputTemplate.terminalPin).sort(),["bytes","sha256"]));
 C("wrapper","full saved-original Git identity",contains("suppliedOrigin.git_blob === terminal.git_blob")&&contains("suppliedCommit.sha === suppliedOrigin?.commit")&&contains("suppliedCommit.tree.sha === suppliedOrigin?.tree"));
 C("wrapper","safe relative origin paths",contains('!x.startsWith("/") && x.split("/").every(v => v !== "" && v !== "." && v !== "..")'));
 C("wrapper","positive run job attempt",contains("H.positive(id.run_id) && H.positive(id.job_id) && H.positive(id.run_attempt)"));
 C("wrapper","actual workflow name path job",contains("M?.run?.path === fixed.expected_workflow_path")&&contains("M.run.name === fixed.expected_workflow_name")&&contains("M.job?.name === fixed.expected_job_name"));
 C("wrapper","ordered preflight restoration native collect",contains("preflight.number < prepare.number && prepare.number < native.number &&\n      native.number < collect.number"));
 C("wrapper","native events require successful preparation",contains('nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))'));
 C("wrapper","bounded raw log and native markers",S.parser_limits.max_log_bytes===33554432&&S.parser_limits.max_marker_bytes===1048576&&contains("terminal.bytes <= fixed.parser_limits.max_log_bytes")&&contains("U.utf8encode(line).length <= fixed.parser_limits.max_marker_bytes"));
 C("wrapper","at most one bounded bundle",contains("bundleLines.length <= 1")&&contains('["bytes","mode","sha256"]')&&contains('value.mode === "standalone"'));
 C("wrapper","all current bindings precede generic invocation",contains('if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed");\n    base = verifyNativeTranscript({'));
 C("wrapper","exact static data passed to generic",contains("fullTypes:fixed.fullTypes")&&contains("expectedOldObjects:fixed.expectedOldObjects")&&contains("expectedCheckerSha256:fixed.expectedCheckerSha256"));
 C("wrapper","successful native step requires3 accepted9 stages",contains("base.verified_accepted_modules.length === 3 && base.native_stage_count === 9"));
 C("wrapper","successful job requires bundle and collection",contains("cleanStep(collect) && bundle !== null"));
 C("wrapper","validation errors captured",contains('check("current_parser_rejected_input", false, String(error?.message || error));'));
 C("wrapper","global validity includes all generic checks",contains("const allChecks = checks.concat(base?.checks || []);")&&contains("const valid = failures.length === 0 && base?.transcript_valid === true;"));
 C("wrapper","invalid has zero verified names",contains("const verifiedNames = valid ? base.verified_accepted_modules : [];"));
 C("wrapper","invalid has zero accepted authority",contains("const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];")&&contains("const authority = accepted.map(record => {"));
 C("wrapper","invalid partition explicitly unavailable",contains("partition:valid ? base.partition : null")&&contains("unverified_module_scope:valid ? [] : modules"));
 C("wrapper","reported markers distinguished",contains("reported_accepted_markers:base?.accepted || []")&&contains("reported_accepted_module_count:base?.accepted_module_count || 0"));
 C("wrapper","full versus partial prefix distinguished",contains("all_selected_modules_admitted:valid && accepted.length === 3")&&contains("partial_acceptance_verified:valid && accepted.length > 0 && !full"));
 C("wrapper","accepted authority retains original source audit",contains("commit:target.source_origin_commit,path:target.source_origin_path")&&contains("commit:target.audit_origin_commit,path:target.audit_origin_path"));
 C("wrapper","accepted authority retains same receipts context",contains("original_stage_records:base.stages.filter(s => s.module === record.module)")&&contains("object:record.object, dependency_context_sha256:record.dependency_context_sha256"));
 C("wrapper","no implied received provider",contains("terminal_origin:suppliedOrigin, received_carrier:null")&&contains("retained_provider_count:126, provider_retention_performed:false"));
 C("generic","bounded duplicate-safe record parsing",generic.includes('if(depth>64)throw Error("Record nesting exceeds 64")')&&generic.includes('throw Error("Duplicate JSON key: "+k)')&&generic.includes('throw Error("Unsafe JSON number")')&&generic.includes('throw Error("Trailing JSON bytes")'));
 C("generic","numeric receipt tokens retained",generic.includes("numbers[path]=m[0]")&&generic.includes('throw Error("Missing original number token")')&&generic.includes("return numbers[path]"));
 C("generic","exact standard axiom allowlist",generic.includes('const allowed=["Classical.choice","Quot.sound","propext"];'));
 C("generic","actual run and job IDs checked",generic.includes("M.run?.id===id.run_id&&M.run?.head_sha===id.head&&M.run?.run_attempt===id.run_attempt")&&generic.includes("M.job?.id===id.job_id&&M.job?.run_id===id.run_id"));
 C("generic","completed conclusions consistent",generic.includes('M.run?.status==="completed"&&M.job?.status==="completed"')&&generic.includes('M.run?.conclusion===M.job?.conclusion'));
 C("generic","exact retained object count",generic.includes("keys(old).length===scope.old_module_count")&&generic.includes("!modules.includes(m)&&binding(old[m])"));
 C("generic","full raw imported type maps",generic.includes('["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]')&&generic.includes("tm.raw_public_types[e].trim()===tm.raw_expanded_types[e].trim()"));
 C("generic","ordered unique native stages",generic.includes('C(tag+"_ordered_identity"')&&generic.includes('C(tag+"_no_duplicate"')&&generic.includes('C(tag+"_not_after_failure",!S.explicitFailure)'));
 C("generic","strict commands and resource caps",generic.includes('C(tag+"_exact_strict_command",eq(s.command,cmd))')&&generic.includes("s.address_space_limit_bytes===8589934592")&&generic.includes("s.aggregate_wall_seconds<=1200"));
 C("generic","unchanged source and same object",generic.includes('C(tag+"_source_after",eq(s.source_hashes_after,S.expectedSources))')&&generic.includes('C(tag+"_fresh_object"')&&generic.includes('C(tag+"_same_object"'));
 C("generic","direct dependencies fixed",generic.includes('C(tag+"_exact_direct_dependencies",Object.values(direct).every(v=>v!==null)&&eq(s.direct_dependency_bindings,direct))'));
 C("generic","axioms unique complete standard",generic.includes('C(tag+"_axiom_output_unique",ax.duplicates.length===0)')&&generic.includes('C(tag+"_axiom_output_exact_endpoints"')&&generic.includes('C(tag+"_only_standard_axioms",ax.allowed)'));
 C("generic","official replay marker required",generic.includes('l==="replaying "+expected.module'));
 C("generic","exact three accepted stages and hashes",generic.includes('C(tag+"_exact_three_pass_stages"')&&generic.includes('C(tag+"_three_original_receipt_hashes"')&&generic.includes('status:"PASS"'));
 C("generic","accepted source head and native source",generic.includes("a.source_commit===I.identity.head&&a.original_source_packet_commit===I.scope.source_commit"));
 C("generic","compile and audit axioms agree",generic.includes('C(tag+"_compile_audit_axioms_agree"'));
 C("generic","failed stage axioms diagnostic only",generic.includes("contains_unapproved_axioms:!ax.allowed,accepted:false"));
 C("generic","explicit failure is final stage",generic.includes('S.check("explicit_failure_is_last_stage"'));
 C("generic","prefix acceptance and unattempted distinction",generic.includes('S.check("accepted_modules_form_prefix"')&&generic.includes("unattempted=S.targets.filter(t=>!attempted.has(t.module))"));
 C("purity","parser source has no I/O primitive",!/\brequire\s*\(|\bfetch\s*\(|\beval\s*\(|\bnew Function\b|readFileSync|writeFileSync|child_process|https?:\/\//.test(P));
 C("purity","local runner strict UTF8 and immutable output",T("core/run_parser.mjs").includes('new TextDecoder("utf-8",{fatal:true})')&&T("core/run_parser.mjs").includes('flag:"wx"')&&T("core/run_parser.mjs").includes('if (input.log !== null && input.log !== undefined) throw Error'));
 C("purity","current input is placeholder only",inputTemplate.log===null&&Object.values(inputTemplate.identity).every(x=>x===null)&&inputTemplate.scope===null);
 C("purity","caller contract exact terminal fields",K.caller_contract.terminalPin.includes("Exactly two fields")&&Object.keys(inputTemplate.terminalOrigin).sort().join(",")==="bytes,commit,git_blob,path,sha256,tree");
 C("qualifications","external one-shot ownership explicit",K.one_shot_owner==="Root"&&K.qualifications.some(q=>q.includes("cannot independently enforce"))&&contains("Root owns the external original-acquisition/parser latch."));
 C("qualifications","remote authenticity external",K.qualifications.some(q=>q.includes("remote Git/Actions authenticity remains Root"))&&contains("This pure parser does not independently fetch or authenticate GitHub metadata or Git ancestry."));
 C("qualifications","no object custody promotion",K.qualifications.some(q=>q.includes("No accepted object body"))&&contains("Native acceptance does not itself assert a received carrier"));
 C("qualifications","unattempted receipt limit explicit",K.qualifications.some(q=>q.includes("process interrupted"))&&contains("Unattempted means no original stage record was observed"));
 C("qualifications","no source acceptance claimed",K.acceptance_claimed===false&&bind.actual_parser_invocations===0&&bind.synthetic_parser_invocations===0);
 C("qualifications","author observer correction attributed",J("core/AUTHOR_OBSERVER_CORRECTION.json").initial.failed===3&&J("core/AUTHOR_OBSERVER_CORRECTION.json").corrected.failed===0&&J("core/AUTHOR_OBSERVER_CORRECTION.json").correction.includes("Candidate parser/static source bytes did not change"));
 const failures=checks.filter(c=>!c.pass),groups={};for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
 return {schema:"p196-next-three-fifteen-four-independent-parser-checks-v1",status:failures.length?"SOURCE_REVIEW_FAILED":"SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING",source_core:I.source_core,native_source:I.native_source,checks_passed:checks.length-failures.length,checks_failed:failures.length,groups,checks,reference_count:I.references.length,reference_bytes:I.references.reduce((n,r)=>n+r.pin.bytes,0),actual_parser_invocations:0,synthetic_parser_invocations:0,author_checker_reexecutions:0,old_suite_reexecutions:0,original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,ref_mutations:0,workflow_mutations:0};
}
