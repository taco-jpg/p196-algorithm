function declarations(s){
 const matches=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)],result={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=s.slice(m.index,i+1<matches.length?matches[i+1].index:undefined);const end=body.search(/\n(?:end |#print axioms )/);if(end>=0)body=body.slice(0,end);const doc=body.lastIndexOf("\n/--");if(doc>=0)body=body.slice(0,doc);result[m[3]]={name:m[3],private:!!m[1],kind:m[2],body:body.trimEnd()};}
 return result;
}
function rawType(d){const p=d.body.indexOf(":= by");if(p<0)throw Error("No theorem proof "+d.name);return d.body.slice(d.body.indexOf(d.name)+d.name.length,p);}
function explicitArgs(t){let i=0;const out=[];while(i<t.length){while(i<t.length&&/\s/.test(t[i]))i++;if(t[i]===":")break;if(t[i]!=="(")throw Error("Unexpected binder");let j=i+1,n=1;while(j<t.length&&n){if(t[j]==="(")n++;if(t[j]===")")n--;j++;}const b=t.slice(i+1,j-1);out.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return out;}
function auditExamples(s){const ms=[...s.matchAll(/^example(?=\s)/gm)];return ms.map((m,i)=>{let x=s.slice(m.index,i+1<ms.length?ms[i+1].index:undefined);x=x.split("\n#print ")[0];const p=x.indexOf(":= by");return{raw:x.slice(7,p),call:x.slice(p+5).trim().replace(/^exact\s+/,"")};});}

function checkParserReview(I,H){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:pass===true});},stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}",eq=(a,b)=>stable(a)===stable(b),E=(n,a,b)=>C(n,eq(a,b));
 const F=k=>I.references[k].body,J=k=>JSON.parse(F(k)),pin=k=>H(F(k)),has=(n,s,parts)=>C(n,parts.every(x=>s.includes(x))),count=(s,x)=>s.split(x).length-1;
 for(const [k,r] of Object.entries(I.references))E("complete ordinary input "+k,H(r.body),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
 E("complete input count",Object.keys(I.references).length,I.ordinary_reference_count);
 E("complete input bytes",Object.values(I.references).reduce((n,r)=>n+r.bytes,0),I.ordinary_reference_bytes);
 E("no original or opaque bodies",I.original_or_archive_or_opaque_body_inputs,0);
 const src=F("native_transcript_parser.cjs"),old=F("ref:baseline_parser"),A=J("PARSER_ADAPTATION.json"),S=J("STATIC_INPUTS.json"),B=J("ref:baseline_static"),K=J("PARSER_CONTRACT.json"),R=J("ref:runtime_scope"),T=J("ref:runtime_types"),U=J("ref:runtime_union126"),D=J("ref:received_descriptor"),controller=F("ref:runtime_controller"),workflow=F("ref:runtime_workflow");
 E("current core identity",J("core-meta").sha,I.reviewed_commit);
 E("current core tree",J("core-meta").tree.sha,"61408f9ced34a57743014f363e2e1bbd585edf75");
 C("runtime actual ancestry retained",J("core-meta").parents.some(p=>p.sha===S.source_core));
 E("author actual sole parent",J("author-meta").parents.map(x=>x.sha),[I.reviewed_commit]);
 E("author actual identity",J("author-meta").sha,I.author_final);
 E("runtime actual commit",J("runtime-core-meta").sha,S.source_core);
 E("runtime actual tree",J("runtime-core-meta").tree.sha,K.current_native_source_tree);
 const coreDir=J("directory"),authorDir=J("author-directory");
 E("nine current core files",coreDir.length,9);
 for(const row of coreDir){
  E("actual core leaf "+row.name,{bytes:row.size,git_blob:row.sha},{bytes:pin(row.name).bytes,git_blob:pin(row.name).git_blob});
  const a=authorDir.find(x=>x.name===row.name);
  E("unchanged author core leaf "+row.name,{bytes:a?.size,git_blob:a?.sha},{bytes:row.size,git_blob:row.sha});
 }
 E("author only three additional files",authorDir.filter(x=>!coreDir.some(y=>x.name===y.name)).map(x=>x.name).sort(),["AUTHOR_REPORT.json","check_source.cjs","reproduce_source.mjs"]);
 E("fourteen exact parser frames",A.parser_frames.length,14);
 let forward=old;
 for(const f of A.parser_frames){E("forward multiplicity "+f.id,count(forward,f.before),f.count);forward=forward.split(f.before).join(f.after);}
 E("complete forward parser",forward,src);
 let inverse=src;
 for(const f of A.parser_frames.slice().reverse()){E("inverse multiplicity "+f.id,count(inverse,f.after),f.count);inverse=inverse.split(f.after).join(f.before);}
 E("complete inverse parser",inverse,old);
 const g=src.slice(0,K.generic_prefix_pin.bytes),bg=old.slice(0,K.generic_prefix_pin.bytes);
 E("current two-newline wrapper separator",src.slice(g.length,src.indexOf("/* Fixed Task42-only")),"\n\n");E("baseline two-newline wrapper separator",old.slice(bg.length,old.indexOf("/* Fixed next-three")),"\n\n");
 E("whole generic prefix literal",g,bg);E("whole generic prefix identity",H(g),K.generic_prefix_pin);E("generic length",H(g).bytes,25151);
 const sf={...B};for(const f of A.static_fields){E("static before "+f.field,B[f.field],f.before);E("static after "+f.field,S[f.field],f.after);sf[f.field]=f.after;}
 E("all static fields accounted",sf,S);E("complete forward static serialization",JSON.stringify(sf,null,2)+"\n",F("STATIC_INPUTS.json"));
 const sb={...S};for(const f of A.static_fields)sb[f.field]=f.before;E("complete inverse static",sb,B);
 const changed=Object.keys(S).filter(k=>!eq(S[k],B[k])).sort();E("exact eleven static changes",changed,A.static_fields.map(x=>x.field).sort());E("static delta count",changed.length,11);
 E("compiled static pin",JSON.parse(src.match(/const TASK42_STATIC_PIN = (.*);/)[1]),pin("STATIC_INPUTS.json"));
 E("compiled generic pin",JSON.parse(src.match(/const TASK42_BASELINE_PIN = (.*);/)[1]),H(g));
 E("contract parser pin",K.parser_pin,pin("native_transcript_parser.cjs"));E("contract static pin",K.static_packet_pin,pin("STATIC_INPUTS.json"));E("contract hash utility pin",K.hash_runtime_pin,pin("hash_runtime.cjs"));
 E("complete current controller pin",S.controller_pin,pin("ref:runtime_controller"));E("complete current scope",S.scope_template,R);E("complete current type inventory",S.fullTypes,T);E("complete current provider union",S.provider_union_pin,pin("ref:runtime_union126"));
 E("exact fixed scope",S.fixed_counts,{modules:1,endpoints:8,native_stages:3,retained_providers:126,prospective_modules:127});E("contract exact fixed scope",K.fixed_counts,S.fixed_counts);
 E("runtime source binding",S.source_core,"d06c3647d214c0af59e5f964caf565d65fc5d440");
 E("scope current dimensions",[R.targets.length,R.new_module_count,R.new_endpoint_count,R.new_native_stages,R.old_module_count],[1,1,8,3,126]);
 E("type current dimensions",[T.modules.length,T.new_module_count,T.new_endpoint_count],[1,1,8]);
 E("complete provider count",U.providers.length,126);E("ready provider count",U.ready_provider_count,126);E("provider names in declared order",U.providers.map(x=>x.module),U.order);
 E("full126 object projection",S.expectedOldObjects,Object.fromEntries(U.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}])));
 E("literal old124 map count",Object.keys(B.expectedOldObjects).length,124);
 for(const [m,p]of Object.entries(B.expectedOldObjects))E("unchanged old object "+m,S.expectedOldObjects[m],p);
 const added=Object.keys(S.expectedOldObjects).filter(m=>!Object.hasOwn(B.expectedOldObjects,m));
 E("exact two added accepted providers",added.slice().sort(),D.module_order.slice().sort());
 E("received descriptor verified",D.status,"VERIFIED");E("received historical124 map",D.expected_old_objects,B.expectedOldObjects);
 E("exact accepted2 order",D.accepted_records.map(x=>x.module),D.module_order);
 for(const m of added){
  E("received object metadata "+m,S.expectedOldObjects[m],D.providers[m].object);
  E("accepted object metadata "+m,S.expectedOldObjects[m],D.accepted_records.find(x=>x.module===m).object);
  E("union original accepted metadata "+m,U.providers.find(x=>x.module===m).acceptance.record,D.accepted_records.find(x=>x.module===m));
  C("accepted provider never target "+m,!R.targets.some(t=>t.module===m));
 }
 const t=R.targets[0],tm=T.modules[0],oldtm=B.fullTypes.modules.find(x=>x.module===t.module),source=F("held-task42-source"),audit=F("held-task42-audit"),decls=declarations(source),examples=auditExamples(audit);
 E("current Task42 sole target",t.module,"P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier");
 E("Task42 complete previous public inventory",tm,oldtm);
 E("exact repaired source origin",t.source_origin_commit,"e239adf758721315335a28fc16ca5633f7fb4cae");
 E("exact original audit origin",t.audit_origin_commit,"8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f");
 E("whole repaired source pin",H(source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
 E("whole original audit pin",H(audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob});
 E("source ordinary origin URL",I.references["held-task42-source"].url,"https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+t.source_origin_commit+"/"+t.source_origin_path);
 E("audit ordinary origin URL",I.references["held-task42-audit"].url,"https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+t.audit_origin_commit+"/"+t.audit_origin_path);
 E("eight explicit types",t.explicit_imported_types,8);E("eight imported examples",examples.length,8);
 E("current source genuine commit",t.original_source_review.commit,"9d0cb3fa4e2a7513a1a464c35cf81bd989248921");
 E("current source genuine status",t.native_status,"SOURCE_REVIEWED_UNCOMPILED");
 for(let i=0;i<t.endpoints.length;i++){
  const e=t.endpoints[i],raw=rawType(decls[e.split(".").pop()]);
  E("raw public source "+e,tm.raw_public_types[e],raw);E("raw imported source "+e,tm.raw_expanded_types[e],examples[i].raw);
  E("trimmed full source "+e,tm.full_public_types[e],raw.trim());E("trimmed full imported "+e,tm.full_expanded_types[e],examples[i].raw.trim());
  E("full public/imported equality "+e,raw.trim(),examples[i].raw.trim());
  E("full caller argument order "+e,tm.argument_order[e],explicitArgs(raw));
  E("explicit caller count "+e,tm.explicit_argument_counts[e],explicitArgs(raw).length);
  E("literal audit caller "+e,examples[i].call,e+" "+explicitArgs(raw).join(" "));
 }
 E("full endpoint order",tm.endpoints,t.endpoints);E("source print order",[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.source_axiom_commands);
 E("audit print order",[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.audit_axiom_commands);
 C("all direct imports are old providers",t.imports.every(m=>Object.hasOwn(S.expectedOldObjects,m)));
 C("Task33 excluded from selected pool and target",![...Object.keys(S.expectedOldObjects),t.module].some(m=>m.endsWith(".OneSixFourteenEightReturnObstruction")));
 const st=controller.slice(controller.indexOf("    def stage("),controller.indexOf("    def execute(",controller.indexOf("    def stage(")));
 E("literal strict producer stage",H(st),S.native_stage_pin);E("stage5290",H(st).bytes,5290);
 has("receipt written before marker augmentation",st,['record("stages/"+name+".json",receipt)','print("R95_HEAD117_STAGE "+json.dumps({"name":name,**receipt}),flush=True)']);
 C("receipt and marker order",st.indexOf('record("stages/"+name+".json",receipt)')<st.indexOf('print("R95_HEAD117_STAGE '));
 has("producer sorted indented original receipt",controller,['json.dumps(value,indent=2,sort_keys=True)+"\\n"']);
 for(const [role,name]of Object.entries(S.expected_step_names))C("current workflow step "+role,workflow.includes("- name: "+name+"\n"));
 C("current workflow name",workflow.startsWith("name: "+S.expected_workflow_name+"\n"));
 E("current job name",S.expected_job_name,"standalone");C("current job exists",workflow.includes("\n  "+S.expected_job_name+":"));
 E("current workflow path",S.expected_workflow_path,".github/workflows/research-serotine95-next-history.yml");
 E("exact five freeze fields",S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]);
 for(const f of ["expectedCheckerSha256","native_stage_pin","expected_workflow_path","expected_job_name","freeze_fields","transport_member","parser_limits"])E("literal baseline static field "+f,S[f],B[f]);
 E("bounded input limits",S.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576});
 E("Root CLI only entrypoint rename",F("run_parser.mjs"),F("ref:baseline_cli").split("verifyNextThreeNativeTranscript").join("verifyTask42NativeTranscript"));
 E("hash utility literal",F("hash_runtime.cjs"),F("ref:hash_runtime"));
 const template=J("ACTUAL_INPUT_TEMPLATE.json");E("actual input null log",template.log,null);E("actual input current schema",template.schema,"p196-task42-union126-original-input-v1");
 E("all actual identity fields remain null",Object.values(template.identity),[null,null,null,null]);
 E("actual metadata remains null",template.originalMetadata,{run:null,job:null});E("actual scope remains pending",template.scope,null);E("actual terminal pin remains pending",template.terminalPin,null);
 E("source contract actual-input status",K.status,"SOURCE_ONLY_ACTUAL_INPUT_PENDING");
 E("source contract no current parser invocation",[K.current_actual_original_invocations,K.current_synthetic_parser_invocations],[0,0]);
 E("source contract no acceptance or activation",[K.acceptance_claimed,K.activation_ready],[false,false]);
 E("Root external one-shot owner",K.one_shot_owner,"Root");
 const hasSrc=(n,a)=>has(n,src,a);
 hasSrc("JSON duplicate keys fail closed",['if(seen.has(k))throw Error("Duplicate JSON key: "+k)','Object.create(null)','if(depth>64)throw Error("Record nesting exceeds 64")']);
 hasSrc("JSON original numeric tokens retained",['numbers[path]=m[0]','return numbers[path]','!Number.isSafeInteger(out)']);
 hasSrc("timestamp normalization only exact prefix",['if(i===0&&line.charCodeAt(0)===0xfeff)','line.replace(/^\\d{4}-\\d{2}-\\d{2}T']);
 hasSrc("exact ordered fixed stage identities",['s.name===expected.name&&s.kind===expected.kind&&s.module===expected.module','!S.seenStages.has(s.name)','!S.explicitFailure']);
 hasSrc("strict compile replay audit commands",['"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"','[checker,"-v",expected.module]','"ImportedAudit"+expected.index+".lean"']);
 hasSrc("single thread and memory bound",['s.address_space_limit_bytes===8589934592','s.cpu_affinity.length===1','env?.LEAN_NUM_THREADS==="1"','env?.KERNEL_REPLAY_JOBS==="1"']);
 hasSrc("same source and same objects per stage",['eq(s.source_hashes_before,S.expectedSources)','eq(s.object_hashes_before,S.expectedObjects)','eq(s.source_hashes_after,S.expectedSources)','eq(after,S.expectedObjects)&&binding(after[expected.module])']);
 hasSrc("exact dependency objects checked",['eq(s.direct_dependency_bindings,direct)','Object.prototype.hasOwnProperty.call(old,dep)?old[dep]']);
 hasSrc("pass includes all failure controls",['s.returncode===0&&s.timed_out===false&&s.interrupted===false&&s.failure===null&&s.warning_seen===false','s.aggregate_wall_seconds<=1200']);
 hasSrc("full unique printed axioms required",['ax.duplicates.length===0','eq(keys(ax.values),[...expected.target.endpoints].sort())','["Classical.choice","Quot.sound","propext"]','event.segment.split("\\n").some(l=>l==="replaying "+expected.module)']);
 hasSrc("receipt hashes exclude marker-only name",['Object.fromEntries(Object.entries(s).filter(([key])=>key!=="name"))','hash(pythonRecord(receipt,event.decoded.numbers)+"\\n")']);
 hasSrc("acceptance only ordered complete three PASS stages",['S.stages.length===3*S.accepted.length','["compile","replay","audit"][i]','details.every(d=>d.checks_passed)','S.lastEvent?.type==="stage"']);
 hasSrc("acceptance original source and activation bound",['a.source_commit===I.identity.head','a.original_source_packet_commit===I.scope.source_commit','a.source_sha256===expected.source_sha256']);
 hasSrc("acceptance same object and three original receipt hashes",['own.every(s=>eq(s.object_hashes_after?.[a.module],a.object))','eq(a.stage_receipts,details.map(d=>({name:d.name,sha256:d.receipt_sha256,status:"PASS"})))']);
 hasSrc("compile and audit axiom agreement",['eq(details[0].observed_axioms,details[2].observed_axioms)','eq(a.observed_axioms,details[2].observed_axioms)']);
 hasSrc("accepted no old proof or canonical credit",['a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0','a.trace===null&&a.canonical_replay_key===null&&a.canonical_verifier_invoked===false&&a.ledger_written===false']);
 hasSrc("malformed markers and out of order failure rejected",['malformed_native_marker_line_','explicit_failure_is_last_stage','success_requires_full_cohort','accepted_modules_form_prefix']);
 hasSrc("static whole packet pinned before use",['!H.eq(pin(staticText), TASK42_STATIC_PIN)','fixed = H.parseRecord(staticText).value']);
 hasSrc("saved original bytes SHA Git and commit tree binding",['saved_original_complete_origin','suppliedOrigin.git_blob === terminal.git_blob','suppliedCommit.sha === suppliedOrigin?.commit','suppliedCommit.tree.sha === suppliedOrigin?.tree']);
 hasSrc("only fixed activation field changes permitted",['!fixed.freeze_fields.includes(key)','H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))','scope.source_commit === fixed.source_core']);
 hasSrc("distinct complete current control origins",['origin(scope.root_control_review)','origin(scope.independent_control_review)','scope.root_control_review.path !== scope.independent_control_review.path']);
 hasSrc("actual workflow and ordered prerequisite steps",['M?.run?.path === fixed.expected_workflow_path','M.run.name === fixed.expected_workflow_name','preflight.number < prepare.number && prepare.number < native.number','nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))']);
 hasSrc("bounded bundle marker metadata only",['bundleLines.length <= 1','["bytes","mode","sha256"]','value.mode === "standalone"','bundle = {member:fixed.transport_member, ...value}']);
 hasSrc("wrapper checks precede generic invocation",['if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed")']);
 C("precheck precedes generic invocation position",src.indexOf('if (checks.some(row => !row.pass))')<src.indexOf('base = verifyNativeTranscript'));
 hasSrc("current one-module success equation",['base.verified_accepted_modules.length === 1 && base.native_stage_count === 3','all_selected_modules_admitted:valid && accepted.length === 1']);
 hasSrc("successful job requires collection and bundle",['cleanStep(collect) && bundle !== null','native?.status === "completed"']);
 hasSrc("global validity clears all accepted authority",['const valid = failures.length === 0 && base?.transcript_valid === true','const verifiedNames = valid ? base.verified_accepted_modules : []','const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : []','const authority = accepted.map(record =>']);
 hasSrc("invalid diagnostics are separately labelled",['partition:valid ? base.partition : null','reported_partition:base?.partition || null','reported_accepted_markers:base?.accepted || []','unverified_module_scope:valid ? [] : modules']);
 hasSrc("failed axioms never accepted",['failedAxiomDiagnostics.push','contains_unapproved_axioms:!ax.allowed,accepted:false']);
 hasSrc("current authority preserves full types and original origins",['source_origin:{commit:target.source_origin_commit,path:target.source_origin_path','audit_origin:{commit:target.audit_origin_commit,path:target.audit_origin_path','full_type_inventory:types','retained_provider_union_pin:fixed.provider_union_pin','terminal_origin:suppliedOrigin, received_carrier:null']);
 hasSrc("one-shot and external authenticity explicit",['Root owns the external original-acquisition/parser latch','does not independently fetch or authenticate GitHub metadata or Git ancestry','provider_retention_performed:false']);
 C("parser source has no I/O or execution capability",!/(?:require\s*\(|\bfetch\s*\(|\beval\s*\(|new Function|child_process|writeFileSync|readFileSync)/.test(src));
 C("parser never calls unused archive utilities",!/(?:\.indexZip\s*\(|\.b64decode\s*\(|\.crc32\s*\()/.test(src));
 has("CLI fatal UTF8 and exclusive new output",F("run_parser.mjs"),['new TextDecoder("utf-8",{fatal:true})','flag:"wx"','if (!result.transcript_valid) process.exitCode = 1']);
 has("CLI refuses embedded log",F("run_parser.mjs"),['if (input.log !== null && input.log !== undefined) throw Error','input.log = decode(args[1])']);
 E("author104 remains distinct",J("AUTHOR_REPORT.json").checks.checks_passed,104);
 E("author report zero entrypoint invocation",J("AUTHOR_REPORT.json").parser_entrypoint_invocations,0);
 C("review itself has no parser execution",I.actual_parser_invocations===0&&I.synthetic_parser_invocations===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-task42-parser-independent-source-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed.map(x=>x.name),actual_parser_invocations:0,synthetic_parser_invocations:0,original_actions:0,native_actions:0};
}
