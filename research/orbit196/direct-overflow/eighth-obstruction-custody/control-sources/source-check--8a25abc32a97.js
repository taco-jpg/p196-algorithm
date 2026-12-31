return function check(I,H) {
  const checks=[];
  const ok=(label,pass,details)=>checks.push({label,ok:!!pass,...(details===undefined?{}:{details})});
  const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):
    Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
  const eq=(a,b)=>canon(a)===canon(b);
  const src=k=>I.sources[k].body,doc=k=>JSON.parse(src(k));
  const S=I.sources,P=doc("plan"),C=src("controller"),W=src("workflow"),A=doc("activation"),D=doc("delta"),
        stage=doc("stageContract"),original=doc("originalConfig"),target=doc("originalTarget"),
        originalPlan=doc("originalSourcePlan"),marker=doc("originalConsumption"),completion=doc("originalCompletion");
  for(const [k,v]of Object.entries(S))ok("full input pin "+k,eq(H.pin(v.body),v.pin));
  ok("hash utility pin",eq(H.pin(I.hash_utility.body),I.hash_utility.pin));
  const blocks=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b/gm)];return new Map(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.length)]))};
  const oldBlocks=blocks(src("donorController")),newBlocks=blocks(C);
  ok("same function count",oldBlocks.size===22&&newBlocks.size===22);
  ok("literal inherited operational count",D.literal_reused_functions.length===17);
  for(const r of D.literal_reused_functions){
    ok("literal inherited "+r.name,oldBlocks.get(r.name)===newBlocks.get(r.name));
    ok("inherited fragment pin "+r.name,eq(H.pin(oldBlocks.get(r.name)),r.pin));
  }
  let inverse=C;
  for(const r of D.controller_replacements.slice().reverse()){
    ok("unique selected replacement "+r.name,inverse.split(r.after).length===2);
    inverse=inverse.replace(r.after,r.before);
  }
  ok("whole controller inverse",inverse===src("donorController"));
  ok("whole plan inverse",D.plan.before===src("donorPlan")&&D.plan.after===src("plan"));
  ok("whole workflow inverse",D.workflow.before===src("donorWorkflow")&&D.workflow.after===W);
  ok("six explicit changed pieces",D.controller_replacements.length===6);
  const prior=doc("donorActualCompletion");
  ok("actual donor publication outcome",prior.status==="PASS_FIXED_ORIGINAL_GIT_BLOB_PUBLICATION"&&prior.post_attempts===12&&prior.verified_blobs===12);
  ok("actual donor entire readbacks",prior.every_post_has_whole_readback===true&&prior.native_calls===0&&prior.test_calls===0);
  ok("source-only disabled plan",P.status==="DISABLED_PENDING_DISTINCT_REVIEW_AND_ROOT_ACTIVATION");
  ok("disabled activation no authority",A.status==="DISABLED_AWAITING_ROOT_EXPLICIT_WRITE_REVIEW_AND_PARENT"&&A.expected_parent===null&&A.independent_peer===null);
  ok("fixed repository",P.repository==="taco-jpg/p196-algorithm");
  const expected={run:52987152792,job:164060378324,head:"bfc53e0aa2189b40d08760d87c9e4474738e9ee2",run_attempt:1,conclusion:"success",artifact:18337884844,archive_bytes:3438283,archive_sha256:"1be42c02a0d4d8b915a316bb531f46fe8344446719b835e5109005f6c014dc2c",expected_file_count:null};
  ok("exact original artifact tuple",eq(P.original_artifact,expected)&&eq(A.original_artifact,expected));
  for(const[k,v]of Object.entries(expected))ok("original tuple join "+k,eq(P.original[k],v));
  ok("original tuple and stage contract",eq(stage.runtime_contract.original_artifact,expected));
  ok("one original acquisition, no wrapper",P.io_policy.original_artifact_download_requests===1&&P.io_policy.wrapper_artifact_download_requests===0);
  for(const k of ["job_log_requests","compiler_calls","provider_calls","runtime_calls","test_calls","target_calls","other_git_writes"])ok("zero prohibited action "+k,P.io_policy[k]===0);
  ok("explicit narrow write permissions",eq(P.permissions,{contents:"write",actions:"read"})&&/permissions:\n  contents: write\n  actions: read\n/.test(W));
  ok("constant only POST endpoint",P.write_policy.endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"&&P.write_policy.method==="POST"&&P.write_policy.other_git_writes===0);
  ok("post attempt budget and dedup",P.write_policy.maximum_post_attempts_including_manifest===15&&P.write_policy.maximum_original_roles===14&&P.write_policy.deduplicate_identical_raw_bytes===true);
  ok("manifest last and no retry",P.write_policy.manifest_last===true&&P.write_policy.automatic_retry===false&&P.write_policy.unknown_outcome==="STOP_NO_RETRY_PRESERVE_ATTEMPT");
  ok("constant write implementation literal",newBlocks.get("publish_one")===oldBlocks.get("publish_one"));
  ok("only one POST method site",(C.match(/method="POST"/g)||[]).length===1);
  ok("no execution imports or dynamic evaluation",!/^import (subprocess|runpy|importlib)/m.test(C)&&!/\b(exec|eval|compile)\(/.test(C)&&!/\bos\.(system|popen|exec\w*)\(/.test(C));
  ok("no zip extraction call",!/\.(extract|extractall)\(/.test(C));
  ok("no log endpoint or extra mutation endpoint",!/(\/logs|\/rerun|\/dispatches|\/git\/refs|\/git\/trees|\/git\/commits.*method="POST")/.test(C.replace(/logs\/01_/g,"stage_01_")));
  const names=new Set(P.selections.map(x=>x.role)),paths=new Set(P.selections.map(x=>x.unique_component_suffix));
  ok("fourteen exact distinct roles and paths",P.selections.length===14&&names.size===14&&paths.size===14);
  for(const r of P.selections)ok("prebound complete selected pin "+r.role,Number.isInteger(r.expected.bytes)&&r.expected.bytes>=0&&/^[a-f0-9]{64}$/.test(r.expected.sha256)&&/^[a-f0-9]{40}$/.test(r.expected.git_blob));
  const pins=P.selections.map(x=>x.expected);
  ok("twelve unique original raw identities",new Set(pins.map(x=>x.git_blob)).size===12);
  ok("expected thirteen posts within fifteen bound",new Set(pins.map(x=>x.git_blob)).size+1===13&&13<=P.write_policy.maximum_post_attempts_including_manifest);
  ok("object copies prebound identical",eq(P.selections.find(x=>x.role==="accepted_object").expected,P.selections.find(x=>x.role==="work_object").expected));
  ok("object full original pin",eq(P.original.expected_object,{bytes:1070064,sha256:"70fc7ede4c66b314373eda1fc05dac74b7f5f4d8ede7b653e5b51350fab25de3",git_blob:"d2b905c3d4b2f981a4d7045e2998d37e15f4390d"}));
  ok("original report pin from completion",eq(P.original.expected_report,completion.result));
  ok("completion and marker published whole",eq(P.original.expected_completion,S.originalCompletion.pin)&&eq(P.original.expected_consumption,S.originalConsumption.pin));
  ok("completion source-consumption linkage",eq(completion.source_consumption,S.originalConsumption.pin));
  ok("actual completion success",completion.accepted===true&&completion.status==="PASS_LOCAL_ALL_FOUR_GATES"&&completion.actual_stages===4&&completion.started_stages===4&&completion.not_run_stages.length===0&&completion.provider_executions===0);
  ok("marker original same target",marker.source===P.original.target_source&&marker.module===P.original.target_module&&marker.automatic_reentry_allowed===false);
  ok("original ready dual marker links",eq(marker.ready,marker.three_provider_ready)&&eq(marker.ready,P.original.expected_ready));
  for(const k of ["config","adapter"])ok("marker "+k+" actual pin",eq(marker[k],P.original["expected_"+k])&&eq(marker[k],S["original"+k[0].toUpperCase()+k.slice(1)].pin));
  for(const k of ["fresh_authority","reservation","current_consumption"])ok("marker authority "+k,eq(marker[k],S.originalGuard.pin));
  ok("original source and module",P.original.target_source==="6f47e9ca23a8d82a120f1a34b7ededd04edccbae"&&P.original.target_module==="P196.Direct196Overflow.BSavedSevenPathEighthObstructions");
  ok("source/audit queries remain4/8/4",eq([target.source_queries.length,target.imported_axiom_queries.length,target.audit_queries.length],[4,8,4]));
  ok("source literal surface4",target.literal_declarations===4&&target.public_theorem_declarations===2&&target.predicate_declarations===2);
  ok("four ordered stages",[...P.stages].map(x=>x.kind).join(",")==="compile,default_replay,imported_axiom_audit,full_literal_audit");
  ok("exact stage query events",eq(P.stages.map(x=>x.expected_queries),[4,0,8,4]));
  for(const st of P.stages){
    const row=P.selections.find(x=>x.role==="stage_"+st.kind);
    ok("stage selector "+st.kind,row.unique_component_suffix.endsWith("/evidence/"+st.log_path)&&st.label+".log"===st.log_path.slice(5)&&eq(st.expected_log,row.expected));
    const input=Object.values(S).find(x=>x.pin.git_blob===st.expected_log.git_blob);
    ok("whole original stage log pin "+st.kind,!!input&&eq(input.pin,st.expected_log));
  }
  for(const [role,prefix]of [["source","source"],["audit","audit"],["imported_axiom","imported_axiom"]]){
    const row=P.auxiliary_verification.find(x=>x.role===role),p=original.inputs[role].pin;
    ok("archived "+role+" exact control pin",eq(row.expected,p)&&row.unique_component_suffix==="saved_seven_firstentry_6f47e9_v1/"+original.inputs[role].path);
    ok("target "+role+" identity",p.git_blob===target[prefix+"_git_sha1"]&&eq([p.bytes,p.sha256],target[prefix+"_pin"]));
    const mapped=doc("originalInputMap").files.filter(x=>x.path===original.inputs[role].path);
    ok("original staged "+role+" identity",mapped.length===1&&eq(mapped[0].pin,p));
  }
  ok("source plan exact original target",P.auxiliary_verification.find(x=>x.role==="plan").expected.git_blob===target.source_plan_git_sha1);
  ok("original target full immutable pin",eq(P.auxiliary_verification.find(x=>x.role==="target").expected,S.originalTarget.pin));
  const providerKeys=Object.keys(original.provider_basis.providers).sort();
  ok("exact three provider keys",eq(providerKeys,Object.keys(originalPlan.providers).sort())&&providerKeys.length===3);
  for(const m of providerKeys)for(const k of ["source","object"])for(const f of ["bytes","sha256","git_blob"])
    ok("original provider identity "+m+" "+k+" "+f,original.provider_basis.providers[m][k][f]===originalPlan.providers[m][k][f]);
  ok("metadata path retained without false object acquisition",C.includes('for key in ("bytes","sha256","git_blob")')&&src("writeScope").includes("three original provider metadata pairs"));
  const observation=doc("evidence:diagnostics/NATIVE_OBSERVATION.json");
  ok("original observation source links",observation.source===P.original.target_source&&eq(observation.report,P.original.expected_report)&&eq(observation.completion,P.original.expected_completion)&&eq(observation.source_consumption,P.original.expected_consumption));
  ok("original native process whole equality",eq(observation.process,doc("evidence:diagnostics/native_entry/PROCESS_RESULT.json")));
  const prep=doc("evidence:diagnostics/PREPARATION_OBSERVATION.json"),dispatch=doc("evidence:diagnostics/NATIVE_DISPATCH_ONCE.json");
  ok("original preparation ready link",eq(prep.ready,P.original.expected_ready)&&prep.provider_count===3&&prep.context_files===9&&prep.preparation_native_actions===0);
  ok("original native dispatch ready link",eq(dispatch.actual_preparation_ready,P.original.expected_ready)&&dispatch.source===P.original.target_source);
  for(const r of P.selections.filter(x=>/preflight_process/.test(x.role))){
    const v=Object.values(S).find(x=>x.pin.git_blob===r.expected.git_blob),p=JSON.parse(v.body);
    ok("actual original preflight process "+r.role,p.exit_code===0&&p.processes_started===1&&p.reaped===true&&p.timed_out===false&&p.interrupted_or_failed===false);
  }
  ok("original14 stderr historical complete",/Ran 14 tests in /.test(src("evidence:diagnostics/pure_original_preflight/STDERR.txt"))&&src("evidence:diagnostics/pure_original_preflight/STDERR.txt").trimEnd().endsWith("OK"));
  ok("eight-test transcript pending raw custody qualification",P.auxiliary_verification.find(x=>x.role==="three_preflight_stderr").expected===null&&src("writeScope").includes("no separately held pre-publication raw pin"));
  ok("mandatory original14/8 transcript joins before publication",C.includes('("original_preflight_process","original_preflight_stderr",14)')&&C.includes('("three_preflight_process","three_preflight_stderr",8)')&&C.includes('transcript.rstrip().endswith("OK")'));
  const frag=doc("evidence:PARTIAL_REPORT_FRAGMENTS.json");
  ok("report fragments retain incomplete status",frag.complete===false&&eq(frag.original,P.original.expected_report));
  for(const f of frag.fragments)ok("original fragment exact "+f.kind,eq(H.pin(f.utf8),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}));
  ok("raw full report not claimed acquired",I.qualification.includes("full report, READY, accepted object, work copy")&&I.actions.artifact_download===0);
  const bootstrap=JSON.parse(W.match(/EXPECTED=(\{[^\n]+\})/)[1]);
  ok("workflow exact bootstrap pin",eq(bootstrap,S.controller.pin));
  ok("workflow exact CLI source pin",W.includes("python3 -B publish_original_blobs.py "+S.controller.pin.git_blob));
  ok("controller exact plan pin",eq(JSON.parse(C.match(/^PLAN_PIN=(\{.*\})$/m)[1]),S.plan.pin));
  for(const k of ["script","workflow","plan"])ok("activation "+k+" pin",eq(A[k],S[k==="script"?"controller":k].pin));
  for(const k of ["script","workflow","plan"])ok("peer contract "+k+" pin",eq(stage.exact_peer_contract[k],S[k==="script"?"controller":k].pin));
  ok("peer status exact controlled",stage.exact_peer_contract.status==="PASS_HOSTED6F47E9_BOUNDED_BLOB_PUBLICATION_REVIEW"&&C.includes('peer["status"]=="PASS_HOSTED6F47E9_BOUNDED_BLOB_PUBLICATION_REVIEW"'));
  ok("stage and activation allowlist exact",eq(stage.publication_allowlist.original_roles,P.selections.map(x=>x.role))&&eq(stage.exact_peer_contract.write_policy,P.write_policy));
  for(const file of stage.required_stage_files)ok("stage leaf pin "+file.path,file.mode==="100644"&&Object.values(S).some(x=>eq(x.pin,{bytes:file.bytes,sha256:file.sha256,git_blob:file.git_blob})));
  ok("only newly added control child",C.includes('len(diff["files"])==1')&&C.includes('diff["files"][0]["status"]=="added"')&&C.includes('[p["sha"] for p in head["parents"]]==[parent]'));
  ok("exact original artifact success metadata",C.includes('run["conclusion"]=="success"')&&C.includes('job["conclusion"]=="success"')&&C.includes('artifact["digest"]=="sha256:"+DIGEST'));
  ok("no nested wrapper helper",newBlocks.has("verified_original")&&!newBlocks.has("verified_wrapper")&&!C.includes("RECOVERY1_WRAPPER.zip"));
  ok("one original read path",newBlocks.get("main").includes("original_raw=download()")&&(C.match(/original_raw=download\(\)/g)||[]).length===1);
  ok("all verification before post dispatch",C.indexOf("selected,copies,verified_archive")<C.indexOf("PREWRITE_AUTHORIZED=True")&&C.indexOf('save_local("PREWRITE_VERIFIED.json"')<C.indexOf("PREWRITE_AUTHORIZED=True")&&C.indexOf("PREWRITE_AUTHORIZED=True")<C.lastIndexOf("publish_one(index)"));
  ok("full original archive preserved before parsing",newBlocks.get("main").indexOf('save_local("archive/HOSTED6F47E9_VERIFIED_ORIGINAL.zip"')<newBlocks.get("main").indexOf("verified_original("));
  ok("all selected expected pins checked",C.includes('bind_original(raw,spec["expected"],role+" fixed original bytes")')&&P.selections.every(x=>x.expected!==null));
  ok("all archive members streamed and checked",C.includes('for item in sorted(items,key=lambda x:x.filename):')&&C.includes('member_pin(reader,item,item.filename in retained_names)'));
  ok("auxiliary files excluded from POST queue",C.includes('selected={role:all_verified[role] for role,_suffix in SELECTORS}')&&C.includes('"auxiliary_original_members_verified_not_posted":auxiliary'));
  ok("compact terminal bound remains",C.includes("MAX_LOG_BYTES=65536")&&C.includes("size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES"));
  ok("partial unknown outcome preserved",C.includes('"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"')&&C.includes('"original_archive_preserved":'));
  // Pure models of the inherited path/suffix/queue contracts; no archive, HTTP or Python action.
  const safePath=(p,dir=false)=>typeof p==="string"&&p.length>0&&p.length<=1024&&!/[\0\\:]/.test(p)&&!p.startsWith("/")&&(dir&&p.endsWith("/")?p.slice(0,-1):p).split("/").every(x=>x!==""&&x!=="."&&x!=="..");
  for(const [p,want]of [["a/b.json",true],["a/../b",false],["/absolute",false],["a//b",false],["a\\b",false],["a:b",false],["./a",false],["a\u0000b",false]])
    ok("path boundary "+JSON.stringify(p),safePath(p)===want);
  const suffix=(names,s)=>names.filter(x=>x===s||x.endsWith("/"+s)).length===1;
  ok("exact unique suffix through common parent",suffix(["home/runner/work/a/"+P.selections[0].unique_component_suffix],P.selections[0].unique_component_suffix));
  ok("ambiguous suffix rejected",!suffix(["a/x/y","b/x/y"],"x/y"));
  ok("substring suffix rejected",!suffix(["a/notx/y"],"x/y"));
  const queue=[];
  for(const row of P.selections){let old=queue.find(x=>x.pin.git_blob===row.expected.git_blob);if(old){ok("duplicate raw pin agreement "+row.role,eq(old.pin,row.expected));old.roles.push(row.role);}else queue.push({pin:row.expected,roles:[row.role]});}
  ok("fixed queue actual identity count",queue.length===12&&queue.filter(x=>x.roles.length===2).length===2);
  ok("manifest last separate write",newBlocks.get("main").includes('queue.append({"roles":["manifest"],"original":manifest_pin,"raw":manifest_raw})'));
  for(const [attempted,verified,want]of [[0,0,"NOT_STARTED"],[1,0,"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"],[4,3,"UNKNOWN_OR_UNCONFIRMED_NO_RETRY"],[13,13,"VERIFIED"]]){
    const got=!attempted?"NOT_STARTED":attempted===verified?"VERIFIED":"UNKNOWN_OR_UNCONFIRMED_NO_RETRY";
    ok("partial write outcome model "+attempted+"/"+verified,got===want);
  }
  for(const [k,v]of Object.entries(I.actions))ok("author action count "+k,v===0);
  const failed=checks.filter(x=>!x.ok);
  return {schema:"P196_HOSTED6F47E9_PUBLISHER_AUTHOR_CHECK_RESULT_V1",
    status:failed.length?"FAILED_AUTHOR_CHECKS":"PASS_SOURCE_IDENTITY_DELTA_AND_BOUNDARY_MODELS",
    passed:checks.length-failed.length,failed:failed.length,checks,
    qualification:"Executed JavaScript source/metadata comparisons and pure boundary models only. Python, archive, network publication and native paths remain unexecuted by this author. Runtime verification of the pinned original archive is mandatory."};
};
