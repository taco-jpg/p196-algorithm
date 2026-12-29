function verify(Z,H){
 const checks=[];function ck(name,value){checks.push({name,pass:!!value});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), parse=n=>JSON.parse(Z.files[n]);
 const sort=o=>Array.isArray(o)?o.map(sort):o&&typeof o==="object"?Object.fromEntries(Object.keys(o).sort().map(k=>[k,sort(o[k])])):o;
 const pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1);};
 const leaf=Object.fromEntries(Z.tree.tree.map(x=>[x.path,x]));
 const F=Z.files,B=JSON.parse(Z.binding),C=JSON.parse(Z.contract),S=parse("scope.json"),D=parse("PROGRAM_DELTA.json"),R=parse("custody/READY_PROGRAM_DELTA.json"),X=parse("schema-repair/SOURCE_CORRECTION.json");
 ck("actual immutable source and binding",Z.source.sha==="3522995eb1e6e83402eb7e692ba7d050cfd4e673"&&Z.source.tree.sha==="f3668bdbf36ff7f31423b2c5fe4ba6a8e794de26"&&Z.binding_meta.parents.length===1&&Z.binding_meta.parents[0].sha===Z.source.sha&&B.source_commit===Z.source.sha&&B.source_tree===Z.source.tree.sha);
 ck("complete source subtree metadata",!Z.tree.truncated&&Z.tree.sha===B.preparation_tree&&Z.tree.sha==="6cfa1eca9d07b1bb0843a7be36d24f1be7d3acb2");
 ck("contract binding current",C.reviewed_commit===Z.source.sha&&C.source_identity_binding_pending===false&&C.required_report_schema==="p196-next-six-low-high-return-control-review-v1");
 ck("current contract exact pin",pin(Z.contract,B.current_control_contract_pin));
 for(const [n,s] of Object.entries(F)){const p=H(s),l=leaf[n];ck("whole source leaf "+n,l&&l.type==="blob"&&l.mode==="100644"&&l.sha===p.git_blob&&l.size===p.bytes);}
 ck("102 roles",Object.keys(C.roles).length===102&&eq(C.roles,B.roles));
 for(const [k,p] of Object.entries(C.roles)){const n=p.path.slice(Z.prefix.length+1),l=leaf[n];ck("role "+k,p.path.startsWith(Z.prefix+"/")&&l&&l.sha===p.git_blob&&l.size===p.bytes&&l.mode==="100644");if(F[n]!==undefined)ck("role whole pin "+k,pin(F[n],p));}
 ck("99 source input pins",Object.keys(B.input_pins).length===99);
 for(const [n,p] of Object.entries(B.input_pins)){const l=leaf[n];ck("input "+n,l&&l.type==="blob"&&l.sha===p.git_blob&&l.size===p.bytes);}
 for(const [kind,count] of [["actual_control_copy_leaves",132],["actual_executable_copy_leaves",123]]){ck(kind+" count",B[kind].length===count);for(const q of B[kind]){const l=leaf[q.path];ck(kind+" "+q.path,l&&l.sha===q.sha&&l.size===q.size&&l.mode===q.mode);}}
 function frames(label,before,after,d){let v=before;ck(label+" before pin",pin(before,d.before));for(let i=0;i<d.frames.length;i++){const f=d.frames[i];ck(label+" forward "+i,v.slice(f.at,f.at+f.before.length)===f.before);v=v.slice(0,f.at)+f.after+v.slice(f.at+f.before.length);}ck(label+" forward whole",v===after);ck(label+" after pin",pin(after,d.after));for(let i=d.frames.length-1;i>=0;i--){const f=d.frames[i];ck(label+" inverse "+i,v.slice(f.at,f.at+f.after.length)===f.after);v=v.slice(0,f.at)+f.before+v.slice(f.at+f.after.length);}ck(label+" inverse whole",v===before);}
 frames("controller",Z.baseline.controller,F["prepare_next_history_gate.py"],D.controller);
 frames("reader",Z.baseline.reader,F["git_origin_cache.py"],D.reader);
 frames("workflow",Z.baseline.workflow,F["research-serotine95-next-history.yml.txt"],D.workflow);
 frames("helper",Z.baseline.helper,F["source_review_contract.py"],D.source_review_helper);
 frames("installer",Z.baseline.conditionalInstaller,F["restore_received_task51_high_family.py"],R.installer);
 ck("exact frame counts",D.controller.frames.length===56&&D.reader.frames.length===2&&D.workflow.frames.length===32&&D.source_review_helper.frames.length===1&&R.installer.frames.length===2);
 const ctrl=F["prepare_next_history_gate.py"],helper=F["source_review_contract.py"],allow=parse("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 const currentSchema="p196-next-six-source-review-schema-allowlist-v1";
 ck("explicit helper controller allowlist schema equality",allow.schema===currentSchema&&helper.includes('schemas["schema"] == "'+currentSchema+'"')&&ctrl.includes(currentSchema)&&!helper.includes("p196-next-eight-source-review-schema-allowlist-v1"));
 ck("one helper identifier correction",X.rejected_source==="e5b213e1e1eaaf4dc5d7e466710879c4cb6eb05d"&&D.source_review_helper.frames[0].before==="p196-next-eight-source-review-schema-allowlist-v1"&&D.source_review_helper.frames[0].after===currentSchema);
 const begin=ctrl.indexOf("    def stage("),end=ctrl.indexOf("    def execute(",begin),stage=ctrl.slice(begin,end);
 ck("literal strict native stage",stage===Z.baseline.stage&&pin(stage,B.strict_native_stage)&&H(stage).bytes===5290);
 const functionBlocks=s=>{const a=[...s.matchAll(/^(?:def |class )([A-Za-z0-9_]+)[^\n]*/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index||s.length)]));};
 const cb=functionBlocks(ctrl),conditional=functionBlocks(Z.baseline.conditionalController);
 ck("all28 controller blocks retained",Object.keys(cb).length===28&&Object.keys(conditional).length===28&&Object.keys(cb).every(k=>cb[k]===conditional[k]));
 ck("fixed 8GiB and1200s",ctrl.includes("CAP=8*1024**3")||ctrl.includes("CAP = 8*1024**3")||ctrl.includes("CAP=8*1024*1024*1024"));
 ck("workflow limits retained",F["research-serotine95-next-history.yml.txt"].includes("ulimit -v 8388608")&&F["research-serotine95-next-history.yml.txt"].includes("timeout --signal=TERM --kill-after=10s 1200")&&F["research-serotine95-next-history.yml.txt"].includes('LEAN_NUM_THREADS: "1"'));
 ck("author readiness without activation",ctrl.includes("RECOVERY_INPUTS_READY=True")&&S.status==="PREPARED"&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null);
 ck("five freeze fields only",eq(C.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("two distinct nonauthor controls",C.controls_required.length===2&&C.distinct_reviewer_strings_required===true&&C.excluded_runtime_author_agent==="/root/v1_minimal_review"&&ctrl.includes("assert len(reviewers)==len(set(reviewers))==2"));
 ck("scope six/fifteen/eighteen/141",S.new_module_count===6&&S.new_endpoint_count===15&&S.new_native_stages===18&&S.old_module_count===141&&S.provider_union_count===141);
 ck("zero existing proof and metadata operations",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false);
 ck("all restoration pending flags false",Object.entries(S).filter(([k])=>k.endsWith("_binding_pending")).every(([,v])=>v===false));
 ck("target descriptor canonical exact",H(JSON.stringify(sort(S.targets))).sha256===C.target_descriptor_sha256);
 const oldScope=JSON.parse(Z.baseline.scope),targets=S.targets;
 ck("old first2 excluded and suffix order exact",eq(targets.map(t=>t.module),oldScope.targets.slice(2).map(t=>t.module))&&eq(targets.map(t=>t.endpoints.length),[1,3,1,2,7,1]));
 for(const t of targets){const sn=t.source_path.slice(Z.prefix.length+1),an=t.audit_path.slice(Z.prefix.length+1),body=F[sn],audit=F[an],review=JSON.parse(F["source-reviews/"+t.module.split(".").pop()+"/COMBINED_REVIEW.json"]);
  ck("complete target source "+t.module,pin(body,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
  ck("complete imported audit "+t.module,pin(audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  ck("genuine actual target "+t.module,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0&&eq(review.blockers,[])&&review.reviewed_commit===t.review_snapshot_commit&&review.module===t.module&&eq(review.endpoints,t.endpoints));
  const publics=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>[t.module+"."+m[1],body.slice(m.index+m[0].length,body.indexOf(":=",m.index+m[0].length))]);
  const audits=[...audit.matchAll(/^example\b/gm)].map(m=>audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)));
  ck("complete public endpoint order "+t.module,eq(publics.map(x=>x[0]),t.endpoints)&&audits.length===publics.length);
  for(let i=0;i<publics.length;i++){const [name,raw]=publics[i],expanded=audits[i];ck("full public imported genuine type "+name,raw.trim()===expanded.trim()&&raw.trim()===review.full_public_types[name]&&expanded.trim()===review.full_expanded_types[name]);}
  ck("source imports retained "+t.module,eq([...body.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports));
  ck("current schema and representation "+t.module,allow.per_module[t.module]===review.schema&&allow.representation_per_module[t.module]===t.source_review_representation&&allow.reviewed_snapshot_commit_per_module[t.module]===review.reviewed_commit);
 }
 const U=parse("PROVIDER_UNION141.json"),old=JSON.parse(Z.baseline.union139),P=parse("PROJECT_CLOSURE.json"),plan=parse("EXTRA_RECEIVED_TASK51_HIGH_FAMILY_PLAN.json");
 ck("141 providers and282 files ready",U.provider_count===141&&U.ready_provider_count===141&&U.source_object_files===282&&U.ready_source_object_files===282&&U.providers.length===141);
 ck("139 complete provider rows retained",eq(U.providers.slice(0,139),old.providers));
 const fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 for(let i=0;i<141;i++)ck("provider full seven-field projection "+i,eq(P.old_modules[i],Object.fromEntries(fields.map(k=>[k,U.providers[i][k]]))));
 ck("acyclic147/287 graph",P.project_order.length===147&&new Set(P.project_order).size===147&&Object.values(P.project_edges).reduce((n,a)=>n+a.length,0)===287&&Object.entries(P.project_edges).every(([m,a])=>a.every(x=>P.project_order.indexOf(x)>=0&&P.project_order.indexOf(x)<P.project_order.indexOf(m))));
 ck("accepted pair exact import-only",U.providers.slice(139).every(p=>p.restoration==="received_task51_high_family"&&p.accepted_key===null&&p.accepted_proof_replay_allowed===false&&!targets.some(t=>t.module===p.module)));
 ck("actual admitted pair descriptor",plan.status==="VERIFIED_RECEIVED_MEMBERS"&&plan.provider_count_before===139&&plan.provider_count_after===141&&plan.groups.length===1&&plan.groups[0].selected_member_count===17&&plan.groups[0].descriptor_origin.commit==="9d04abc25fd3be8fc77ab94e50f53485e1d3487c"&&plan.root_custody_admission.commit==="844d027248a774491b833205fa737f1fb62ae0a0");
 const M=parse("GIT_ORIGIN_CACHE_MANIFEST.json");
 ck("740 cache addresses/191 commits/63 opaque",M.entries.length===740&&new Set(M.entries.map(x=>x.original_commit)).size===191&&M.entries.filter(x=>x.content_kind!=="utf8").length===63);
 ck("cache addresses unique",new Set(M.entries.map(x=>x.original_commit+":"+x.original_path)).size===740);
 for(const e of M.entries){const n=e.cache_path.slice(Z.prefix.length+1),l=leaf[n],g=e.expected.git_blob||e.expected.git_blob_sha1;ck("cache exact "+e.original_commit+":"+e.original_path,e.cache_path.startsWith(Z.prefix+"/origin-cache/")&&l&&l.sha===g&&l.size===e.expected.bytes&&l.type==="blob"&&e.original_leaf.sha===g&&e.original_leaf.size===e.expected.bytes);}
 const grafts=parse("ORIGINAL_GIT_BINDINGS.json").grafts;ck("111 retained physical members",grafts.length===111);for(const e of grafts){const l=leaf[e.path];ck("physical exact "+e.path,l&&l.sha===e.git_blob&&l.size===e.bytes&&l.mode==="100644");}
 ck("pair source preservation runtime guard",ctrl.includes("old139_snapshot=canonical_json(old)")&&ctrl.includes('canonical_json({m:old[m] for m in EXPECTED_UNION139_MODULES})==old139_snapshot'));
 ck("accepted replay never authorized",plan.original_endpoint_requests===0&&plan.accepted_proof_replays===0&&plan.native_processes===0&&plan.ref_mutations===0);
 return {schema:"root95-six-current-source-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Fresh current source, complete interfaces and actual metadata checks only. No native proof, parser, original acquisition or archive operation."};
}
module.exports={verify};