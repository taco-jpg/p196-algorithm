function reachedPathActualAdmission(p,H){
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x));
 function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
 const T=p.typed,C=JSON.parse(p.catalog),P=JSON.parse(p.providers),M=JSON.parse(p.manifest),s=T.supplemental_input,out=T.expected_output,f=out.files[0],fence=String.fromCharCode(96).repeat(3);
 const frozen=clone(M);frozen.status=T.freeze_overlay.status;frozen.review_evidence.current_distinct_control_review=T.freeze_overlay.current_distinct_control_review;frozen.review_evidence.Root_freeze_review=T.freeze_overlay.Root_freeze_review;
 const mid=H(JSON.stringify(frozen,null,2)+"\n"),selected=[...p.controller.match(/^TARGET_SOURCES = \(([^\n]+)\)/m)[1].matchAll(/"([a-f0-9]{40})"/g)].map(x=>x[1]);
 const getLiteral=name=>JSON.parse(p.controller.match(new RegExp("^"+name+" = ([^\\n]+)$","m"))[1]);
 const begin=getLiteral("ROOT_ADMISSION_BEGIN"),end=getLiteral("ROOT_ADMISSION_END"),owner=Number(p.controller.match(/^OWNER_ANCHOR = (\d+)$/m)[1]);
 const match=p.controller.match(/^    if len\(ids\) > (\d+) or len\(ids\) != len\(set\(ids\)\) or any\(source not in TARGET_SOURCES for source in ids\):$/m);
 if(!match)throw Error("Actual Python cardinality clause not matched exactly");const bound=Number(match[1]);
 const schema=p.controller.match(/block\.get\("schema"\) != "([^"]+)"/)[1];
 const commit=s.original_successes[0].full_creation_commit;
 function accept(body,cm,allowAbsent=false){
  const nb=body.split(begin).length-1,ne=body.split(end).length-1;
  if(nb===0&&ne===0&&allowAbsent)return null;
  if(nb!==1||ne!==1)throw Error("unique delimiters");
  const a=body.indexOf(begin)+begin.length,b=body.indexOf(end);if(a>=b)throw Error("delimiter order");
  const raw=body.slice(a,b).trim();if(raw.includes(fence))throw Error("raw JSON only");const block=JSON.parse(raw);
  if(!block||typeof block!=="object"||Array.isArray(block)||!eq(Object.keys(block).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort())||typeof block.run_id!=="string"||!Number.isInteger(block.run_attempt)||!Array.isArray(block.entries))throw Error("exact7 typed block");
  if(block.schema!==schema||block.repository!==M.repository||block.run_id!==String(s.run.id)||block.run_attempt!==1||block.head!==s.run.head_sha||!eq(block.manifest,mid))throw Error("actual run/manifest");
  if(block.entries.some(e=>!e||typeof e!=="object"||Array.isArray(e)))throw Error("entry object");
  const ids=block.entries.map(e=>e.source_git_blob);if(ids.length>bound||ids.length!==new Set(ids).size||ids.some(id=>!selected.includes(id)))throw Error("actual source set");
  const matches=block.entries.filter(e=>e.source_git_blob===C.sources[0].source_identity.git_blob);if(matches.length===0&&allowAbsent)return null;if(matches.length!==1)throw Error("one actual supported result");
  const e=matches[0],req={repository_full_name:M.repository,branch:M.branch,path:f.path,content_identity:f.content_identity,sha_argument_supplied:false};
  if(e.tool!=="mcp__codex_apps__github_create_file"||!eq(e.request,req)||e.response_disposition!=="ORIGINAL_SUCCESS_RESULT_COLLECTED")throw Error("exact supported create request");
  if(!e.response||!eq(Object.keys(e.response),["commit_sha"])||!/^[a-f0-9]{40}$/.test(e.response.commit_sha||""))throw Error("exact response");
  if(cm.sha!==e.response.commit_sha||cm.parents.length!==1||cm.files.length!==1||cm.files[0].filename!==f.path||cm.files[0].status!=="added"||cm.files[0].sha!==f.content_identity.git_blob)throw Error("exact sole-added commit");
  return true;
 }
 const asBody=x=>begin+"\n"+JSON.stringify(x,null,2)+"\n"+end;
 const originalBlock=out.admission,negatives=[];
 const mutations=[
 ["empty entries",x=>x.entries=[]],["duplicate entries",x=>x.entries.push(clone(x.entries[0]))],["foreign source",x=>x.entries[0].source_git_blob="f".repeat(40)],["numeric run id",x=>x.run_id=Number(x.run_id)],["string attempt",x=>x.run_attempt="1"],["second attempt",x=>x.run_attempt=2],["extra block field",x=>x.extra=true],["continuation8field schema",x=>x.original_zero_entry_adoption={}],["wrong schema",x=>x.schema+="x"],["wrong repository",x=>x.repository="other/repository"],["wrong head",x=>x.head="f".repeat(40)],["wrong manifest",x=>x.manifest.git_blob="f".repeat(40)],["unsupported tool",x=>x.entries[0].tool="unsupported"],["SHA argument supplied",x=>x.entries[0].request.sha_argument_supplied=true],["continuation path",x=>x.entries[0].request.path=x.entries[0].request.path.replace("original_source_entries/","original_source_entry_continuations/")],["consumed11f path",x=>x.entries[0].request.path=x.entries[0].request.path.replace(selected[0],"11f662e83c3c16df27b27e6f4b54f593f7ec8532")],["altered binding identity",x=>x.entries[0].request.content_identity.git_blob="f".repeat(40)],["wrong result disposition",x=>x.entries[0].response_disposition="UNKNOWN"],["extra response field",x=>x.entries[0].response.extra=true],["short commit",x=>x.entries[0].response.commit_sha="aaaa"]];
 for(const[label,mutate]of mutations){const x=clone(originalBlock);mutate(x);let rejected=false;try{accept(asBody(x),commit);}catch{rejected=true;}negatives.push({label,rejected});}
 for(const[label,body,cm]of [
 ["duplicated delimiters",begin+"\n"+out.raw_admission+"\n"+end,commit],
 ["reversed delimiters",end+"\n"+JSON.stringify(originalBlock)+"\n"+begin,commit],
 ["Markdown fenced JSON",begin+"\n"+fence+"json\n"+JSON.stringify(originalBlock)+"\n"+fence+"\n"+end,commit],
 ["modified creation file",out.raw_admission,{...commit,files:[{...commit.files[0],status:"modified"}]}],
 ["two creation parents",out.raw_admission,{...commit,parents:commit.parents.concat([{sha:"f".repeat(40)}])}],
 ["wrong creation binding object",out.raw_admission,{...commit,files:[{...commit.files[0],sha:"f".repeat(40)}]}]
 ]){let rejected=false;try{accept(body,cm);}catch{rejected=true;}negatives.push({label,rejected});}
 const providers=P.accepted_pairs.concat(P.compiled_proof_providers);
 const target=C.sources[0],plan=target.imports.filter(x=>x.startsWith("P196.")).map(module=>{const q=providers.find(x=>x.module===module);return {kind:"COPIED_EXACT_PROVIDER",module,source:q.source,object:q.object};});
 const expected={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:M.repository,branch:M.branch,run_id:String(s.run.id),run_attempt:1,head:s.run.head_sha,workflow_id:s.run.workflow_id,workflow_path:M.workflow_path,job_id:s.jobs.jobs[0].id,job_name:M.workflow_job_name,owner_anchor:owner,claim_marker:M.claim_marker,manifest:mid,controller:M.controller_identity,source_catalog:M.source_catalog,provider_catalog:M.provider_catalog,module:target.module,source:target.source_identity,ordered_audits:target.exact_ordered_audit_names,verification_scope:target.verification_scope,proof_claim:target.proof_claim,max_original_compiler_entries:1,probe_artifact:s.probe.id,initial_context_artifact:s.context.id,direct_project_dependency_plan:plan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:M.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:M.global_source_entry_prefix+"/"+selected[0]+".json"};
 const assertions=[
 ["actual one-source bound remains1",bound===1&&selected.length===1],
 ["actual renderer admission accepted",accept(out.raw_admission,commit)===true],
 ["one whole31-field binding equals Python expected projection",Object.keys(expected).length===31&&eq(expected,f.binding)],
 ["binding bytes hash equals expected",eq(H(f.content_utf8),f.content_identity)&&eq(JSON.parse(f.content_utf8),expected)],
 ["new live owner8297535583",owner===8297535583&&expected.owner_anchor===8297535583],
 ["unrelated prior owner blocks do not alter current delimiter parse",accept("<!-- OLD_ADMISSION -->\n{}\n<!-- /OLD_ADMISSION -->\n"+out.raw_admission,commit)===true],
 ["absent admission allowed only under allow_absent",accept("owner reserved, no block",commit,true)===null],
 ["empty typed admission yields absent while waiting",accept(asBody({...originalBlock,entries:[]}),commit,true)===null],
 ["26 actual predicate negatives reject",negatives.length===26&&negatives.every(x=>x.rejected)]
 ].map(([label,pass])=>({label,pass}));
 return {schema:"REACHED_PATH_ACTUAL_PYTHON_ADMISSION_TRANSLATION_REGRESSION_V1",actual_python_clause:match[0].trim(),fixed_source_tuple:selected,bound,assertions,negative_cases:negatives,complete_binding_projection:expected,failures:[...assertions.filter(x=>!x.pass),...negatives.filter(x=>!x.rejected)],qualification:"Exact translation of the existing root_file_creation_authority predicates on real typed renderer output. No Python interpreter, API request, create call, claim or native action is run."};
}
