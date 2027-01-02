function actualLiteralAdmissionRegression(p){
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;}
 const ck=(v,m)=>{if(!v)throw Error(m);};
 const m=JSON.parse(p.manifest),policy=m.zero_entry_continuation_policy,out=p.typed.expected_output,meta=p.typed.supplemental_input;
 const selected=code=>[...code.match(/^TARGET_SOURCES = \(([^\n]+)\)/m)[1].matchAll(/"([0-9a-f]{40})"/g)].map(x=>x[1]);
 function clause(code,ids){
  const exact=code.match(/^    if len\(ids\) > (len\(TARGET_SOURCES\)|[0-9]+) or len\(ids\) != len\(set\(ids\)\) or any\(source not in TARGET_SOURCES for source in ids\):$/m);
  ck(exact,"actual Python cardinality expression changed");
  const targets=selected(code),bound=exact[1]==="len(TARGET_SOURCES)"?targets.length:Number(exact[1]);
  return{expression:exact[0].trim(),bound,ids,rejected:ids.length>bound||ids.length!==new Set(ids).size||ids.some(x=>!targets.includes(x))};
 }
 function validate(body,file,commit){
  const [begin,end]=m.root_binding_details.admission_delimiters;
  ck(body.split(begin).length===2&&body.split(end).length===2,"No unique Root create-file admission block exists");
  const a=body.indexOf(begin)+begin.length,b=body.indexOf(end);ck(a<b,"Root admission delimiters are reversed");
  const raw=body.slice(a,b).trim();ck(!raw.includes("```"),"Root admission must contain raw JSON without Markdown fences");
  const x=JSON.parse(raw);
  ck(x&&typeof x==="object"&&!Array.isArray(x)&&eq(Object.keys(x).sort(),["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"].sort())&&typeof x.run_id==="string"&&Number.isInteger(x.run_attempt)&&Array.isArray(x.entries),"Exact typed eight-field admission required");
  ck(x.schema===policy.current_admission_schema&&x.repository===m.repository&&x.run_id===String(meta.run.id)&&x.run_attempt===1&&x.head===meta.run.head_sha&&eq(x.manifest,file.binding.manifest)&&eq(x.zero_entry_adoption,policy.pins.adoption),"Different original run");
  ck(!clause(p.controller,x.entries.map(e=>e.source_git_blob)).rejected,"Root source-file admission set differs");
  const matches=x.entries.filter(e=>e.source_git_blob===file.binding.source.git_blob);ck(matches.length===1,"Missing exact Root create-file response");
  const e=matches[0],req={repository_full_name:m.repository,branch:m.branch,path:file.path,content_identity:file.content_identity,sha_argument_supplied:false};
  ck(e.tool==="mcp__codex_apps__github_create_file"&&eq(e.request,req)&&e.response_disposition==="ORIGINAL_SUCCESS_RESULT_COLLECTED","Unsupported original create_file authority");
  ck(eq(Object.keys(e.response),["commit_sha"])&&/^[0-9a-f]{40}$/.test(e.response.commit_sha),"Exact original commit response required");
  ck(commit.sha===e.response.commit_sha&&commit.parents.length===1&&commit.files.length===1&&commit.files[0].filename===file.path&&commit.files[0].status==="added"&&commit.files[0].sha===file.content_identity.git_blob,"Exact sole-added creation commit required");
  return{commit:e.response.commit_sha,path:file.path,source:e.source_git_blob};
 }
 const old=JSON.parse(p.old_admission_parsed),oldCard=clause(p.old_controller,old.entries.map(e=>e.source_git_blob)),newCard=clause(p.controller,out.admission.entries.map(e=>e.source_git_blob));
 const assertions=[
 {name:"original two-success admission rejected by exact old len1 clause",pass:oldCard.bound===1&&oldCard.ids.length===2&&oldCard.rejected},
 {name:"real renderer output admitted by exact current len2 clause",pass:newCard.bound===2&&newCard.ids.length===2&&!newCard.rejected}
 ];
 const authorities=out.files.map((f,i)=>validate(out.raw_admission,f,meta.original_successes[i].full_creation_commit));
 assertions.push({name:"both full Python authority translations pass",pass:authorities.length===2});
 assertions.push({name:"dedicated delimiters coexist with old raw block",pass:out.files.every((f,i)=>validate(p.old_raw_admission+"\n"+out.raw_admission,f,meta.original_successes[i].full_creation_commit).commit===authorities[i].commit)});
 const projected=out.files.map((f,i)=>{
  const contract=policy.source_contracts[i],a=p.original_authorities[f.binding.source.git_blob],b=JSON.parse(contract.original_binding_full_utf8);
  Object.assign(b,{schema:policy.current_binding_schema,status:"ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",run_id:String(meta.run.id),run_attempt:1,head:meta.run.head_sha,workflow_id:meta.run.workflow_id,workflow_path:m.workflow_path,job_id:meta.jobs.jobs[0].id,job_name:m.workflow_job_name,claim_marker:m.claim_marker,manifest:f.binding.manifest,controller:m.controller_identity,source_catalog:m.source_catalog,provider_catalog:m.provider_catalog,probe_artifact:meta.probe.id,initial_context_artifact:meta.context.id,global_entry_path:f.path,maximum_total_selected_source_native_entries:1,
   original_run_authority:{run_id:policy.original_run_id,run_attempt:1,head:policy.original_head,job_id:policy.original_job_id,binding_path:a.original_binding_path,binding_identity:a.original_binding_identity,binding_commit:a.original_binding_commit,binding_schema:policy.original_binding_schema,summary_record:a.original_summary_record,evidence:policy.pins,original_native_entries:0,status:a.original_summary_row.status},
   recursive_continuation:false,original_global_entry_path:a.original_binding_path,continuation_entry_path:f.path});
  assertions.push({name:"target"+(i+1)+" complete36-field Python binding projection equals renderer",pass:eq(b,f.binding)&&Object.keys(b).length===36});
  return b;
 });
 const mutations=[
 ["extra admission key",b=>b.extra=true],["numeric run",b=>b.run_id=meta.run.id],["string attempt",b=>b.run_attempt="1"],
 ["wrong head",b=>b.head="e".repeat(40)],["wrong original adoption",b=>b.zero_entry_adoption.git_blob="e".repeat(40)],
 ["wrong frozen manifest",b=>b.manifest.git_blob="e".repeat(40)],["duplicate source",b=>b.entries[1]=clone(b.entries[0])],
 ["third entry",b=>b.entries.push({...clone(b.entries[0]),source_git_blob:"e".repeat(40)})],["foreign source",b=>b.entries[1].source_git_blob="e".repeat(40)],
 ["missing geometry",b=>b.entries.pop()],["old original path",b=>b.entries[1].request.path=policy.source_contracts[1].original_global_path],
 ["SHA supplied",b=>b.entries[1].request.sha_argument_supplied=true],["wrong tool",b=>b.entries[1].tool="unsupported"],
 ["guessed response",b=>b.entries[1].response_disposition="GUESS"],["extra response key",b=>b.entries[1].response.extra=true],
 ["wrong response commit",b=>b.entries[1].response.commit_sha="e".repeat(40)],["wrong binding identity",b=>b.entries[1].request.content_identity.git_blob="e".repeat(40)]
 ];
 const negatives=[];
 for(const[name,mutate]of mutations){const b=clone(out.admission);mutate(b);const raw=m.root_binding_details.admission_delimiters[0]+"\n"+JSON.stringify(b,null,2)+"\n"+m.root_binding_details.admission_delimiters[1];try{validate(raw,out.files[1],meta.original_successes[1].full_creation_commit);negatives.push({name,rejected:false});}catch(e){negatives.push({name,rejected:true,error:String(e.message)});}}
 for(const[name,body]of [["duplicate delimiter",out.raw_admission+"\n"+out.raw_admission],["reversed delimiters",m.root_binding_details.admission_delimiters[1]+"\n{}\n"+m.root_binding_details.admission_delimiters[0]],["fenced JSON",out.raw_admission.replace("\n{","\n```json\n{")]]){
  try{validate(body,out.files[1],meta.original_successes[1].full_creation_commit);negatives.push({name,rejected:false});}catch(e){negatives.push({name,rejected:true,error:String(e.message)});}
 }
 for(const[name,mutate]of [["modified file",c=>c.files[0].status="modified"],["extra creation file",c=>c.files.push(clone(c.files[0]))],["wrong creation identity",c=>c.files[0].sha="e".repeat(40)],["two creation parents",c=>c.parents.push({sha:"e".repeat(40)})]]){
  const c=clone(meta.original_successes[1].full_creation_commit);mutate(c);try{validate(out.raw_admission,out.files[1],c);negatives.push({name,rejected:false});}catch(e){negatives.push({name,rejected:true,error:String(e.message)});}
 }
 return{schema:"LITERAL_TWO_ACTUAL_PYTHON_ADMISSION_REGRESSION_V1",old_cardinality:oldCard,current_cardinality:newCard,assertions,negative_cases:negatives,complete_binding_projections:projected,failures:[...assertions.filter(x=>!x.pass),...negatives.filter(x=>!x.rejected)],qualification:"Exact targeted JS translation of current root_file_creation_authority and extracted old/current Python cardinality predicates against the actual old record and real renderer synthetic output; no Python/native execution."};
}
