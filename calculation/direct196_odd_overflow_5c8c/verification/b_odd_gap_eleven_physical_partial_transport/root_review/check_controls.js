function checkPartialTransport(bodies,baseline,delta,inventory,previous,manifest,members,plan,hash){
 const checks=[],put=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const apply=(s,groups,back)=>{for(const g of back?groups.slice().reverse():groups){const a=back?g.after:g.before,b=back?g.before:g.after;if(s.split(a).length-1!==g.count)throw Error("delta count "+g.id);s=s.split(a).join(b);}return s;};
 for(const b of delta.bindings){
  const p=b.path,o=baseline[p],n=bodies[p],g=delta.groups[p];
  for(const[k,s,pin]of [["baseline",o,b.baseline],["candidate",n,b.selected]])put(k+" whole identity "+p,hash.bytes(s)===pin.bytes&&hash.sha256(s)===pin.sha256&&hash.git(s)===pin.git_blob);
  put("complete forward delta "+p,apply(o,g,false)===n);put("complete inverse delta "+p,apply(n,g,true)===o);put("exact group count "+p,g.length===b.literal_group_count);
 }
 for(const f of manifest.files){const s=bodies[f.path];put("manifest actual body "+f.path,s!==undefined&&hash.bytes(s)===f.bytes&&hash.sha256(s)===f.sha256&&hash.git(s)===f.git_blob);}
 const oldMap=new Map(previous.workflows.map(w=>[w.path,w.body]));for(const[p,s]of Object.entries(baseline))if(p.startsWith(".github/workflows/"))oldMap.set(p,s);
 const actualDir=new Map(inventory.actual_directory_rows.map(r=>[r.path,r]));
 const selected=[];
 for(const row of inventory.rows){
  const old=oldMap.get(row.path),now=row.body,dir=actualDir.get(row.path);
  put("prior authenticated workflow identity "+row.path,old!==undefined&&hash.git(old)===row.before.git_blob&&hash.sha256(old)===row.before.sha256&&hash.bytes(old)===row.before.bytes);
  put("directory and original body agree "+row.path,dir?.sha===row.before.git_blob&&dir?.size===row.before.bytes);
  put("selected whole workflow identity "+row.path,hash.git(now)===row.after.git_blob&&hash.sha256(now)===row.after.sha256&&hash.bytes(now)===row.after.bytes);
  const lines=now.split("\n"),start=lines.findIndex(x=>/^on:/.test(x));let end=start+1;while(end<lines.length&&(/^\s/.test(lines[end])||lines[end]===""||/^#/.test(lines[end])))end++;const ev=lines.slice(start,end).join("\n");
  const push=ev.split("\n").findIndex(x=>/^  push:/.test(x));let patterns=[];
  if(push>=0){
   const el=ev.split("\n");let i=push+1;while(i<el.length&&!/^  \S/.test(el[i])){
    const m=el[i].match(/^    branches:\s*(.*)$/);
    if(m){if(m[1].trim()){const a=m[1].trim();if(!a.startsWith("[")||!a.endsWith("]"))throw Error("unsupported branches");patterns=a.slice(1,-1).split(",").map(v=>v.trim().replace(/^["']|["']$/g,""));}else{for(let j=i+1;j<el.length&&/^      - /.test(el[j]);j++)patterns.push(el[j].slice(8).trim().replace(/^["']|["']$/g,""));}}
    if(/^    branches-ignore:/.test(el[i]))throw Error("unexpected inverse filter");
    i++;
   }
   if(!patterns.length||patterns.some(x=>/[*?!\[\]]/.test(x)))throw Error("unreviewed nonliteral branch filter");
  }
  put("actual literal branch parse "+row.path,JSON.stringify(patterns)===JSON.stringify(row.literal_branch_filters)&&(push>=0)===row.has_push);
  const matches=push>=0&&patterns.includes(plan.reserved_branch);put("selector result "+row.path,matches===row.matches_reserved_branch);if(matches)selected.push(row.path);
  put("only declared workflow changed "+row.path,(old!==now)===row.changed&&(row.changed||old===now));
 }
 put("actual directory covers forty unique workflows",actualDir.size===40&&inventory.rows.length===40&&new Set(inventory.rows.map(r=>r.path)).size===40);
 put("sole automatic collector",JSON.stringify(selected)===JSON.stringify([plan.expected_workflow]));
 const ep="calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1/extract_gate22_outputs.py",src=bodies[ep];
 function tuple(name){const m=src.match(new RegExp("^"+name+" = \\(([\\s\\S]*?)\\n\\)","m"));if(!m)throw Error("tuple");return Array.from(m[1].matchAll(/"([^"]+)"/g),m=>m[1]);}
 put("exact ordered thirty-six original texts",JSON.stringify(tuple("MEMBERS"))===JSON.stringify(members.text_members)&&members.text_members.length===36);
 put("exact two binary originals",JSON.stringify(tuple("BINARY_MEMBERS"))===JSON.stringify(members.binary_members)&&members.binary_members.length===2);
 put("thirty-eight unique fixed safe original paths",new Set([...members.text_members,...members.binary_members]).size===38&&[...members.text_members,...members.binary_members].every(p=>!p.startsWith("/")&&!p.split("/").includes("..")));
 put("failed audit is the first hash-bound sentinel",members.text_members[0]===members.sentinel.member&&src.includes('AUDIT_SHA = "'+members.sentinel.sha256+'"')&&src.indexOf('if member == MEMBERS[0]:')<src.indexOf("dest = out / member"));
 const tokens=['RUN = '+plan.producer.run_id,'JOB = '+plan.producer.job_id,'ARTIFACT = '+plan.producer.artifact.id,'SIZE = '+plan.producer.artifact.size_in_bytes,'SOURCE = "'+plan.native_source+'"','NAME = "'+plan.producer.artifact.name+'"','ZIP_SHA = "'+plan.producer.artifact.digest.slice(7)+'"','READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"','len(names) <= 10000','file_size <= 1048576','0 < info.file_size <= 16 * 1048576','source.read(1048576)','"GITHUB_RUN_ATTEMPT"] == "1"','len(raw) == SIZE and sha(raw) == ZIP_SHA','"new_acceptance_claimed": False'];
 for(const s of tokens)put("retained actual transport guard "+s,src.includes(s));
 put("declared binary size printed before unchanged cap",src.indexOf('print("ORIGINAL_BINARY_DECLARED ')<src.indexOf('need(0 < info.file_size <= 16 * 1048576'));
 put("no proof process or nested-archive parsing",!/\bsubprocess\b|os\.system|os\.popen|lean4checker|extractall|marshal|pickle/.test(src)&&(src.match(/zipfile\.ZipFile/g)||[]).length===1);
 const out=bodies[plan.expected_workflow];for(const s of ["timeout-minutes: 5","ulimit -v 2097152","ulimit -t 300","ulimit -c 0","contents: read","actions: read","persist-credentials: false","cancel-in-progress: false",hash.sha256(src)])put("collector preserved guard "+s,out.includes(s));
 put("native workflow manual only",bodies[plan.manual_native_workflow].startsWith("name: Direct196 odd-gap eleven original prefix-three continuation\non:\n  workflow_dispatch:\n"));
 put("fixed writer output count42",members.counts.original_members===38&&members.counts.texts===36&&members.counts.binaries===2&&38+3+1===members.counts.total_compact_regular_files_if_complete);
 put("partial action boundary not complete acceptance",members.whole_target_status==="INCOMPLETE"&&members.partial_target.object_hash==="PENDING_ACTUAL_COMPACT_CUSTODY"&&members.acceptance_json_selected===false&&plan.observed.partial_successful_actions===3&&plan.observed.new_complete_targets===0);
 put("unchanged source and audit repair remain separately bound",plan.future_continuation_not_implemented.unchanged_source_sha256==="335a093e2ad1051f8bbb1dd556ffd6aaf123674643483662410046bd2a22ef76"&&plan.future_continuation_not_implemented.required_fresh_actions===109);
 return{status:"INDEPENDENT_CONTROLS_REVIEW_PASS_PENDING_FRESH_OWNER_GATES",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,matching_workflows:selected,scope:"Static exact-body and control-flow review only. No original/action/object/archive acquisition, native invocation, branch or ref change; no target acceptance."};
}
