"use strict";
/* Independent metadata/source review. No network, Git, Python or native execution.
   Run with: node independent_check.js < independent_inputs.json
   The Python hook is checked by a separately implemented JavaScript contract model;
   mandatory actual Python tests remain required in the reviewed workflow. */
function review(I) {
  const H=new Function(I.hash_code)();
  const binary=new Function(I.hash_code.slice(0,I.hash_code.lastIndexOf("return {utf8,pin,"))+
    "return {utf8,pin,sha1bytes,sha256bytes};")();
  const checks=[];
  const check=(id,ok,evidence)=>{checks.push({id,passed:!!ok,...(evidence===undefined?{}:{evidence})});return !!ok;};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):
    Array.isArray(x)?"["+x.map(canonical).join(",")+"]":
    "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
  const A=JSON.parse(I.files["AUTHOR_INPUTS.json"]);
  const authorPacket=JSON.parse(I.author_packet);
  const M=JSON.parse(I.files["ACTIVATION.review.json"]);
  const O=JSON.parse(I.files["history/NGIT-01.original_activation.json"]);
  const repair=JSON.parse(I.files["NGIT-01_REPAIR.json"]);
  const r=I.files["git_publish_maintenance.py"], oldr=I.files["history/NGIT-01.original_runner.py.txt"];
  const w=I.files["workflow.yml"], oldw=I.files["history/NGIT-01.original_workflow.yml.txt"];
  const hook=I.files["git_publication_pre_push.py"];
  const prefix=M.packet, workflow=M.workflow, plan=M.ordinary_git_publication;
  const ref="refs/heads/research/direct196-terminal-three-5c8c";
  const remote="https://github.com/taco-jpg/p196-algorithm.git";
  const func=(s,n)=>{const q=s.indexOf("def "+n+"(");if(q<0)return "";const end=s.indexOf("\ndef ",q+1);return s.slice(q,end<0?s.length:end);};
  const ordered=(s,parts)=>{let p=-1;for(const part of parts){const k=s.indexOf(part,p+1);if(k<0)return false;p=k;}return true;};
  const contains=(id,s,parts)=>check(id,parts.every(x=>s.includes(x)),parts);
  for(const row of authorPacket.files){
    const raw=I.files[row.path]; const got=typeof raw==="string"?H.pin(raw):null;
    check("whole_author_file:"+row.path,got&&same(got,pin(row)),{expected:pin(row),actual:got});
  }
  check("whole_author_packet",H.pin(I.author_packet).git_blob===I.subject.author_packet);
  check("original_finding_preserved",I.original_finding.id==="NGIT-01"&&
    I.original_finding.selected_source===H.pin(oldr).git_blob&&I.original_finding.status==="OPEN");
  const before=repair.exact_before, after=repair.exact_after;
  check("NGIT01_original_mandatory_equality_is_false",func(oldr,"push_args").includes(before)&&
    !func(oldr,"push_args").includes('"--no-force"')&&
    func(oldr,"pure_checks").includes('["push","--porcelain","--no-force","--no-follow-tags",REMOTE,'));
  check("NGIT01_exact_forward",oldr.split(before).length===2&&oldr.replace(before,after)===r);
  check("NGIT01_exact_inverse",r.split(after).length===2&&r.replace(after,before)===oldr);
  check("NGIT01_exact_13_bytes",H.pin(r).bytes-H.pin(oldr).bytes===13&&repair.added_bytes===13);
  check("NGIT01_selected_push_list_matches_mandatory_test",func(r,"push_args").includes(after)&&
    func(r,"pure_checks").includes('["push","--porcelain","--no-force","--no-follow-tags",REMOTE,'));
  const oldDigest=H.pin(oldr).sha256,newDigest=H.pin(r).sha256;
  check("NGIT01_workflow_exact_two_digest_substitutions",oldw.split(oldDigest).length===3&&
    oldw.split(oldDigest).join(newDigest)===w&&w.split(newDigest).join(oldDigest)===oldw);
  const restored=JSON.parse(JSON.stringify(M));
  restored.reviewed_files[workflow]=O.reviewed_files[workflow];
  restored.reviewed_files[prefix+"/git_publish_maintenance.py"]=O.reviewed_files[prefix+"/git_publish_maintenance.py"];
  restored.delta=O.delta; delete restored.preserved_control_finding;
  check("NGIT01_manifest_only_dependent_pins_and_record",same(restored,O));
  check("hook_unchanged",H.pin(hook).git_blob==="1b97fd123827e8d68516d81cedcc8e5366bab861");
  for(const [name,body] of Object.entries(A.bodies))
    check("complete_dependency_pin:"+name,same(H.pin(body),pin(A.body_pins[name])));
  const renamed={"guard.original.py":"guard.py","workflow.yml":null,
    "workflow.maintenance.original.yml":null,"workflow.maintenance.selected.yml":null,
    "guard.maintenance.py":null,"runner.NGIT01.original.py":null,"workflow.NGIT01.original.yml":null};
  for(const [name,body] of Object.entries(A.bodies)){
    if(Object.hasOwn(renamed,name)&&renamed[name]===null)continue;
    const path=prefix+"/"+(renamed[name]||name), row=M.reviewed_files[path];
    check("selected_execution_body:"+path,row&&same(H.pin(body),pin(row))&&row.mode==="100644");
  }
  check("selected_workflow_pin",same(H.pin(w),pin(M.reviewed_files[workflow])));
  const blocks=[...w.matchAll(/expected=(\{[\s\S]*?\})/g)].map(x=>JSON.parse(x[1]));
  check("two_bootstrap_checksum_maps",blocks.length===2&&Object.keys(blocks[0]).length===7&&Object.keys(blocks[1]).length===5);
  blocks.forEach((block,i)=>Object.entries(block).forEach(([name,digest])=>{
    const row=M.reviewed_files[prefix+"/"+name];
    check("bootstrap_"+i+":"+name,row&&row.sha256===digest&&
      digest===H.pin(name==="guard.py"?A.bodies["guard.original.py"]:A.bodies[name]).sha256);
  }));
  contains("workflow_exact_ref_and_event",w,["github.repository == 'taco-jpg/p196-algorithm'",
    "github.ref == '"+ref+"'","github.event_name == 'push'","cancel-in-progress: false"]);
  check("workflow_only_job",/jobs:\n  publish_original_maintenance:/.test(w)&&!/^  native:/m.test(w));
  contains("workflow_permission_checkout_and_caps",w,["permissions:\n  contents: read","    permissions:\n      contents: write",
    "fetch-depth: 2","persist-credentials: false","timeout-minutes: 30","timeout-minutes: 22"]);
  check("workflow_no_actions_write_dispatch_or_native_command",!w.includes("actions: write")&&!w.includes("workflow_dispatch")&&!w.includes("run_native.py"));
  contains("workflow_exact_actions",w,["actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
    "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"]);
  contains("workflow_preserves_receipts_on_failure",w,["if: always()","compression-level: 0","retention-days: 90",
    "terminal-exact-original-git-$"+"{{ github.run_id }}-$"+"{{ github.run_attempt }}"]);
  const canonicalPlan=canonical(plan);
  check("canonical_whole_plan_hash",H.sha256(canonicalPlan)==="b0138b83acd5338773b1bad40def823528297bbe5e3b317935324c0293192868"&&r.includes(H.sha256(canonicalPlan)));
  check("recipe_literal_to_manifest",same(JSON.parse(I.files["PUBLICATION_RECIPE.json"]),plan));
  check("activation_fixed_scope",M.repository==="taco-jpg/p196-algorithm"&&M.ref===ref&&M.mode==="maintenance_only"&&
    M.base_commit===I.subject.base&&same(M.parents,[I.subject.base])&&M.event_before===I.subject.base);
  check("activation_protected_input_counts",Object.keys(M.reviewed_files).length===71&&
    Object.keys(M.unchanged_policy_files).length===10&&Object.keys(M.reviewed_maintenance_files).length===5&&
    Object.keys(M.reviewed_generated_outputs).length===0);
  const candidate=I.actual_git.candidate,compare=I.actual_git.compare;
  check("actual_candidate_parent_tree",candidate.sha===I.subject.candidate&&candidate.tree.sha===I.subject.tree&&
    same(candidate.parents.map(x=>x.sha),[I.subject.base]));
  check("actual_compare_base",compare.base_commit.sha===I.subject.base&&compare.total_commits===1&&
    compare.commits[0].sha===I.subject.candidate);
  check("actual_three_path_delta",compare.files.length===3&&same(compare.files.map(x=>x.filename).sort(),M.delta.map(x=>x.path).sort()));
  for(const d of M.delta){
    const f=compare.files.find(x=>x.filename===d.path);
    check("actual_delta_leaf:"+d.path,f&&f.sha===d.new.git_blob&&d.new.mode==="100644"&&
      (d.old===null?f.status==="added":f.status==="modified"));
  }
  check("exact_fifteen_target_paths",plan.targets.length===15&&new Set(plan.targets.map(x=>x.path)).size===15&&
    plan.targets.every(x=>x.mode==="100644"&&!x.path.startsWith(".github/")&&!x.path.endsWith(".lean")&&!x.path.endsWith(".olean")));
  const custody=JSON.parse(I.original_custody_map), prior=JSON.parse(I.prior_reference_peer_report);
  check("custody_exact_identity",H.pin(I.original_custody_map).git_blob===plan.original_custody&&
    custody.status==="ALL44_ORIGINAL_MEMBERS_VERIFIED_43_RAW_GIT_OBJECTS_AND_ONE_EXACT_CARRIER"&&custody.files.length===80);
  const layout=JSON.parse(I.original_source_layout);
  check("source_layout_physical_identity",H.pin(I.original_source_layout).git_blob===plan.original_layout&&
    same(pin(layout.carrier),pin(custody.files.find(x=>x.git_blob===plan.original_carrier))));
  check("source_layout_original_run_artifact",layout.original_run===custody.original_run&&
    layout.original_artifact===custody.original_artifact&&layout.original_run===52763589711&&
    layout.original_artifact===18247170934);
  check("source_layout_chunk_geometry",layout.chunks.length===21&&layout.chunks.reduce((n,c)=>n+c.raw_chunk.bytes,0)===layout.member.bytes);
  let offset=0;
  for(const [i,c]of layout.chunks.entries()){
    check("source_layout_exact_chunk_descriptor:"+i,c.index===i&&c.count===21&&c.offset===offset&&
      c.path===layout.member.path&&same(pin(c.original_member),pin(layout.member))&&c.data_encoding==="base64"&&
      c.raw_chunk.bytes>0&&c.raw_chunk.bytes<=2097152&&c.gzip_chunk.bytes<=3145728);
    offset+=c.raw_chunk.bytes;
  }
  check("reference_peer_qualification",prior.status==="PASS_COMPONENT_REVIEW_PENDING_TREE_AND_RUNTIME"&&
    prior.result.failed===0&&prior.result.passed===659);
  const componentPaths={
    "docs/REFERENCE_DISPOSITIONS.json":"ledger",
    [prefix+"/history/reference-contexts/run4-literal-provenance.json"]:"index",
    [prefix+"/guard.py"]:"guard"
  };
  for(const row of plan.targets){
    if(row.path==="docs/catalog/sources.json"){
      check("original_target_carrier_custody:"+row.path,same(pin(layout.member),pin(row))&&
        layout.member.target_path===row.path&&"original/"+layout.member.path===row.origin&&
        layout.member.mode===row.mode&&layout.carrier.git_blob===plan.original_carrier);
    }else if(row.origin.startsWith("original/")){
      const original=custody.files.find(x=>x.path===row.origin);
      check("original_target_custody:"+row.path,original&&same(pin(original),pin(row))&&original.mode===row.mode);
    }else check("reviewed_reference_component:"+row.path,same(pin(row),prior.selected[componentPaths[row.path]]));
    check("target_bound:"+row.path,row.bytes>0&&row.bytes<=64*1024*1024&&/^[0-9a-f]{40}$/.test(row.git_blob)&&/^[0-9a-f]{64}$/.test(row.sha256));
  }
  const total=plan.targets.reduce((n,x)=>n+x.bytes,0);
  check("exact_total_and_caps",total===92347182&&total<plan.limits.new_object_bytes&&
    same(plan.limits,{wall_seconds:1200,cpu_seconds:300,memory_bytes:805306368,file_bytes:134217728,git_output_bytes:4194304,new_object_bytes:134217728,git_threads:1}));
  const sourceRow=plan.targets.find(x=>x.path==="docs/catalog/sources.json");
  check("one_large_original_member",same(pin(sourceRow),pin(plan.original_member))&&
    plan.targets.filter(x=>x.bytes>16*1024*1024).length===1&&sourceRow.bytes===42505068);
  check("one_normal_push_policy",plan.push.attempts_max===1&&plan.push.force===false&&plan.push.new_ref===false&&
    plan.push.automatic_retry===false&&plan.push.remote===remote&&plan.push.pre_push_hook.no_force_with_lease===true);
  for(const key of ["Git_blob_POST","maintenance_actions","native_actions","provider_actions"])
    check("plan_zero_action:"+key,plan[key]===0);
  const sf=func(r,"stage"),pf=func(r,"pure_checks"),gf=func(r,"git_env"),gc=func(r,"git_call"),cf=func(r,"collect");
  check("guard_tests_token_order",ordered(sf,["activation,binding=load_activation(root,evidence)",
    'review.get("status")=="PASS"',"targets=verify_plan(plan)","checks=pure_checks(plan,evidence)",
    'token=os.environ.pop("GIT_PUBLICATION_TOKEN","")',"before=remote_ref(root,token,deadline)",
    "layout_raw=original.get_exact_blob"]));
  contains("all_original_tests_mandatory",pf,["legacy.testsRun==9 and not legacy.failures and not legacy.errors","and not legacy.skipped",
    'hook.validate_update(binding,[REMOTE,REMOTE],line)']);
  check("single_push_call_site",r.split("git_call(root,push_args(selected_commit),deadline,").length===2);
  contains("exact_push_command",func(r,"push_args"),['["push","--porcelain","--no-force","--no-follow-tags",REMOTE,commit+":"+REF]']);
  check("no_bypass_force_or_retry_command",!r.includes('"--force"')&&!r.includes('"--force-with-lease"')&&
    !r.includes('"--no-verify"')&&!r.includes('"update-ref"')&&!r.includes('conn.request("POST"'));
  check("no_execution_of_imported_post_helper",!r.includes("original.stage(")&&!r.includes("original.main(")&&
    !r.includes("original.post")&&!r.includes("original.build_post"));
  contains("explicit_token_cleanup_and_ephemeral_header",sf,['os.environ.pop("GIT_PUBLICATION_TOKEN","")',
    'os.environ.pop("TERMINAL_ACTIONS_TOKEN",None)']);
  contains("git_environment_restrictions",gf,['("PATH","LANG","LC_ALL","TMPDIR")','"GIT_CONFIG_NOSYSTEM":"1"',
    '"GIT_CONFIG_GLOBAL":"/dev/null"','"GIT_TERMINAL_PROMPT":"0"','"GIT_ASKPASS":"/bin/false"',
    '("credential.helper","")','("http.followRedirects","false")','("protocol.allow","never")',
    '("protocol.https.allow","always")','("pack.threads","1")','("push.followTags","false")',
    '("http.https://github.com/.extraheader","AUTHORIZATION: basic "+auth)']);
  contains("redact_both_token_forms",func(r,"safe_git_text"),['base64.b64encode(("x-access-token:"+token).encode())',
    'text=text.replace(secret,"[REDACTED]")',"return text[:8192]"]);
  contains("bounded_subprocess_no_shell",gc,['["git","-C",str(root),*args]',
    "stdin=subprocess.DEVNULL","start_new_session=True",
    "sum(len(v) for v in buffers.values())<=cap","os.killpg(proc.pid,signal.SIGKILL)"]);
  contains("resource_limits",func(r,"tighten"),["resource.RLIMIT_AS","resource.RLIMIT_CPU","resource.RLIMIT_FSIZE",
    "resource.RLIMIT_CORE","os.sched_setaffinity(0,{min(allowed)})"]);
  contains("local_context_exact_and_clean",func(r,"verify_local_context"),['["rev-parse","HEAD"]',
    '["remote","get-url","origin"]','["config","--get","core.hooksPath"]',
    "require(code==1 and not out",'["diff","--name-only","-z","HEAD","--"]',
    '["ls-files","--others","--exclude-standard","-z"]']);
  contains("exact_tree_original_leaf_validation",func(r,"patch_tree"),[
    'typed_id("tree",raw)==old_sha',"require(old==wanted",'"File/directory collision"',
    'old[0]==b"40000"',"require(len(trace)<64"]);
  contains("whole_diff_validation",func(r,"check_changed_leaves"),['"--no-renames"','"--no-abbrev"',
    "len(fields)==2*len(targets)",'status in ("A","M")','set(observed)==TARGET_PATHS',
    'require(WORKFLOW not in observed']);
  contains("private_object_writes",func(r,"put_object"),['"hash-object","-t",kind,"--no-filters","-w","--"',
    'require(got==oid',"not path.is_symlink()"]);
  contains("hook_binding_permissions",func(r,"make_hook"),["hookdir.mkdir(mode=0o700)",
    'os.chmod(hookdir/"pre-push",0o755)','"parent":head,"candidate":selected_commit']);
  check("lease_hook_then_push_order",ordered(sf,["hookdir=make_hook(",
    "verify_local_context(root,head,deadline)","current=remote_ref(root,token,deadline)",
    'require(current==head','receipt["push_attempts"]=1','receipt["ref_mutations"]=None',
    "git_call(root,push_args(selected_commit),deadline,"]));
  contains("actual_post_push_success_is_strict",sf,["require(after==selected_commit",
    'require(push_error is None and receipt.get("push_exit_code")==0',
    'hook_value["status"]=="PASS_EXACT_EXPECTED_OLD_NEW_EXISTING_REF"',
    'hook_value["expected_old"]==head','hook_value["expected_new"]==selected_commit',
    "readback=original.get_exact_blob(original.MEMBER,token,deadline)",
    'receipt["original_member_remote_readback"]==original.MEMBER']);
  contains("unknown_failure_preservation",sf,['"EXPECTED_COMMIT_OBSERVED_BUT_FINAL_GATE_INCOMPLETE"',
    '"PUSH_OUTCOME_PRESERVED_NO_AUTOMATIC_RETRY"','"FAILED_BEFORE_ANY_PUSH"',
    'receipt["ref_mutations"]=None',"except BaseException as error:"]);
  contains("bounded_receipt_collection",cf,["len(workspaces)<=1","raw_total<=2*1024*1024",
    "frame_total<=4*1024*1024",'read_regular(evidence/name,512*1024)',
    '"ref_mutations_by_collection":0']);
  const guard=A.bodies["guard.original.py"];
  contains("unchanged_guard_exact_event_bounds",guard,['not event.get("deleted") and not event.get("forced")',
    'len(delta) <= 512','35 <= len(files) <= 256','set(maintenance_files) == MAINTENANCE_INPUT_PATHS',
    'sorted(actual_names) == sorted(expected_names)']);
  contains("hook_full_contract_bound",hook,[
    'set(binding)=={"schema","parent","candidate","ref","url",',
    'binding["exact_updates"]==1 and binding["force"] is False',
    'args==[REMOTE,REMOTE]','len(raw)<=2048','len(lines)==1',
    'fields==[new,new,REF,old]','os.O_EXCL|os.O_NOFOLLOW','0o600']);
  check("hook_no_subprocess_network",!hook.includes("subprocess")&&!hook.includes("urllib")&&!hook.includes("http.client"));
  function validate(binding,args,raw) {
    const keys=["schema","parent","candidate","ref","url","exact_updates","force"].sort();
    if(!same(Object.keys(binding).sort(),keys)||binding.schema!=="p196.exact15.pre-push-binding.v1"||
       binding.ref!==ref||binding.url!==remote||binding.exact_updates!==1||binding.force!==false)return false;
    const old=binding.parent,neo=binding.candidate;
    if(!/^[0-9a-f]{40}$/.test(old)||!/^[0-9a-f]{40}$/.test(neo)||old==="0".repeat(40)||neo==="0".repeat(40)||old===neo)return false;
    if(!same(args,[remote,remote])||typeof raw!=="string"||H.utf8(raw).length>2048||!raw.endsWith("\n")||/[^\x00-\x7f]/.test(raw))return false;
    const lines=raw.slice(0,-1).split(/\r?\n/);
    return lines.length===1&&same(lines[0].split(" "),[neo,neo,ref,old]);
  }
  const binding={schema:"p196.exact15.pre-push-binding.v1",parent:"12".repeat(20),candidate:"34".repeat(20),
    ref,url:remote,exact_updates:1,force:false};
  const line=binding.candidate+" "+binding.candidate+" "+ref+" "+binding.parent+"\n";
  check("independent_hook_valid_tuple",validate(binding,[remote,remote],line));
  const negative=[
    ["changed_old",binding,[remote,remote],line.replace(binding.parent,"56".repeat(20))],
    ["changed_new",binding,[remote,remote],line.replaceAll(binding.candidate,"56".repeat(20))],
    ["wrong_ref",binding,[remote,remote],line.replace(ref,"refs/heads/main")],
    ["multiple_updates",binding,[remote,remote],line+line],
    ["deletion",binding,[remote,remote],line.replaceAll(binding.candidate,"0".repeat(40))],
    ["named_remote",binding,["origin",remote],line],
    ["wrong_remote",binding,[remote,remote+"/different"],line],
    ["unterminated",binding,[remote,remote],line.slice(0,-1)],
    ["oversize",binding,[remote,remote],"x".repeat(2049)+"\n"],
    ["extra_binding_key",{...binding,extra:true},[remote,remote],line],
    ["force",{...binding,force:true},[remote,remote],line],
    ["zero_parent",{...binding,parent:"0".repeat(40)},[remote,remote],line]
  ];
  for(const [id,b,args,raw]of negative)check("independent_hook_reject:"+id,!validate(b,args,raw));
  const concat=parts=>parts.flatMap(x=>Array.from(x));
  const rawHex=x=>x.match(/../g).map(y=>parseInt(y,16));
  const hashObject=(kind,raw)=>binary.sha1bytes(concat([H.utf8(kind+" "+raw.length+"\0"),raw]));
  const treeRaw=rows=>{
    const values=Object.entries(rows).map(([name,row])=>({name,row,key:H.utf8(name+(row.mode==="040000"||row.mode==="40000"?"/":""))}));
    values.sort((a,b)=>{for(let i=0;i<Math.min(a.key.length,b.key.length);i++)if(a.key[i]!==b.key[i])return a.key[i]-b.key[i];return a.key.length-b.key.length;});
    return concat(values.map(({name,row})=>concat([H.utf8((row.mode==="040000"?"40000":row.mode)+" "+name+"\0"),rawHex(row.sha)])));
  };
  const trees=I.actual_git.trees;
  const original={},patched={},trace=[];
  for(const [path,tree]of Object.entries(trees)){
    if(tree===null)continue;
    check("whole_original_tree_response:"+path,!tree.truncated&&Array.isArray(tree.tree));
    const entries=Object.fromEntries(tree.tree.map(x=>[x.path,{mode:x.mode,sha:x.sha,type:x.type}]));
    original[path]=entries;
    const raw=treeRaw(entries);
    check("original_tree_raw_identity:"+path,hashObject("tree",raw)===tree.sha,{sha:tree.sha,bytes:raw.length});
  }
  function patch(dir,targets) {
    const old=original[dir]||{},entries=JSON.parse(JSON.stringify(old));
    const groups={};
    for(const row of targets){
      const rel=dir?row.path.slice(dir.length+1):row.path,parts=rel.split("/");
      (groups[parts[0]]??=[]).push(row);
    }
    for(const [name,rows]of Object.entries(groups)){
      const full=dir?dir+"/"+name:name;
      if(rows.length===1&&rows[0].path===full){
        const row=rows[0],before=old[name]?{mode:old[name].mode,git_blob:old[name].sha}:null;
        check("selected_target_exact_old:"+full,same(before,row.old));
        entries[name]={mode:row.mode,sha:row.git_blob,type:"blob"};
      }else {
        check("directory_old_type:"+full,!old[name]||old[name].type==="tree");
        entries[name]={mode:"040000",sha:patch(full,rows),type:"tree"};
      }
    }
    const changed=new Set(Object.keys(groups));
    check("untouched_siblings_preserved:"+dir,Object.keys(old).filter(k=>!changed.has(k)).every(k=>same(entries[k],old[k]))&&
      Object.keys(entries).filter(k=>!changed.has(k)).length===Object.keys(old).filter(k=>!changed.has(k)).length);
    const raw=treeRaw(entries),sha=hashObject("tree",raw);
    patched[dir]=entries;trace.push({path:dir,sha,bytes:raw.length,sha256:binary.sha256bytes(raw)});
    return sha;
  }
  const mTree=patch("",plan.targets),recipe=plan.commit_recipe;
  const stamp=recipe.timestamp+" "+recipe.timezone;
  const rawCommit="tree "+mTree+"\nparent "+I.subject.candidate+"\nauthor "+recipe.author+" "+stamp+
    "\ncommitter "+recipe.committer+" "+stamp+"\n\n"+recipe.message;
  const mCommit=hashObject("commit",H.utf8(rawCommit));
  const predicted=JSON.parse(I.files["PREDICTED_SUCCESSORS.json"]);
  check("independent_M_tree",mTree==="73da782f885cb08b7357ee093b5ed7e4bf17ab44"&&mTree===predicted.M.tree);
  check("independent_M_commit",mCommit==="31929694f7e16d2c7d4c6722df1ed5096ddbeb85"&&mCommit===predicted.M.commit&&
    rawCommit===predicted.M.raw_commit&&H.sha256(rawCommit)===predicted.M.raw_commit_sha256);
  check("M_complete_byte_bound",total+trace.reduce((n,x)=>n+x.bytes,0)+H.utf8(rawCommit).length<plan.limits.new_object_bytes);
  let nPath=workflow,nSha=M.following_maintenance.final_workflow.git_blob;
  while(nPath.includes("/")){
    const slash=nPath.lastIndexOf("/"),dir=nPath.slice(0,slash),name=nPath.slice(slash+1);
    const rows=JSON.parse(JSON.stringify(patched[dir]||original[dir]));
    rows[name]={mode:nPath===workflow?"100644":"040000",sha:nSha,type:nPath===workflow?"blob":"tree"};
    nSha=hashObject("tree",treeRaw(rows));nPath=dir;
  }
  const root=JSON.parse(JSON.stringify(patched[""]));
  root[nPath]={mode:"040000",sha:nSha,type:"tree"};
  const nTree=hashObject("tree",treeRaw(root));
  check("independent_N_tree",nTree==="e62d6371e2cac9e06027350676d4c98795f73a03"&&nTree===predicted.N.tree);
  check("prior_independent_prediction_agrees",I.prior_independent_prediction.M.commit===mCommit&&
    I.prior_independent_prediction.N.tree===nTree);
  const next=A.bodies["workflow.maintenance.selected.yml"],oldnext=A.bodies["workflow.maintenance.original.yml"];
  check("future_workflow_only_bounded_depth_delta",oldnext.replace("fetch-depth: 8","fetch-depth: 11")===next&&
    oldnext.split("fetch-depth: 8").length===2&&next.includes("fetch-depth: 1"));
  check("future_workflow_literal_pin",same(H.pin(next),pin(M.following_maintenance.final_workflow)));
  check("future_activation_is_separate",M.following_maintenance.status==="SEPARATE_ROOT_ACTIVATION_REQUIRES_ACTUAL_GIT_RECEIPT"&&
    M.following_maintenance.native_checkout_depth===1&&M.following_maintenance.maintenance_checkout_depth===11);
  const ancestry=JSON.parse(I.files["ANCESTRY.json"]);
  check("bounded_eleven_commit_ancestry",ancestry.actual_linear_heads.length===8&&ancestry.current_to_cf4728_edges===7&&
    ancestry.N_to_cf4728_edges===10&&ancestry.required_commit_depth===11);
  for(let i=0;i<ancestry.actual_linear_heads.length-1;i++){
    const head=ancestry.actual_linear_heads[i],nextHead=ancestry.actual_linear_heads[i+1];
    const c=Array.isArray(A.ancestry_commits)?A.ancestry_commits.find(x=>x.sha===head):A.ancestry_commits[head];
    const actual=c?.structuredContent?.content?JSON.parse(c.structuredContent.content):c;
    check("original_ancestry_edge:"+head,actual&&same(actual.parents.map(x=>x.sha),[nextHead]));
  }
  check("reviewer_no_execution_claim",I.qualification.Python==="NOT_RUN"&&I.qualification.Git_commands==="NOT_RUN"&&
    I.qualification.raw_member_acquisition===false&&I.qualification.native_actions===0&&I.qualification.ref_actions===0);
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196.normal-git.distinct-review-checks.v1",status:failed.length?"FINDINGS":"PASS_STATIC_REVIEW",
    passed:checks.length-failed.length,failed:failed.length,checks,
    preserved_original_finding:{id:"NGIT-01",status:"ORIGINAL_FAIL_SELECTED_EXACT_REPAIR",
      original_candidate:"e60b967621339ceaafb7a51283193c235918b63f",original_execution:false},
    independent_prediction:{M:{tree:mTree,commit:mCommit,raw_commit:rawCommit},N:{tree:nTree,commit:null},
      note:"M commit binds the review candidate. A changed final activation commit requires recomputing only its parent-dependent M commit; N commit is not selected."},
    qualification:{JavaScript_static_and_metadata_checks_executed:true,Python_tests:"NOT_RUN_MANDATORY_BEFORE_PUSH",
      Git_commands:"NOT_RUN",remote_write:false,native_actions:0,accepted_provider_execution:0}};
}
if(typeof module!=="undefined"&&module.exports){
  module.exports=review;
  if(require.main===module){const fs=require("fs");const result=review(JSON.parse(fs.readFileSync(0,"utf8")));
    process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;}
}
