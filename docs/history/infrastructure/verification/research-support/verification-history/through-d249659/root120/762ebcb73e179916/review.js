function review(I,pin){
 const checks=[];const need=(v,name)=>checks.push({name,pass:!!v});
 const J=x=>JSON.parse(x),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M=J(I.capsule),F=I.files,P=J(F["hosted/activation_policy.json"]),A=M.artifact,W=I.workflow;
 const normal=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob});
 const checkpin=(s,p,name)=>need(same(pin(s),normal(p)),name);
 need(M.schema==="p196.root118.maintenance-relay.capsule.v1","capsule schema");
 need(M.status==="SOURCE_ONLY_NO_REF_OR_WORKFLOW_INVOCATION","capsule preserves pre-execution status");
 need(Object.keys(M.files).length===13&&Object.keys(F).length===13,"exact thirteen packet bodies");
 for(const [n,p] of Object.entries(M.files))checkpin(F[n],p,"whole body pin "+n);
 checkpin(W,M.workflow,"whole actual workflow pin");
 need(F["hosted/io_exact.py"]===I.inherited_io,"literal inherited exact-I/O helper");
 need(M.files["hosted/io_exact.py"].git_blob==="e6f525da0e6eececa0dbca19255b7ec7ca19f2af","inherited helper fixed identity");
 need(P.repository===M.repository&&P.repository==="taco-jpg/p196-algorithm","repository identity");
 need(P.branch==="research/direct196-overflow-binary-code","owned branch identity");
 need(P.expected_branch_head===M.expected_branch_head&&P.expected_branch_head==="700c74fea62921d0a3d4a1d1893c6f7323ad3722","exact existing head lease");
 need(P.packet_path===M.packet_path&&P.workflow_path===M.workflow_path,"packet and workflow path joins");
 need(same(P.artifact,A),"policy/capsule complete artifact identity");
 need(A.id===18187644053&&A.run_id===52624858656,"fixed original artifact/run");
 need(A.commit===P.expected_branch_head,"original artifact commit equals exact lease");
 need(A.name==="direct196-289-1510-maintenance-52624858656-1","exact artifact name");
 need(A.bytes===25993676&&A.sha256==="c6d48855b533b50c9a11f3f4af43f8f0f4997517ef044c67b3f7f835e783d7ea"&&A.members===54,"ZIP size/hash/member identity");
 need(P.proof_actions===0&&P.provider_replays===0&&P.ref_mutations_by_workflow===0,"zero proof/replay/ref contract");
 need(same(P.generated_catalog_files,{}),"relay applies no generated catalog outputs");
 need(Object.keys(P.repository_files).length===13&&P.repository_files["hosted/activation_policy.json"]===null,"policy self-row and exact cardinality");
 for(const [n,p] of Object.entries(P.repository_files)){
   if(n!=="hosted/activation_policy.json")need(same(p,M.files[n]),"policy exact payload join "+n);
 }
 need(Object.keys(M.files).every(n=>!n.endsWith(".lean")),"no active Lean repository leaf");
 const template=F["hosted/workflow.template.yml"],ps=pin(F["hosted/activation_policy.json"]).sha256;
 need(template.split("__POLICY_SHA256__").length===2,"one policy-digest slot");
 need(template.replace("__POLICY_SHA256__",ps)===W,"exact raw template expansion equals selected workflow");
 need(W.includes("    branches: [research/direct196-overflow-binary-code]"),"workflow exact branch trigger");
 need(W.includes("      - "+M.workflow_path)&&W.includes("      - "+M.packet_path+"/**"),"workflow exact path triggers");
 need(!/\bworkflow_dispatch\b|\bworkflow_run\b|\bpull_request\b/.test(W),"no extra workflow trigger");
 need(W.includes("permissions:\n  contents: read\n  actions: read\n"),"read-only GitHub permissions");
 need(!/:\s*write\b/.test(W),"no write token permission");
 const jobs=W.slice(W.indexOf("jobs:\n")).match(/^  [A-Za-z0-9_-]+:$/gm)||[];
 need(same(jobs,["  relay:"]),"only diagnostic relay job");
 need(W.includes("group: direct196-5c8c-hosted-native")&&W.includes("cancel-in-progress: false"),"existing exclusive concurrency and no cancellation");
 need(W.includes("PYTHONOPTIMIZE: '0'")&&W.includes("PYTHONNOUSERSITE: '1'")&&W.includes("PYTHONDONTWRITEBYTECODE: '1'"),"assertions enabled and no user site or bytecode");
 need(W.includes("runs-on: ubuntu-24.04")&&W.includes("timeout-minutes: 15"),"bounded hosted runner job");
 need(W.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&W.includes("fetch-depth: 2")&&W.includes("persist-credentials: false"),"pinned checkout with parent available and no credentials persisted");
 need(W.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"),"pinned evidence upload");
 need((W.match(/GITHUB_TOKEN:/g)||[]).length===1&&W.includes("GITHUB_TOKEN: \${{ github.token }}"),"token scoped to artifact-read step");
 const runLines=W.split("\n").filter(x=>x.trim().startsWith("python3 "));
 need(runLines.length===2&&runLines[0].includes("/guard_activation.py")&&runLines[1].includes("/relay.py"),"workflow executes only guard then diagnostic reader");
 need(W.indexOf("guard_activation.py")<W.indexOf('/relay.py"'),"authentication precedes artifact reader");
 need(W.includes("if: always()")&&W.includes("p196-maintenance-relay/original/")&&W.includes("p196-two-independent-activation/"),"always preserves diagnostic subset and new activation guard");
 need(P.unchanged_native_workflow===".github/workflows/research-direct196-root116-normalization-v1.yml","old native workflow exact reference");
 need(!I.original_native_workflow.includes(M.packet_path)&&!I.original_native_workflow.includes(M.workflow_path),"new paths do not match old native path filters");
 const G=F["hosted/guard_activation.py"],R=F["hosted/relay.py"],IO=F["hosted/io_exact.py"];
 for(const [s,n] of [
  ["hashlib.sha256(raw).hexdigest()==sys.argv[1]","guard authenticates full policy digest"],
  ["os.environ['GITHUB_EVENT_NAME']=='push'","guard binds push event"],
  ["os.environ['GITHUB_REF']=='refs/heads/'+p['branch']","guard binds owned branch"],
  ["os.environ['GITHUB_RUN_ATTEMPT']=='1'","guard rejects rerun"],
  ["os.environ['GITHUB_JOB']=='relay'","guard binds job"],
  ["event['before']==p['expected_branch_head']","guard binds before lease"],
  ["event['after']==os.environ['GITHUB_SHA']","guard binds after SHA"],
  ["event.get('forced') is False and event.get('deleted') is False","guard rejects forced/deleted events"],
  ["git('show','-s','--format=%P','HEAD').decode().split()==[p['expected_branch_head']]","guard exact one parent"],
  ["git('rev-parse','HEAD').decode().strip()==os.environ['GITHUB_SHA']","guard checkout identity"],
  ["changed==set(expected)","guard complete changed set"],
  ["git('status','--porcelain')==b''","guard clean checkout"],
  ["dict(mode='100644',type='blob',sha=wanted['git_blob'])","guard fixed file modes/types/blobs"],
  ["assert observed==expected","guard full ls-tree identity comparison"],
  ["assert (repo/p['workflow_path']).read_bytes()==workflow","guard raw workflow bytes"],
  ["p['unchanged_native_workflow']).strip()==b''","guard unchanged original native workflow"],
  ["if name.endswith('.py'):ast.parse","guard parses every owned Python body"],
  ["assert not name.endswith('.lean')","guard rejects active Lean leaves"],
  ["assert b==raw;wanted=pin(raw)","guard policy self-row uses authenticated bytes"]
 ])need(G.includes(s),n);
 need(!/\b(exec|eval)\s*\(/.test(G)&&!/\b(shell\s*=\s*True)\b/.test(G),"guard does not evaluate payload code or shell strings");
 need(G.includes("subprocess.check_output(['git','-C',str(repo),*args])"),"guard process calls are fixed read-only Git");
 need(!/\bsubprocess\b|\bos\.system\b|\bexec\s*\(|\beval\s*\(/.test(R),"artifact reader has no process/evaluation path");
 need(R.includes("assert len(sys.argv)==1")&&R.includes("os.environ['GITHUB_RUN_ATTEMPT']=='1' and os.environ['GITHUB_JOB']=='relay'"),"reader entrypoint is fixed original relay only");
 need(R.includes("meta['workflow_run']['head_sha']==A['commit']")&&R.includes("meta['workflow_run']['head_branch']==P['branch']"),"reader authenticates original run branch/head");
 need(IO.includes("meta['id']==a['id'] and meta['name']==a['name'] and meta['size_in_bytes']==a['bytes']"),"artifact exact metadata size/name/id");
 need(IO.includes("meta['workflow_run']['id']==a['run_id']")&&IO.includes("meta['expired'] is False"),"artifact fixed run and live availability");
 need(IO.includes("meta['digest'].removeprefix('sha256:')==a['sha256']"),"artifact API digest");
 need(IO.includes("count<=a['bytes']")&&IO.includes("count==a['bytes'] and h.hexdigest()==a['sha256']"),"streamed and cached complete ZIP identities");
 need(IO.includes("out.remove_header('Authorization')")&&IO.includes("urlparse(newurl).scheme=='https'"),"cross-host redirect drops token and remains HTTPS");
 need(R.includes("MAX_TOTAL=1024*1024*1024")&&R.includes("MAX_MEMBER=256*1024*1024"),"ZIP inflation bounds");
 need(R.includes("len(infos)<=128 and len({x.filename for x in infos})==len(infos)"),"ZIP entry-count and duplicate-name guard");
 need(R.indexOf("sum(x.file_size for x in infos)<=MAX_TOTAL")<R.indexOf("with z.open(i)"),"total bound before member stream");
 need(R.includes("i.file_size<=MAX_MEMBER and i.compress_size<=A['bytes']"),"per-member bounded declared sizes");
 need(R.includes("relative(i.filename)")&&R.includes("assert not stat.S_ISLNK(mode)"),"member path and symlink checks");
 need(R.includes("not i.flag_bits&1")&&R.includes("(zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)"),"no encrypted or unsupported compression");
 need(R.includes("stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR)"),"ZIP supported entry types");
 need(R.includes("('p196-two-independent-maintenance','p196-two-independent-activation')"),"exact two archive top-level roots");
 need(R.includes("size<=i.file_size")&&R.includes("assert size==i.file_size")&&R.includes("h256.update(b);h1.update(b)"),"every regular member streamed with length and SHA/Git");
 need(R.includes("len(inventory)==A['members']"),"exact fifty-four regular members");
 need(!/\bextract(all)?\s*\(/.test(R),"ZIP bytes never extracted as executable paths");
 need(R.includes("result['proof_compilations']==0 and result['accepted_provider_replays']==0 and result['ref_mutations']==0"),"original zero-proof result required");
 need(R.includes("result['commit']==A['commit'] and int(result['run_id'])==A['run_id'] and int(result['run_attempt'])==1"),"original result execution identity");
 need(R.includes("len(result['commands'])==35 and len(result['errors'])==1")&&R.includes("result['status']=='FAILED_MAINTENANCE_PRESERVED_NO_NATIVE'"),"actual original failed status retained");
 need(R.includes("pin(b)=={k:row[k] for k in ('bytes','sha256','git_blob')}"),"diagnostic reread compares identity-only projection, not extended ZIP record");
 need(R.includes("MAX_DIAGNOSTIC=2*1024*1024")&&R.includes("MAX_LOG_TOTAL=8*1024*1024"),"diagnostic explicit per-file and total limits");
 need(R.includes("omitted.append(dict(member=member,reason='EXCEEDS_BOUNDED_DIAGNOSTIC_FILE_LIMIT',**row))"),"oversized member omitted with full identity");
 need(R.includes("MAX_LOG_TOTAL-1024*1024")&&R.includes("len(summary_raw)+len(inventory_raw)<=1024*1024"),"one MiB reserved for complete summary and inventory");
 need(R.includes("if row['exit_code']!=0 or row['wall_timeout']:"),"failed-command selection includes timeouts");
 need(R.includes("len(result_raw)<=MAX_DIAGNOSTIC"),"full result explicitly bounded");
 need(R.includes("'catalog_outputs.declared.json','working_tree_status.nul'")&&R.includes("'diagnostics/activation_guard.json',True"),"required diagnostic member identities retained");
 need(R.includes("errors=result['errors']")&&R.includes("failed_commands=[x for x in result['commands']"),"failure content preserved instead of guessed");
 need(R.includes("row['original_path']=parts[i].decode('utf-8')")&&R.includes("i+=1"),"porcelain rename/copy source fields consumed");
 need(R.includes("generated_diff=inventory.get(")&&R.includes("omitted_from_log=omitted"),"large generated bodies stay separately identified");
 need(R.includes("Only explicitly framed files are complete in this log."),"no omitted-body completeness claim");
 need((R.match(/kind='BEGIN'/g)||[]).length===1&&(R.match(/kind='END'/g)||[]).length===1&&(R.match(/emit\(files,context\)/g)||[]).length===2,"single original BEGIN/END emission site and call");
 need(R.includes("PREFIX='P196_MAINTENANCE_RELAY_V1 '")&&R.includes("schema='p196.maintenance.relay.exact.v1'"),"new diagnostic framing schema is explicit");
 need(R.includes("sha256=hashlib.sha256(text.encode('ascii')).hexdigest()")&&R.includes("index=i,count=len(chunks)"),"encoded chunks carry identity and order");
 need(R.includes("chunks=[data[i:i+12000] for i in range(0,len(data),12000)] or ['']"),"empty members represented by one empty chunk");
 need(R.includes("relay_run_id=int(os.environ['GITHUB_RUN_ID'])")&&R.includes("original_zip_sha256=A['sha256']"),"frame context distinguishes new relay from original failure");
 need(R.indexOf("for name,b in files:write_new")<R.indexOf("\n emit(files,context)"),"diagnostic bytes persisted before log emission");
 const refs=J(F["reference/original_failure/path_map.json"]),obs=J(F["reference/original_failure/observed_failure.json"]);
 for(const [n,p] of Object.entries(refs.files))checkpin(F["reference/original_failure/"+n],p,"original evidence map pin "+n);
 for(const [n,p] of Object.entries(obs.files))checkpin(F["reference/original_failure/"+n],p,"observed-failure original pin "+n);
 const artifacts=J(F["reference/original_failure/artifact_catalog.json"]).artifacts,ar=artifacts[0];
 need(artifacts.length===1&&ar.id===A.id&&ar.size_in_bytes===A.bytes&&ar.digest==="sha256:"+A.sha256,"retained API artifact tuple");
 need(ar.workflow_run.id===A.run_id&&ar.workflow_run.head_sha===A.commit&&ar.workflow_run.head_branch===P.branch,"retained API run/branch/head tuple");
 const observedJobs=J(F["reference/original_failure/workflow_jobs.json"]).jobs;
 need(observedJobs.length===2&&observedJobs[0].name==="maintenance"&&observedJobs[0].conclusion==="failure"&&observedJobs[1].name==="exact-two"&&observedJobs[1].conclusion==="skipped","retained actual maintenance failure/native skip");
 const lg=F["reference/original_failure/maintenance_job.log.txt"];
 need(lg.includes('"command_count": 35, "error_count": 1, "proof_actions": 0'),"whole original log confirms reported command/error counts");
 need(lg.includes("AssertionError: Exact log export raw-byte bound exceeded")&&!lg.includes("P196_EXACT_V2 "), "original exporter failed before any exact frame");
 need(lg.includes("there will be 54 files uploaded")&&lg.includes(A.sha256)&&lg.includes("Artifact ID 18187644053"),"original whole upload log confirms count and digest");
 need(I.original_frames.indexOf("raw_total<=MAX_RAW")<I.original_frames.indexOf("tag='BEGIN'"),"prior emitter's bound precedes BEGIN");
 need(I.original_maintenance.includes("FAILED_MAINTENANCE_PRESERVED_NO_NATIVE"),"relay expected result matches exact original producer schema");
 need(Object.values(I.reviewer_action_boundaries).every(x=>x===0),"review performs no execution or artifact acquisition");
 return {schema:"p196.root118.relay.independent-static-checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,qualification:"JavaScript source/identity assertions only; no Python, Git subprocess, ZIP decoding, artifact download, workflow activation or native execution."};
}
