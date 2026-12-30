return function(H, inputsRaw, bootstrapRaw, selectionRaw, sourcePin, rootApprovalRaw, grantRaw, ownershipRaw) {
 const need=(v,c)=>{if(!v)throw Error(c);};
 const ordered=v=>Array.isArray(v)?v.map(ordered):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,ordered(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(ordered(a))===JSON.stringify(ordered(b));
 const expectedInput={"bytes":3479,"sha256":"d2a20a5d9c8a0cf3b4b7ea04d8a7773ceadede4e73e9561b489e2f0bd32b7658","git_blob":"cca07a3e9ef869b34c16e7c5329b3166f13779be"},expectedBootstrap={"bytes":10386,"sha256":"5f8836767f3d9606056bd03e551c1e5a749a83e0373f2e7408862b93d0af8c06","git_blob":"bbf96f20f89509d609872309e4ae1f018be8dc34"};
 const I=JSON.parse(inputsRaw),S=JSON.parse(selectionRaw),P={"schema":"p196.hosted.outercatalog.v1.policy","repository":"taco-jpg/p196-algorithm","repository_id":1417407400,"actor_id":128518157,"owner_agent_id":879,"workflow_path":".github/workflows/verify-outercatalog-hosted-diagnostic.yml","context":"github-actions-hosted-main-single-parent-one-path","handoff":{"bytes":819060,"sha256":"1b9826c6f8a7b9c7b2c7aa76d4922e67ecb05ae5b8702b31fe65bfaf9c238efc","git_blob":"05ce6c73c7b9e890174323d9bced1a3f403f8bff"},"local_plan":{"bytes":15389,"sha256":"3e15d692ae807a8286a52e355e8660df5cf7fbc38721cc2b6ce2e567bf784489","git_blob":"a157da092be1a86008331616f2dcd433aa9f9003"},"driver":{"bytes":51755,"sha256":"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28","git_blob":"cce6969b18d8f4926751d9afee9deb9bb56573f1"},"prior_fixture_evidence":{"bytes":92433,"sha256":"f474b2235c60b31eb378656be3ce817fe74721cfec9608aeb5442910adad7905","git_blob":"66c360660df8b5335ae6a97d41d87c26b21994c6"},"prior_fixture_source":{"bytes":24128,"sha256":"fadfafcd623dd64b97c77e0d0e80a235bedee92b6990aafa65e3bd17083ecf74","git_blob":"1300672383e412e17a05754dd3dc1212fbec7c12"},"canonical_P196_tree":"1b7b0803d01913bb7edca002d9d91ccca668ee1b","target":"P196.Periodic.PeriodFour.GraphModels.OuterCatalog","module_count":25,"project_import_edges":30,"endpoint_count":11,"proof_commands":{"compiles":25,"official_same_object_replays":25,"imported_endpoint_audit_processes":1,"total":51},"flags":["-j1","-s65536","-DElab.async=false","-DwarningAsError=true"],"limits":{"aggregate_wall_seconds":18480,"preparation_seconds":600,"runtime_fetch_seconds":900,"fixture_wall_seconds":120,"finalization_seconds":120,"job_timeout_minutes":360,"execution_step_minutes":312,"bootstrap_step_minutes":6,"seal_step_minutes":4,"upload_step_minutes":20,"cpu_seconds":1200,"wall_seconds":1200,"address_space_bytes":8589934592,"stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":16777216,"total_log_bytes":855638016,"object_bytes":67108864,"cleanup_seconds":5,"output_files":2048,"output_bytes":3221225472,"output_manifest_bytes":1048576,"maximum_grant_seconds":28800},"runtime_artifact":{"artifact_id":17786433755,"run_id":51633588102,"artifact_name":"p196-native-runtime-51633588102-1","archive":{"bytes":563141676,"sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"}},"runtime_gets":{"metadata":2,"archive":1,"signed_delivery":1,"retries":0},"permissions":{"contents":"read","actions":"read"},"repository_writes":0,"historical_shared_library_equality":null,"local_executor945_authority":null,"native_acceptance":null};
 const samePin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
 const validPin=p=>p&&Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"&&Number.isInteger(p.bytes)&&p.bytes>0&&p.bytes<=2097152&&/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256);
 need(samePin(H.pin(inputsRaw),expectedInput)&&samePin(S.input,expectedInput),"FIXED_INPUT");
 need(samePin(H.pin(bootstrapRaw),expectedBootstrap)&&samePin(S.bootstrap,expectedBootstrap),"FIXED_BOOTSTRAP");
 need(S.schema==="p196.hosted.outercatalog.v1.selection"&&S.enabled===false&&S.main_before===null&&
 S.source===null&&S.source_review===null&&S.grant===null&&S.ownership===null&&S.execution===null&&
 S.fixed_event.push_before===null&&S.workflow_path===P.workflow_path&&S.branch==="main","INERT_TEMPLATE");
 const supplied=[sourcePin,rootApprovalRaw,grantRaw,ownershipRaw].map(v=>v!==undefined&&v!==null);
 need(supplied.every(v=>v===supplied[0]),"ALL_GENUINE_BINDINGS_OR_NONE");
 const bound=supplied[0];
 if(bound){
  need(validPin(sourcePin),"SOURCE_PIN");
  const R=JSON.parse(rootApprovalRaw),G=JSON.parse(grantRaw);
  need(R.schema==="p196.hosted.outercatalog.v1.root-source-approval"&&R.decision==="PASS_SOURCE_ONLY"&&
   samePin(R.source,sourcePin)&&samePin(R.input,expectedInput)&&R.owner_agent_id===879&&
   validPin(R.independent_review)&&R.native_acceptance===null,"GENUINE_ROOT_SOURCE");
  need(G.schema==="p196.hosted.outercatalog.v1.grant"&&G.enabled===true&&
   G.execution_kind==="github-actions-hosted"&&G.owner_agent_id===879&&
   samePin(G.source,sourcePin)&&samePin(G.input,expectedInput)&&samePin(G.source_review,H.pin(rootApprovalRaw))&&
   samePin(G.policy,I.policy)&&G.local_executor945_authority===null,"FRESH_HOSTED_GRANT");
  need(eq(G.runtime_artifact,P.runtime_artifact)&&eq(G.runtime_gets,P.runtime_gets)&&
   eq(G.proof_commands,P.proof_commands)&&eq(G.limits,P.limits)&&eq(G.permissions,P.permissions)&&
   G.repository_writes===0&&G.activation_limit===1&&G.run_attempt===1&&G.historical_object_credit===false&&G.native_acceptance===null,"EXACT_GRANT_SCOPE");
  const O=G.ownership_at_issue;
  need(O.agent_id===879&&samePin(O.receipt,H.pin(ownershipRaw))&&
   Object.keys(O.fences).sort().join(",")==="assembly,organization,transport"&&
   Object.values(O.fences).every(v=>Number.isInteger(v)&&v>0),"GENUINE_CURRENT_OWNERSHIP");
  const B=G.main_before;
  need(B&&Object.keys(B).sort().join(",")==="commit,tree"&&
   Object.values(B).every(v=>typeof v==="string"&&/^[0-9a-f]{40}$/.test(v)&&v!=="0".repeat(40)),"CURRENT_MAIN_BEFORE");
  const times=["issued_at","not_before","expires_at"].map(k=>G[k]);
  need(times.every(t=>typeof t==="string"&&/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z$/.test(t)&&Number.isFinite(Date.parse(t))),"GRANT_UTC");
  const [issued,start,end]=times.map(Date.parse);
  need(issued<=start&&start<end&&end-issued<=P.limits.maximum_grant_seconds*1000&&
   end-start>=(P.limits.aggregate_wall_seconds+P.limits.finalization_seconds)*1000&&
   /^[0-9a-f]{32}$/.test(G.nonce),"FINITE_WINDOW");
  S.enabled=true;S.main_before=B;S.fixed_event.push_before=B.commit;S.source=sourcePin;
  S.source_review=H.pin(rootApprovalRaw);S.grant=H.pin(grantRaw);S.ownership=H.pin(ownershipRaw);
 }
 const selected=JSON.stringify(S,null,2)+"\n";
 const b64=raw=>H.utf8(raw).toBase64();
 const E=x=>"$"+"{{ "+x+" }}";
 const gate=bound?"true":"false",before=bound?S.main_before.commit:"0".repeat(40);
 const L=[
 "name: Strict hosted OuterCatalog diagnostic","on:","  push:","    branches: [main]",
 "    paths: ["+P.workflow_path+"]","permissions:","  contents: read","  actions: read",
 "concurrency:","  group: outercatalog-hosted-native-diagnostic-879","  cancel-in-progress: false",
 "jobs:","  outercatalog:","    if: >-","      "+gate+" &&",
 "      github.repository == 'taco-jpg/p196-algorithm' && github.repository_id == '1417407400' &&",
 "      github.actor_id == '128518157' && github.run_attempt == 1 &&",
 "      github.ref == 'refs/heads/main' && github.event_name == 'push' &&",
 "      github.event.created == false && github.event.deleted == false && github.event.forced == false &&",
 "      github.event.before == '"+before+"' && github.event.after == github.sha && github.event.after != github.event.before",
 "    runs-on: ubuntu-latest","    timeout-minutes: 360","    env:",'      PYTHONDONTWRITEBYTECODE: "1"',
 "    steps:",
 "      - name: Authenticate exact hosted controls and source inputs","        id: inputs","        timeout-minutes: 6",
 "        env:","          P196_BUNDLE: "+E("runner.temp")+"/p196-hosted-outercatalog-bundle",
 "          P196_GIT_READ_TOKEN: "+E("github.token"),
 '          P196_SELECTION_SHA256: "'+H.pin(selected).sha256+'"',
 '          P196_SELECTION_B64: "'+b64(selected)+'"',
 "        run: |","          set -euo pipefail","          python3 -I -B - <<'PY'",
 ...bootstrapRaw.replace(/\n$/,"").split("\n").map(x=>"          "+x),"          PY",
 "      - name: Run admitted hosted cases and strict fresh OuterCatalog diagnostic","        id: native","        timeout-minutes: 312",
 "        env:","          P196_BUNDLE: "+E("runner.temp")+"/p196-hosted-outercatalog-bundle",
 "          P196_RUNTIME_TOKEN: "+E("github.token"),
 '          P196_SELECTION_SHA256: "'+H.pin(selected).sha256+'"',
 "        run: |","          set -euo pipefail",
 '          python3 -I -B "$P196_BUNDLE/hosted_outercatalog.py" --bundle "$P196_BUNDLE"',
 "      - name: Seal complete bounded outputs and exact stream identities","        id: seal","        timeout-minutes: 4",
 "        if: "+E("always() && steps.inputs.outcome == 'success' && steps.native.outcome != 'skipped'"),
 "        env:","          P196_BUNDLE: "+E("runner.temp")+"/p196-hosted-outercatalog-bundle",
 "        run: |","          set -euo pipefail",
 '          python3 -I -B "$P196_BUNDLE/hosted_outercatalog.py" --bundle "$P196_BUNDLE" --seal',
 "      - name: Preserve complete admitted native evidence including failure outputs","        timeout-minutes: 20",
 "        if: "+E("always() && steps.seal.outcome == 'success'"),
 "        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","        with:",
 "          name: hosted-outercatalog-"+E("github.run_id")+"-"+E("github.run_attempt"),
 "          path: |","            "+E("runner.temp")+"/p196-hosted-outercatalog-output",
 "            "+E("runner.temp")+"/p196-hosted-outercatalog-bundle/bootstrap.json",
 "          if-no-files-found: error","          include-hidden-files: false","          compression-level: 0",
 "          retention-days: 7",
 "      - name: Retain bounded receipt for rejected output custody","        id: seal_failure","        timeout-minutes: 1",
 "        if: "+E("always() && steps.inputs.outcome == 'success' && steps.native.outcome != 'skipped' && steps.seal.outcome != 'success'"),
 "        env:","          P196_NATIVE_OUTCOME: "+E("steps.native.outcome"),"          P196_SEAL_OUTCOME: "+E("steps.seal.outcome"),
 "        run: |","          set -euo pipefail","          python3 -I -B - <<'PY'",
 "          import hashlib, json, os, resource, signal, stat",
 "          from pathlib import Path",
 "          def stop(_s, _f): raise TimeoutError(\"FAILURE_RECEIPT_DEADLINE\")",
 "          for which, cap in ((resource.RLIMIT_CPU,30),(resource.RLIMIT_AS,268435456),(resource.RLIMIT_FSIZE,16384),(resource.RLIMIT_CORE,0)):",
 "              resource.setrlimit(which,(cap,cap))",
 "          signal.signal(signal.SIGALRM,stop); signal.setitimer(signal.ITIMER_REAL,30)",
 "          temp=Path(os.environ[\"RUNNER_TEMP\"]).resolve(strict=True)",
 "          dest=temp/\"p196-hosted-outercatalog-seal-failure\"",
 "          dest.mkdir(mode=0o700,exist_ok=False)",
 "          native=os.environ[\"P196_NATIVE_OUTCOME\"]; seal=os.environ[\"P196_SEAL_OUTCOME\"]",
 "          assert native in (\"success\",\"failure\",\"cancelled\") and seal in (\"failure\",\"cancelled\",\"skipped\")",
 "          receipt={\"schema\":\"p196.hosted.outercatalog.v1.seal-failure\",\"status\":\"FAILED_OUTPUT_SEAL_NO_COMPLETE_CUSTODY\",",
 "                   \"native_step_outcome\":native,\"seal_step_outcome\":seal,\"complete_output_publication\":False,",
 "                   \"output_root_trimmed\":False,\"bootstrap_identity\":None,\"bootstrap_read_failure\":None,",
 "                   \"exact_seal_error_retained_in_job_log\":True,\"native_acceptance\":None}",
 "          path=temp/\"p196-hosted-outercatalog-bundle\"/\"bootstrap.json\"",
 "          try:",
 "              fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW|os.O_CLOEXEC)",
 "              try:",
 "                  before=os.fstat(fd)",
 "                  assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_uid==os.getuid() and 0<before.st_size<=131072",
 "                  parts=[]; count=0",
 "                  while True:",
 "                      block=os.read(fd,min(65536,131073-count))",
 "                      if not block: break",
 "                      count+=len(block)",
 "                      assert count<=131072",
 "                      parts.append(block)",
 "                  after=os.fstat(fd)",
 "                  assert count==before.st_size and (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns,before.st_ctime_ns)==(after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns,after.st_ctime_ns)",
 "                  raw=b\"\".join(parts)",
 "                  receipt[\"bootstrap_identity\"]={\"bytes\":len(raw),\"sha256\":hashlib.sha256(raw).hexdigest(),",
 "                      \"git_blob\":hashlib.sha1(b\"blob \"+str(len(raw)).encode()+b\"\\0\"+raw).hexdigest()}",
 "              finally: os.close(fd)",
 "          except TimeoutError:",
 "              raise",
 "          except Exception as exc:",
 "              receipt[\"bootstrap_read_failure\"]=type(exc).__name__ if type(exc).__name__ in (\"AssertionError\",\"OSError\",\"FileNotFoundError\",\"PermissionError\",\"TimeoutError\") else \"BOUNDED_BOOTSTRAP_READ_FAILURE\"",
 "          raw=(json.dumps(receipt,sort_keys=True,separators=(\",\",\":\"),ensure_ascii=True)+\"\\n\").encode(\"ascii\")",
 "          assert len(raw)<=16384",
 "          fd=os.open(dest/\"FAILURE.json\",os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_CLOEXEC,0o600)",
 "          try:",
 "              offset=0",
 "              while offset<len(raw):",
 "                  written=os.write(fd,raw[offset:])",
 "                  assert written>0",
 "                  offset+=written",
 "              os.fsync(fd)",
 "          finally: os.close(fd)",
 "          print(\"P196_HOSTED_SEAL_FAILURE \"+raw.decode(\"ascii\"),end=\"\",flush=True)",
 "          signal.setitimer(signal.ITIMER_REAL,0)",
 "          PY",
 "      - name: Preserve only bounded output-seal failure receipt","        timeout-minutes: 3",
 "        if: "+E("always() && steps.seal_failure.outcome == 'success' && steps.seal.outcome != 'success'"),
 "        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","        with:",
 "          name: hosted-outercatalog-seal-failure-"+E("github.run_id")+"-"+E("github.run_attempt"),
 "          path: "+E("runner.temp")+"/p196-hosted-outercatalog-seal-failure/FAILURE.json",
 "          if-no-files-found: error","          include-hidden-files: false","          compression-level: 0",
 "          retention-days: 7",""
 ];
 const workflow=L.join("\n");
 let maximum=0,current=null,count=0;
 for(const line of workflow.split("\n")){
   if(line==="        run: |"){if(current!==null){maximum=Math.max(maximum,current);count++;}current=0;}
   else if(current!==null&&line.startsWith("          "))current+=line.slice(10).length+1;
   else if(current!==null){maximum=Math.max(maximum,current);count++;current=null;}
 }
 if(current!==null){maximum=Math.max(maximum,current);count++;}
 need(maximum<=21000&&count===4,"RENDERED_RUN_LIMITS");
 need(6+312+4+20+1+3<360&&18480+120<312*60,"HOSTED_JOB_FIT");
 return {selection:selected,selection_identity:H.pin(selected),workflow,workflow_identity:H.pin(workflow),
         maximum_run_characters:maximum,run_blocks:count,bound,actual_controller:null,actual_native:null};
};