return function(H, bundle, controlsRaw) {
 const need=(x,label)=>{if(!x)throw Error(label);}, same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const required=["configuration.json","failed-manifest.json","failed-receipt.json","generation_runner.py","outercatalog_driver.py","recover_saved.py","relay-selection.json","relay.py","test_relay.py","test_saved.py","upload_guard.py"];
 need(Object.keys(bundle).sort().join("\n")===required.join("\n"),"EXACT_ELEVEN_OWNED_BODIES");
 const C=JSON.parse(bundle["configuration.json"]), K=JSON.parse(controlsRaw);
 const pin=(p,max=8388608)=>p&&Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"&&Number.isInteger(p.bytes)&&p.bytes>0&&p.bytes<=max&&/^[a-f0-9]{40}$/.test(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256);
 need(same(K.configuration,H.pin(bundle["configuration.json"]))&&same(K.saved_target,C.saved_target)&&same(K.consumed_original,C.consumed_original),"FIXED_CONTROL_DATA");
 need(K.saved_target.artifact_id===18267793657&&K.consumed_original.artifact_id===18266275085&&K.saved_target.archive.bytes===283749697,"FIXED_DISTINCT_ARTIFACTS");
 for(const [name,p] of Object.entries({...C.programs,...C.records}))need(same(H.pin(bundle[name]),p),"LITERAL_DEPENDENCY:"+name);
 need(same(K.programs,{"recover_saved.py":H.pin(bundle["recover_saved.py"]),"test_saved.py":H.pin(bundle["test_saved.py"])}),"CURRENT_PROGRAMS");
 const bound=K.status==="GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW";
 const rootKeys=["source","Root_source_adoption","Root_input_admission","independent_review"];
 if(bound){
  rootKeys.forEach(k=>need(pin(K[k]),"GENUINE_REVIEW_PIN:"+k));
  const a=K.authority;
  need(a&&a.enabled===true&&a.scope==="one-saved-artifact-and-fresh-recovery-custody"&&a.activation_limit===1&&a.saved_artifact_requests===1&&a.custody_push_limit===1,"BOUND_AUTHORITY");
  need(/^[a-f0-9]{32,64}$/.test(a.nonce)&&a.custody_ref==="refs/heads/organization/physical-ledger-recovery-"+a.nonce&&a.custody_expected_old===null,"CREATION_ONLY_REF");
  ["original_producer_artifact_requests","original_log_requests","native_commands","main_updates","validation_ref_updates","existing_ref_rewrites"].forEach(k=>need(a[k]===0,"ZERO_SCOPE:"+k));
  for(const k of ["main_before","publication_base"])need(a[k]&&/^[a-f0-9]{40}$/.test(a[k].commit)&&/^[a-f0-9]{40}$/.test(a[k].tree),"EXACT_BASE");
  need(["refs/heads/main","refs/heads/organization/physical-reorganization-validation"].includes(a.publication_base.ref),"PUBLISHED_BASE_REF");
 }else{
  need(K.status==="INERT_SOURCE_TEMPLATE"&&K.authority===null&&rootKeys.every(k=>K[k]===null),"INERT_TEMPLATE_ONLY");
 }
 need(K.current_DATA===null&&K.candidate===null&&K.canonical_gate_acceptance===null&&K.native_acceptance===null,"NO_PREBOUND_RUNTIME_CREDIT");
 const records=[...required.map(path=>({path,identity:H.pin(bundle[path]),complete_utf8:bundle[path]})),
  {path:"Root-controls.json",identity:H.pin(controlsRaw),complete_utf8:controlsRaw}];
 const payload=JSON.stringify({schema:"p196.saved-recovery.materialization.v1",records})+"\n";
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const bytes=H.utf8(payload);let b64="";
 for(let i=0;i<bytes.length;i+=3){const n=(bytes[i]<<16)|((bytes[i+1]||0)<<8)|(bytes[i+2]||0);b64+=alphabet[n>>>18&63]+alphabet[n>>>12&63]+(i+1<bytes.length?alphabet[n>>>6&63]:"=")+(i+2<bytes.length?alphabet[n&63]:"=");}
 const fragments=[];for(let i=0;i<b64.length;i+=10000)fragments.push(b64.slice(i,i+10000));
 need(fragments.length<=64,"FINITE_FRAGMENT_COUNT");
 const E=x=>"$"+"{{ "+x+" }}",wire=E("runner.temp")+"/p196-ledger-integration-wire";
 const bootstrap=[
 "import base64, hashlib, json, os",
 "from pathlib import Path",
 "raw=base64.b64decode(''.join(os.environ['P196_PART_'+str(i)] for i in range(int(os.environ['P196_PART_COUNT']))),validate=True)",
 "assert len(raw)==int(os.environ['P196_PAYLOAD_BYTES']) and hashlib.sha256(raw).hexdigest()==os.environ['P196_PAYLOAD_SHA256']",
 "value=json.loads(raw)",
 "assert value['schema']=='p196.saved-recovery.materialization.v1'",
 "assert [r['path'] for r in value['records']]=="+JSON.stringify(records.map(x=>x.path)),
 "root=Path(os.environ['P196_WIRE'])",
 "assert root.is_absolute() and root.parent.resolve(strict=True)==Path(os.environ['RUNNER_TEMP']).resolve(strict=True) and not root.exists()",
 "root.mkdir(mode=0o700)",
 "for row in value['records']:",
 "    body=row['complete_utf8'].encode('utf-8')",
 "    actual={'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(body)).encode()+b'\\0'+body).hexdigest()}",
 "    assert actual==row['identity']",
 "    if row['path'].endswith('.py'): compile(body,row['path'],'exec')",
 "    with (root/row['path']).open('xb') as stream: stream.write(body)",
 "    assert (root/row['path']).read_bytes()==body",
 "print('Exact owned saved-recovery bundle authenticated; no artifact request.')"
 ].join("\n");
 const execution=["set -euo pipefail",'python3 -I -B "$P196_WIRE/recover_saved.py" --mode run --controls "$P196_WIRE/Root-controls.json"'].join("\n");
 const guard=['set -euo pipefail','python3 -I -B "$P196_WIRE/upload_guard.py"'].join("\n");
 const blocks=[bootstrap,execution,guard];need(blocks.every(x=>H.utf8(x).length<=21000),"ALL_RUN_BLOCK_CAPS");

 const lines=[
 "name: Recover saved ledger data into immutable Git custody",
 "on:","  push:","    branches: [main]","    paths: [.github/workflows/recover-saved-ledger-data.yml]",
 "permissions:","  actions: read","  contents: write","concurrency:","  group: saved-ledger-data-recovery","  cancel-in-progress: false",
 "jobs:","  recover:","    if: >-","      "+(bound?"true":"false")+" &&",
 "      github.repository == 'taco-jpg/p196-algorithm' &&","      github.repository_id == '1417407400' &&",
 "      github.actor_id == '128518157' && github.run_attempt == 1 &&",
 "      github.event_name == 'push' && github.ref == 'refs/heads/main' &&",
 "      github.event.created == false && github.event.deleted == false && github.event.forced == false &&",
 "      github.event.before == '"+(bound?K.authority.main_before.commit:"0".repeat(40))+"' &&",
 "      github.event.after == github.sha && github.event.after != github.event.before",
 "    runs-on: ubuntu-latest","    timeout-minutes: 120","    env:",'      PYTHONDONTWRITEBYTECODE: "1"',"    steps:",
 "      - name: Authenticate twelve complete owned wire files","        timeout-minutes: 1","        env:",
 "          P196_WIRE: "+wire,'          P196_PART_COUNT: "'+fragments.length+'"',
 '          P196_PAYLOAD_BYTES: "'+H.pin(payload).bytes+'"','          P196_PAYLOAD_SHA256: "'+H.pin(payload).sha256+'"',
 ...fragments.map((x,i)=>'          P196_PART_'+i+': "'+x+'"'),
 "        run: |","          set -euo pipefail","          python3 -I -B - <<'PY'",
 ...bootstrap.split("\n").map(x=>"          "+x),"          PY",
 "      - name: Gate forty owned cases then recover one saved artifact and publish one fresh custody ref",
 "        timeout-minutes: 92","        env:","          P196_WIRE: "+wire,
 '          P196_CONTROLS_SHA256: "'+H.pin(controlsRaw).sha256+'"',"          GITHUB_TOKEN: "+E("github.token"),
 "        run: |",...execution.split("\n").map(x=>"          "+x),
 "      - name: Six-case independent complete-upload admission","        id: admission","        if: always()",
 "        timeout-minutes: 10","        env:","          P196_WIRE: "+wire,
 "        run: |",...guard.split("\n").map(x=>"          "+x),
 "      - name: Preserve admitted complete saved originals and failed or successful execution",
 "        if: always() && steps.admission.outputs.complete == 'true'","        timeout-minutes: 10",
 "        uses: actions/upload-artifact@v4","        with:",
 "          name: saved-ledger-recovery-"+E("github.run_id")+"-"+E("github.run_attempt"),
 "          compression-level: 0","          retention-days: 7","          include-hidden-files: false",
 "          if-no-files-found: error","          path: "+E("runner.temp")+"/p196-ledger-integration-upload",
 "      - name: Preserve bounded admission diagnostic",
 "        if: always() && steps.admission.outputs.diagnostic == 'true'","        timeout-minutes: 2",
 "        uses: actions/upload-artifact@v4","        with:",
 "          name: saved-ledger-recovery-diagnostic-"+E("github.run_id")+"-"+E("github.run_attempt"),
 "          compression-level: 0","          retention-days: 7","          if-no-files-found: error",
 "          path: "+E("runner.temp")+"/p196-ledger-integration-publication/diagnostic.json",""
 ];
 const workflow=lines.join("\n");
 return {workflow,identity:H.pin(workflow),payload_identity:H.pin(payload),fragments:fragments.length,
  max_fragment_chars:Math.max(...fragments.map(x=>x.length)),run_lengths:blocks.map(x=>H.utf8(x).length),
  control:H.pin(controlsRaw),bound,actual_execution:null};
};