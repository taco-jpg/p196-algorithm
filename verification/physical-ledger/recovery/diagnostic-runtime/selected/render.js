return function(H, unboundRaw, relayRaw, testsRaw, rootReview, mainBefore) {
 const need=(value,code)=>{if(!value)throw Error(code);}, S=JSON.parse(unboundRaw);
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 need(S.schema==="p196-fixed-python-evidence-transfer-selection-v1"&&S.repository==="taco-jpg/p196-algorithm"&&S.branch==="main","SELECTION_SCOPE");
 need(S.main_before===null&&S.source_review===null&&S.execution===null,"PREBOUND");
 need(same(H.pin(relayRaw),S.programs["relay.py"])&&same(H.pin(testsRaw),S.programs["test_relay.py"]),"PROGRAM_IDENTITY");
 need(S.target.run_id===52791533490&&S.target.run_attempt===1&&S.target.artifact_id===18257438046&&
  S.target.archive.bytes===190908779&&S.target.archive.sha256==="30ccc0a14a125f06fa4f438c49e938a4ce79d779dc0db060f9bb1d3e1c391b2c","FIXED_ARTIFACT");
 need(S.workflow_path===".github/workflows/recover-physical-ledger-integration.yml","WORKFLOW_PATH");
 const bound=(rootReview!==null&&rootReview!==undefined)||(mainBefore!==null&&mainBefore!==undefined);
 if(bound){
  need(rootReview!==null&&rootReview!==undefined&&mainBefore!==null&&mainBefore!==undefined,"BOTH_BINDINGS_REQUIRED");
  need(Object.keys(rootReview).sort().join(",")==="bytes,git_blob,sha256"&&Number.isInteger(rootReview.bytes)&&rootReview.bytes>0&&rootReview.bytes<=1048576&&
   /^[0-9a-f]{40}$/.test(rootReview.git_blob)&&/^[0-9a-f]{64}$/.test(rootReview.sha256),"ROOT_REVIEW_PIN");
  need(Object.keys(mainBefore).sort().join(",")==="commit,tree"&&["commit","tree"].every(k=>typeof mainBefore[k]==="string"&&/^[0-9a-f]{40}$/.test(mainBefore[k])&&mainBefore[k]!=="0".repeat(40)),"MAIN_BEFORE");
  S.source_review=rootReview;S.main_before=mainBefore;
 }
 const selected=JSON.stringify(S,null,2)+"\n";
 const records=[["relay.py",relayRaw],["test_relay.py",testsRaw],["selection.json",selected]].map(([path,text])=>({path,identity:H.pin(text),complete_utf8:text}));
 const payload=JSON.stringify({schema:"p196-owned-evidence-transfer-bundle-v1",records})+"\n";
 const b64=raw=>{const a=H.utf8(raw),c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const x=(a[i]<<16)|((a[i+1]||0)<<8)|(a[i+2]||0);s+=c[x>>>18&63]+c[x>>>12&63]+(i+1<a.length?c[x>>>6&63]:"=")+(i+2<a.length?c[x&63]:"=");}return s;};
 const encoded=b64(payload),fragments=[];for(let i=0;i<encoded.length;i+=10000)fragments.push(encoded.slice(i,i+10000));
 need(fragments.length>0&&fragments.length<=24,"BUNDLE_FRAGMENT_BOUND");
 const E=x=>"$"+"{{ "+x+" }}",bundle=E("runner.temp")+"/p196-evidence-transfer-"+E("github.run_id")+"-"+E("github.run_attempt");
 const bootstrap=[
 "import base64, hashlib, json, os","from pathlib import Path",
 "raw = base64.b64decode(''.join(os.environ['P196_PART_'+str(i)] for i in range(int(os.environ['P196_PART_COUNT']))), validate=True)",
 "assert len(raw) == int(os.environ['P196_PAYLOAD_BYTES']) and hashlib.sha256(raw).hexdigest() == os.environ['P196_PAYLOAD_SHA256']",
 "value = json.loads(raw)",
 "assert value['schema'] == 'p196-owned-evidence-transfer-bundle-v1'",
 "assert [row['path'] for row in value['records']] == ['relay.py', 'test_relay.py', 'selection.json']",
 "root = Path(os.environ['P196_BUNDLE'])","assert root.is_absolute() and not root.exists()","root.mkdir(mode=0o700)",
 "for row in value['records']:",
 "    body = row['complete_utf8'].encode('utf-8')",
 "    pin = {'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(body)).encode()+b'\\0'+body).hexdigest()}",
 "    assert pin == row['identity']",
 "    if row['path'].endswith('.py'): compile(body, row['path'], 'exec')",
 "    with (root/row['path']).open('xb') as stream: stream.write(body)",
 "    assert (root/row['path']).read_bytes() == body",
 "print('Owned transfer bundle identities authenticated; no archive request performed.')"
 ].join("\n");
 const lines=[
 "name: Recover exact fixed ledger outputs","on:","  push:","    branches: [main]",
 "    paths: [.github/workflows/recover-physical-ledger-integration.yml]",
 "permissions:","  actions: read","  contents: write","concurrency:","  group: physical-ledger-output-recovery",
 "  cancel-in-progress: false","jobs:","  transfer:","    if: >-","      "+(bound?"true":"false")+" &&",
 "      github.repository == 'taco-jpg/p196-algorithm' &&","      github.repository_id == '1417407400' &&",
 "      github.actor_id == '128518157' &&","      github.run_attempt == 1 &&",
 "      github.event_name == 'push' && github.ref == 'refs/heads/main' &&",
 "      github.event.created == false && github.event.deleted == false && github.event.forced == false &&",
 "      github.event.before == '"+(bound?mainBefore.commit:"0".repeat(40))+"' &&",
 "      github.event.after == github.sha && github.event.after != github.event.before",
 "    runs-on: ubuntu-latest","    timeout-minutes: 45","    env:",'      PYTHONDONTWRITEBYTECODE: "1"',"    steps:",
 "      - name: Materialize three exact owned transfer files","        timeout-minutes: 1","        env:",
 "          P196_BUNDLE: "+bundle,'          P196_PART_COUNT: "'+fragments.length+'"',
 '          P196_PAYLOAD_BYTES: "'+H.pin(payload).bytes+'"','          P196_PAYLOAD_SHA256: "'+H.pin(payload).sha256+'"',
 ...fragments.map((x,i)=>'          P196_PART_'+i+': "'+x+'"'),
 "        run: |","          set -euo pipefail","          python3 -I -B - <<'PY'",
 ...bootstrap.split("\n").map(x=>"          "+x),"          PY",
 "      - name: Exercise twenty-six owned network-free recovery cases","        timeout-minutes: 2","        env:",
 "          P196_BUNDLE: "+bundle,
 "        run: |","          set -euo pipefail",
 '          mkdir "$P196_BUNDLE-fixtures"',
 '          set +e',
 '          python3 -I -B "$P196_BUNDLE/test_relay.py" --relay "$P196_BUNDLE/relay.py" --selection "$P196_BUNDLE/selection.json" -v > "$P196_BUNDLE-fixtures/stdout" 2> "$P196_BUNDLE-fixtures/stderr"',
 '          status=$?',
 '          set -e',
 '          printf "%s\\n" "$status" > "$P196_BUNDLE-fixtures/exit"',
 '          cat "$P196_BUNDLE-fixtures/stdout" "$P196_BUNDLE-fixtures/stderr"',
 '          exit "$status"',
 "      - name: Recover one exact original ZIP and publish bounded diagnostic and gzip blobs","        timeout-minutes: 33","        env:",
 "          P196_BUNDLE: "+bundle,"          P196_OUTPUT: "+E("runner.temp")+"/p196-ledger-recovery-output",
 '          P196_SELECTION_SHA256: "'+H.pin(selected).sha256+'"',"          GITHUB_TOKEN: "+E("github.token"),
 "        run: |","          set -euo pipefail",
 '          python3 -I -B "$P196_BUNDLE/relay.py" --selection "$P196_BUNDLE/selection.json" --output "$P196_OUTPUT"',
 "      - name: Preserve complete original DATA and honest failures",
 "        if: always()",
 "        timeout-minutes: 8",
 "        uses: actions/upload-artifact@v4",
 "        with:",
 "          name: physical-ledger-recovery-"+E("github.run_id")+"-"+E("github.run_attempt"),
 "          compression-level: 0",
 "          retention-days: 7",
 "          if-no-files-found: warn",
 "          include-hidden-files: false",
 "          path: |",
 "            "+E("runner.temp")+"/p196-ledger-recovery-output",
 "            "+bundle,
 "            "+bundle+"-fixtures",""
 ];
 return {selection:selected,selection_identity:H.pin(selected),workflow:lines.join("\n"),workflow_identity:H.pin(lines.join("\n")),
  payload_identity:H.pin(payload),fragments:fragments.length,max_fragment_chars:Math.max(...fragments.map(x=>x.length)),
  bound_review:rootReview||null,bound_before:mainBefore||null,actual_execution:null};
};