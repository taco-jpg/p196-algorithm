return function render(H,bootstrapRaw,controlRaw,uploadGuardRaw) {
  function need(v,m){if(!v)throw Error(m);}
  function b64(raw){const b=H.utf8(raw),a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<b.length;i+=3){const x=(b[i]<<16)|((b[i+1]||0)<<8)|(b[i+2]||0);s+=a[(x>>>18)&63]+a[(x>>>12)&63]+(i+1<b.length?a[(x>>>6)&63]:"=")+(i+2<b.length?a[x&63]:"=");}return s;}
  const c=JSON.parse(controlRaw),boot=H.pin(bootstrapRaw),control=H.pin(controlRaw);
  need(typeof uploadGuardRaw==="string"&&H.pin(uploadGuardRaw).bytes<=16000,"bounded independent upload guard");
  const uploadGuard=H.pin(uploadGuardRaw);
  need(JSON.stringify(c.upload_guard)===JSON.stringify(uploadGuard),"exact selected upload guard");
  need(c.repository==="taco-jpg/p196-algorithm" && c.mode==="combined-accepted-table-exact-metadata-and-two-gates" && c.full_generation===false && c.later_intake_included===true,"scope");
  need(c.status==="INERT_SOURCE_ONLY" || c.status==="GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW","status");
  if(c.status==="GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW"){
    need(c.authority?.enabled===true&&c.authority.activation_limit===1&&c.authority.target?.commit===c.target.commit,"genuine exact authority");
    for(const k of ["controller_source","root_source_review","independent_source_review","root_input_review","input_binding","input_DATA_adoption","current_successful_input","metadata_owner_binding","metadata_owner_report","metadata_owner_admission"])need(c[k]?.git_blob?.match(/^[0-9a-f]{40}$/)&&c[k]?.sha256?.match(/^[0-9a-f]{64}$/),"current "+k);
    need(JSON.stringify(c.authority.metadata_target)===JSON.stringify(c.metadata_target)&&JSON.stringify(c.authority.metadata_selection)===JSON.stringify(c.metadata_selection),"genuine exact metadata authority");
  } else need(c.authority===null&&c.controller_source===null&&c.metadata_owner_binding===null&&c.metadata_owner_report===null&&c.metadata_owner_admission===null,"inert fields");
  const wireRaw=JSON.stringify({bootstrap:boot,bootstrap_base64:b64(bootstrapRaw),control,control_base64:b64(controlRaw)})+"\n";
  const wire=H.pin(wireRaw),encoded=b64(wireRaw),parts=[];
  for(let i=0;i<encoded.length;i+=14000)parts.push(encoded.slice(i,i+14000));
  const fragmentPins=parts.map(p=>H.pin(p));
  const lines=["name: Append accepted ledger tables and compose exact metadata","on:","  push:","    branches: [main]","    paths:","      - .github/workflows/append-physical-ledger.yml","permissions:","  contents: write","concurrency:","  group: physical-ledger-append-once","  cancel-in-progress: false","jobs:","  integration:","    runs-on: ubuntu-24.04","    timeout-minutes: 180","    steps:"];
  const runs=[];
  function step(name,run,token=false){runs.push(run);lines.push("      - name: "+name,"        shell: bash");if(token)lines.push("        env:","          GH_TOKEN: \u0024{{ github.token }}","          P196_INTEGRATION_CONTROL_PIN: '"+JSON.stringify(control)+"'");lines.push("        run: |",...run.split("\n").map(x=>"          "+x));}
  parts.forEach((p,i)=>{
    const script=["python3 - <<'PY'","import os, time","from pathlib import Path","root = Path(os.environ['RUNNER_TEMP']) / 'p196-ledger-integration-wire'"];
    if(i===0)script.push("root.mkdir(mode=0o700, exist_ok=False)","(root / 'materialization-start').write_text(str(time.monotonic()), encoding='ascii')");
    else script.push("assert time.monotonic() - float((root / 'materialization-start').read_text()) <= 60");
    script.push("(root / 'fragment-"+String(i).padStart(2,"0")+"').write_text("+JSON.stringify(p)+", encoding='ascii')","PY");
    step("Retain bounded source fragment "+(i+1),script.join("\n"));
  });
  const assemble=["python3 - <<'PY'","import ast, base64, hashlib, json, os, runpy, time","from pathlib import Path",
    "root = Path(os.environ['RUNNER_TEMP']) / 'p196-ledger-integration-wire'",
    "assert time.monotonic() - float((root / 'materialization-start').read_text()) <= 60",
    "def pin(b):",
    "    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\\0'+b).hexdigest()}",
    "pins = "+JSON.stringify(fragmentPins),
    "fragments = [(root / ('fragment-%02d' % i)).read_bytes() for i in range(len(pins))]",
    "assert [pin(b) for b in fragments] == pins",
    "raw = base64.b64decode(b''.join(fragments), validate=True)",
    "assert pin(raw) == "+JSON.stringify(wire),
    "value = json.loads(raw)",
    "bootstrap = base64.b64decode(value['bootstrap_base64'], validate=True)",
    "control = base64.b64decode(value['control_base64'], validate=True)",
    "assert pin(bootstrap) == value['bootstrap'] == "+JSON.stringify(boot),
    "assert pin(control) == value['control'] == "+JSON.stringify(control),
    "ast.parse(bootstrap.decode('utf-8'), filename='bootstrap.py')",
    "(root / 'bootstrap.py').write_bytes(bootstrap)",
    "(root / 'Root-controls.json').write_bytes(control)",
    "runpy.run_path(str(root / 'bootstrap.py'), run_name='__main__')","PY"].join("\n");
  step("Authenticate source and exact current controls",assemble,true);
  lines.push("      - name: Check out the fixed source candidate","        uses: actions/checkout@v4","        with:",
    "          ref: "+c.target.commit,"          path: integration-input","          fetch-depth: 1","          persist-credentials: false");
  const run="python3 -I -B \"$RUNNER_TEMP/p196-ledger-integration-wire/bundle/integration_controller.py\" --mode run --repo \"$GITHUB_WORKSPACE/integration-input\" --out \"$RUNNER_TEMP/p196-ledger-integration-evidence\" --private \"$RUNNER_TEMP/p196-ledger-integration-private\" --bootstrap \"$RUNNER_TEMP/p196-ledger-integration-wire/bootstrap.json\"";
  step("Append, compose metadata, check and retain the exact candidate",run,true);
  const guardRun=["python3 - <<'PY'","import base64, hashlib, os, runpy","from pathlib import Path",
    "root = Path(os.environ['RUNNER_TEMP']).resolve(strict=True)",
    "raw = base64.b64decode("+JSON.stringify(b64(uploadGuardRaw))+", validate=True)",
    "actual = {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\\0'+raw).hexdigest()}",
    "assert actual == "+JSON.stringify(uploadGuard),
    "path = root / 'p196-ledger-integration-upload-guard.py'",
    "with path.open('xb') as stream: stream.write(raw)",
    "runpy.run_path(str(path), run_name='__main__')","PY"].join("\n");
  runs.push(guardRun);
  lines.push("      - name: Admit a complete bounded upload snapshot","        id: evidence_admission",
    "        if: always()","        timeout-minutes: 12","        shell: bash","        run: |",
    ...guardRun.split("\n").map(line=>"          "+line));
  lines.push("      - name: Preserve the admitted complete output and failure snapshot",
    "        if: always() && steps.evidence_admission.outputs.complete == 'true'",
    "        uses: actions/upload-artifact@v4","        with:",
    "          name: physical-ledger-append-\u0024{{ github.run_id }}-\u0024{{ github.run_attempt }}",
    "          path: \u0024{{ runner.temp }}/p196-ledger-integration-upload/",
    "          compression-level: 6","          retention-days: 7","          if-no-files-found: error");
  lines.push("      - name: Preserve the bounded upload admission or refusal",
    "        if: always() && steps.evidence_admission.outputs.diagnostic == 'true'",
    "        uses: actions/upload-artifact@v4","        with:",
    "          name: physical-ledger-append-diagnostic-\u0024{{ github.run_id }}-\u0024{{ github.run_attempt }}",
    "          path: \u0024{{ runner.temp }}/p196-ledger-integration-publication/diagnostic.json",
    "          compression-level: 6","          retention-days: 7","          if-no-files-found: error");
  need(runs.every(r=>r.length<=21000),"GitHub run-body limit");
  const workflow=lines.join("\n")+"\n";
  return {workflow,identity:H.pin(workflow),wire,fragments:fragmentPins,run_lengths:runs.map(r=>r.length),
    control,bootstrap:boot,upload_guard:uploadGuard,current_authority:c.authority,original_requests:0,native_commands:0};
};