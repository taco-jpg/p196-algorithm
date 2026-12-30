const sha256Text = function sha256Text(t){const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const L=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(L/2**(8*i))&255:(L>>>(8*i))&255);const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<a.length;o+=64){for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");};
const sha1Text = function sha1Text(t){
 const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;
 a.push(128);while(a.length%64!==56)a.push(0);
 const bits=n*8;for(let i=7;i>=0;i--)a.push(Math.floor(bits/2**(8*i))&255);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<a.length;off+=64){
  const w=new Array(80);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let A=h0,B=h1,C=h2,D=h3,E=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const v=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=v;}
  h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
 }
 return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
};
const gitBlobText = raw=>sha1Text("blob "+unescape(encodeURIComponent(raw)).length+"\0"+raw);
const parseLeanText = function parseLeanText(raw,module,pin){
 const sha=sha256Text,git=gitBlobText;
 const starts=[...raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|structure|instance)\s+[^\s(:]+/gm)];
 return starts.map((m,i)=>{
  const start=m.index,upper=i+1<starts.length?starts[i+1].index:raw.length;
  let block=raw.slice(start,upper);
  const stop=block.search(/^(?:#print\b|end\b|namespace\b|elab\b)/m);if(stop>=0)block=block.slice(0,stop);
  const full=block.trimEnd()+"\n";
  const head=full.match(/^(?:(private|protected|noncomputable)\s+)*(def|abbrev|theorem|lemma|structure|instance)\s+([^\s(:]+)/);
  const kind=head[2],name=head[3];
  const before=raw.slice(0,start),ns=[...before.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]).at(-1)||"";
  const type=kind==="structure"?full.trimEnd():full.slice(0,full.indexOf(":=")>=0?full.indexOf(":="):full.length).trimEnd();
  const identity={git_blob:git(full),bytes:unescape(encodeURIComponent(full)).length,sha256:sha(full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"};
  return {module,name,qualified_name:ns?ns+"."+name:name,kind,visibility:/^private\s/.test(full)?"private":"public",full_type:type,full_declaration:full,source:pin,declaration_identity:identity,source_start_utf16:start};
 });
};
function checkStd1(x){
const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v,eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),raw=x.controller.raw,old=x.old.raw,cfg=x.config.object,wf=x.workflow.raw,src=x.source.raw,inv=x.inverse.object;
for(const [name,item] of Object.entries(x)){if(item&&typeof item.raw==="string"&&item.pin){c(name+"/git",gitBlobText(item.raw)===item.pin.git_blob);c(name+"/bytes",unescape(encodeURIComponent(item.raw)).length===item.pin.bytes);c(name+"/sha256",sha256Text(item.raw)===item.pin.sha256);}}
c("inverse/before_pin",eq(inv.before_pin,x.old.pin));c("inverse/after_pin",eq(inv.after_pin,x.controller.pin));
c("inverse/unique_before",old.split(inv.forward.before).length===2);c("inverse/unique_after",raw.split(inv.forward.after).length===2);
c("inverse/full_forward",old.replace(inv.forward.before,inv.forward.after)===raw);c("inverse/full_reverse",raw.replace(inv.forward.after,inv.forward.before)===old);
function funcs(s){const a=[...s.matchAll(/^def (\w+)\(/gm)];return a.map((m,i)=>({name:m[1],body:s.slice(m.index,i+1<a.length?a[i+1].index:s.indexOf('if __name__ == "__main__":',m.index))}));}
const fs=funcs(raw),os=funcs(old);c("functions/nine",fs.length===9);c("functions/names",eq(fs.map(f=>f.name),os.map(f=>f.name)));
for(let i=0;i<fs.length;i++)if(fs[i].name!=="main")c("functions/unchanged/"+fs[i].name,fs[i].body===os[i].body);
c("tail/preserved",raw.slice(raw.indexOf('if __name__ == "__main__":'))===old.slice(old.indexOf('if __name__ == "__main__":')));
c("config/literal_exact",eq(JSON.parse(raw.match(/^CONFIG_PIN = (.+)$/m)[1]),x.config.pin));
c("config/frozen_limits",eq(cfg.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
c("config/class",cfg.result_class==="STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY");
c("config/source",eq(cfg.subject.source,x.source.pin));c("config/peer",cfg.source_peer===x.peer.pin.git_blob);c("config/reservation",cfg.reservation===x.reservation.pin.git_blob);
c("config/ledger",eq(cfg.prior_consumption,x.ledger.pin));c("config/selection",eq(cfg.separate_from_native58.selection,x.selection.pin));
c("source/reservation_identity",eq(x.reservation.object.subject.source,cfg.subject.source));c("source/reservation_full_body",x.reservation.object.subject.full_source===src);
c("source/peer_identity",eq(x.peer.object.subject?.source||x.peer.object.standalone_identity,cfg.subject.source));
const imports=[...src.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].split(/\s+/));c("source/onlyStd",eq(imports,["Std"])&&eq(imports,cfg.subject.imports));
const namespace=src.match(/^namespace (.+)$/m)[1],audits=[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>namespace+"."+m[1]);
c("source/eight",audits.length===8);c("source/ordered_audits",eq(audits,cfg.subject.audits));
c("source/unconsumed655",!x.ledger.object.consumed_source_ids.includes(cfg.subject.source.git_blob));
c("source/outside73",x.selection.object.subjects.length===73&&!x.selection.object.subjects.some(s=>s.source?.git_blob===cfg.subject.source.git_blob));
c("source/stock_scope",cfg.separate_from_native58.project_provider_restoration===false&&cfg.separate_from_native58.canonical1006_unchanged===true&&cfg.separate_from_native58.FFBA958_unchanged===true);
c("runtime/hydration_pin",eq(cfg.runtime.hydration_pin,x.hydration.pin));c("runtime/original_pin",eq(cfg.runtime.original_result_pin,x.runtimeOriginal.pin));
c("runtime/archive_bytes",cfg.runtime.archive.bytes===x.hydration.object.archive.bytes&&cfg.runtime.archive.bytes===x.runtimeOriginal.object.toolchain.bytes);
c("runtime/archive_sha",cfg.runtime.archive.sha256===x.hydration.object.archive.sha256&&cfg.runtime.archive.sha256===x.runtimeOriginal.object.toolchain.observed_archive_sha256);
c("runtime/executable",eq(cfg.runtime.executable,x.hydration.object.executable)&&eq(cfg.runtime.executable,x.runtimeOriginal.object.toolchain.executable));
c("runtime/version",cfg.runtime.version===x.hydration.object.original_version&&cfg.runtime.version===x.runtimeOriginal.object.toolchain.version.trim());
c("runtime/official_url",cfg.runtime.official_url===x.runtimeOriginal.object.toolchain.url);c("runtime/asset",cfg.runtime.official_asset_id===x.runtimeOriginal.object.toolchain.asset_id);
const clauses=[
'os.environ.get("GITHUB_REPOSITORY") == REPOSITORY','os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
'os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_REF") == "refs/heads/main"',
'require(activation == expected_activation, "Exact Root activation")',
'target["source"]["git_blob"] not in json.loads(ledger_raw)["consumed_source_ids"]',
'target["source"]["git_blob"] == "4120c9b0507c991ef4415faae2899b0d029738ab"',
'imports == target["imports"] == ["Std"]','if exc.code != 404:',
'result = api("POST", "/repos/" + REPOSITORY + "/git/blobs",',
'require(result.get("sha") == pin["git_blob"], "Created immutable blob identity")',
'base64.b64decode("".join(result["content"].split()), validate=True)',
'checked(received, pin, "Remote evidence readback")','tf.extractall(dest, filter="data")',
'checked(lean.read_bytes(), runtime["executable"], "Official Lean executable")',
'"version_probe_invocations": 0, "project_provider_restorations": 0',
'command = [str(lean), "-j", "1", "-o", str(obj), target["relative_source"]]',
'for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH", "GITHUB_TOKEN", "GH_TOKEN"):',
'env["LEAN_PATH"] = str(empty_imports)','env["LEAN_NUM_THREADS"] = "1"',
'resource.setrlimit(resource.RLIMIT_AS, (6442450944, 6442450944))',
'code = p.wait(timeout=1200)','os.killpg(p.pid, signal.SIGKILL)','start_new_session=True',
'"automatic_retry_allowed": False, "unknown_outcome_requires_preservation": True',
'require([x["declaration"] for x in rows] == expected, "Complete ordered axiom reports")',
'{"propext", "Classical.choice", "Quot.sound"}','require("sorryAx" not in text, "No admitted proof")',
'if code == 0 and not timed_out and obj.is_file():',
'"adoptable_within_stock_scope": False, "separate_replay_or_imported_type_acceptance": False',
'return 0 if receipt["status"] == "PASS" else 1','"source_process_entry_attempted": SOURCE_ENTERED',
'"Failure evidence remains in the original artifact; no source retry."'
];for(let i=0;i<clauses.length;i++)c("control/clause/"+i,raw.includes(clauses[i]));
const copyAt=raw.indexOf('for name, data in (("SOURCE.lean.txt", source)'),runtimeAt=raw.indexOf('lean = download_runtime(cfg["runtime"])'),markerAt=raw.indexOf('marker = save("SOURCE_CONSUMED.json"'),pubAt=raw.indexOf('initial = [publish("SOURCE_CONSUMED.json", marker)'),entryAt=raw.indexOf('SOURCE_ENTERED = True'),popenAt=raw.indexOf('p = subprocess.Popen(command');
c("order/fallback_before_runtime",copyAt>0&&copyAt<runtimeAt);c("order/runtime_before_marker",runtimeAt<markerAt);c("order/marker_before_remote",markerAt<pubAt);c("order/remote_before_entry",pubAt<entryAt&&entryAt<popenAt);
for(const name of ["SOURCE.lean.txt","CONFIG.json","CONSUMPTION655.json","ACTIVATE.json","CONTROLLER.py.txt"])c("fallback/"+name,inv.forward.after.includes('"'+name+'"'));
c("process/one_source_site",(raw.match(/subprocess\.Popen\(command/g)||[]).length===1);c("process/one_decompression_site",(raw.match(/subprocess\.Popen\(\["zstd"/g)||[]).length===1);
c("http/no_ref_endpoint",!raw.includes("/git/refs")&&!raw.includes("/git/commits")&&!raw.includes("/actions/runs"));
c("http/method_sites",eq([...raw.matchAll(/api\("(GET|POST)"/g)].map(m=>m[1]),["GET","POST","GET"]));
for(const [name,clause]of [
["main","branches: [main]"],["activation_path","research/checkpoints/494839-std1/ACTIVATE.json"],["first_attempt","if: github.run_attempt == 1"],["concurrency","group: p196-root494839-std1-4120c9b"],["no_cancel","cancel-in-progress: false"],["runner","runs-on: ubuntu-24.04"],["timeout","timeout-minutes: 35"],["permission","permissions:\n  contents: write"],["credentials","persist-credentials: false"],["controller","run: python3 research/checkpoints/494839-std1/controller.py"],["always","if: always()"],["retention","retention-days: 30"],["artifact_presence","if-no-files-found: error"]])c("workflow/"+name,wf.includes(clause));
for(const ext of ["*.json","*.txt","*.olean"])c("workflow/artifact/"+ext,wf.includes("/p196-root494839-std1-"+"$"+"{{ github.run_id }}/"+ext));
const findings=checks.filter(y=>!y.pass);return{schema:"P196_STD1_TEXT_DATA_SCOPE_CHECKS_V1",checks,counts:{checks:checks.length,findings:findings.length},findings,status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",execution:{controller:false,source:false,lean:false,network_function:false,native:false}};
}
({checkStd1,sha256Text,gitBlobText})
