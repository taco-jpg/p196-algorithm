"use strict";
// Pure DATA checker. Supply complete immutable UTF8 packet bodies as an object.
// This file performs no network, filesystem, subprocess, Lean, model, or original-provider operation.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:sha1(utf8("blob "+a.length+"\0").concat(a)),crc32:crc32(a)};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}





function buildCollector(files) {
  const original = files["prior/eight16/collect_original.py"];
  let source = original;
  const groups = [];
  function replace(name, before, after, expected) {
    const positions = [];
    for (let at = source.indexOf(before); at >= 0; at = source.indexOf(before, at + before.length)) positions.push(at);
    if (!before || !positions.length || (expected !== undefined && positions.length !== expected)) throw new Error("exact source replacement count: " + name);
    const previous = source;
    let shift = 0;
    const edits = positions.map(position => {
      const row = {offset_before: position, offset_after: position + shift};
      shift += after.length - before.length;
      return row;
    });
    source = source.split(before).join(after);
    groups.push({name, before, after, count: positions.length, edits,
      offset_unit: "JavaScript UTF-16 code units; complete UTF8 bodies are separately pinned",
      whole_before: pins(previous), whole_after: pins(source)});
  }
  const replacements = [
    ["selected original head","8846db7772af640235e7355e0a093a13a84d7059","beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"],
    ["selected original run","51934462967","51960905267"],
    ["selected original job","160570732168","160653707097"],
    ["selected original artifact","17906607394","17916748435"],
    ["selected original workflow","469044700","469247729"],
    ["selected original outer byte count","20386088","26098133"],
    ["selected original outer digest","3f7403145831fd8864bab6979f3476381d9644e08ad6476df303e2091c19dd82","e44f20ac2ab952157f44d915ff869ef72ed31900c9bfffbb58c7558a8078005c"],
    ["selected original parent tree","7becd21304950c195052580ccb6d91cfb16fd9cf","006122bccec1a2192e237f2ad96e18eb1ee57f5c"],
    ["native route, receipt and physical root names","eight16-symbolic-chain","eight17-qfour-qonetwo"],
    ["DATA route identity","eight16-chain","qfour-qonetwo"],
    ["DATA human label","Eight16 chain R1","QFour/QOneTwo retry1"],
    ["required current review and terminal marker","EIGHT16_CHAIN_R1","QFOUR_QONETWO_RETRY1_46"],
    ["current original artifact label",'"f86-eight17-qfour-qonetwo-51960905267-1"','"f86-eight17-qfour-qonetwo-retry1-51960905267-1"'],
    ["all earlier selected originals remain forbidden","FORBIDDEN_RUNS = (51902583816, 51908317653, 51925860684, 51926026278)","FORBIDDEN_RUNS = (51902583816, 51908317653, 51925860684, 51926026278, 51949006588, 51935118968, 51934462967)"],
    ["current 46/2/2/6 scope",'"accepted_inputs": 43, "new_modules": 3, "new_endpoints": 3, "native_stages": 9','"accepted_inputs": 46, "new_modules": 2, "new_endpoints": 2, "native_stages": 6'],
    ["current bootstrap cardinality","len(target[\"bootstrap_files\"]) == 1572","len(target[\"bootstrap_files\"]) == 1774"],
    ["two original telescope labels",'"three exact original public telescopes"','"two exact original public telescopes"'],
    ["two original telescope records",'len(target["targets"]) == len(target["endpoints"]) == 3','len(target["targets"]) == len(target["endpoints"]) == 2'],
    ["actual bootstrap step name","Preserve and verify exact forty-three-input bootstrap","Preserve and verify exact forty-six-input bootstrap"],
    ["actual ordered proof step name","Verify three exact Eight16 chain modules and three complete endpoints","Verify QFour then QOneTwo: two new modules and two complete endpoints"],
    ["six native stages label","nine-stage","six-stage"],
    ["six native stage launch counts",'run["native_processes_started"] == run["native_launch_attempts"] == 9','run["native_processes_started"] == run["native_launch_attempts"] == 6'],
    ["six records and two targets",'len(run["stages"]) == 9 and len(run["targets"]) == 3','len(run["stages"]) == 6 and len(run["targets"]) == 2'],
    ["complete input label","complete43","complete46"],
    ["exact input label","exact43","exact46"],
    ["input receipt label","all43","all46"],
    ["exact46 guard counts"," == 43"," == 46"],
    ["restored46 object counts",'"count": 43','"count": 46'],
    ["two selected new objects label","only the three selected original new objects","only the two selected original new objects"],
    ["six stage restoration label","before the nine native stages","before the six native stages"],
    ["six observed native process count",'"original_new_native_processes": 9','"original_new_native_processes": 6'],
    ["current native scope label","exact46/3/3/9","exact46/2/2/6"],
    ["1773 input pins",'len(pins["files"]) == 1571','len(pins["files"]) == 1773'],
    ["1772 approval label","genuine1570","genuine1772"],
    ["1772 immutable approvals","len(immutable) == 1570","len(immutable) == 1772"]
  ];
  for (const [name,before,after] of replacements) replace(name,before,after);
  replace("prior failed QFour is an explicit forbidden scope",
    '"Twenty19_original": "OUTSIDE_SCOPE",\n              "prior_native_or_model_reexecution": False}',
    '"Twenty19_original": "OUTSIDE_SCOPE",\n              "prior_native_or_model_reexecution": False,\n              "prior_QFour_failed_original": "OUTSIDE_SCOPE_LOG1_ART0"}',1);
  replace("actual nine accepted cohorts",
    '(run["original35_count"], run["accepted91_count"], run["accepted_prior_ten_count"],\n           run["accepted_boundary_count"], run["accepted_eight_count"], run["accepted_eight49_count"])\n              == (35, 3, 2, 1, 1, 1)',
    '(run["original35_count"], run["accepted91_count"], run["accepted_prior_ten_count"],\n           run["accepted_boundary_count"], run["accepted_eight_count"], run["accepted_eight17_count"],\n           run["accepted_eleventh33_count"], run["accepted_twenty_count"], run["accepted_nineteen_count"])\n              == (35, 3, 2, 1, 1, 1, 1, 1, 1)',1);
  replace("same exact two-source types and five conclusion implications",
    'and all(ep["original_binders"] == 17 and ep["original_premises"] == 14\n                  for ep in target["endpoints"])',
    'and all(ep["original_binders"] == 17 and ep["original_premises"] == 14\n                  and ep["conclusion_implications"] == 5 for ep in target["endpoints"])',1);
  const oldOmission = '    expected_bootstrap = {row["path"]: row for row in target["bootstrap_files"]}\n    actual_bootstrap = {name[len(prefix):]: name for name in files if name.startswith(prefix)}\n    check("all1572 exact current bootstrap bodies were exported",\n          len(actual_bootstrap) == len(expected_bootstrap) == 1572\n          and set(actual_bootstrap) == set(expected_bootstrap)\n          and target["expected_omissions"] == []\n          and export["omitted_regular_files"] == [])\n    for path, name in actual_bootstrap.items():\n        row = expected_bootstrap[path]\n        identity("actual original bootstrap body: " + path, files[name], row,\n                 ("bytes", "sha256", "git_blob_sha1"))\n        check("actual original bootstrap mode: " + path, modes[name] == int(row["mode"][-3:], 8))\n';
  const newOmission = '    expected_bootstrap = {row["path"]: row for row in target["bootstrap_files"]}\n    actual_bootstrap = {name[len(prefix):]: name for name in files if name.startswith(prefix)}\n    omitted = target["expected_omissions"]\n    check("exact one deliberately omitted historical object",\n          len(omitted) == 1\n          and export["omitted_regular_files"] == [{"path": omitted[0]["export_path"], "reason": "not_the_new_object"}]\n          and omitted[0]["export_path"] not in files)\n    omitted_paths = {row["packet_path"] for row in omitted}\n    check("complete exported1773 bootstrap plus exact retained omission",\n          len(expected_bootstrap) == 1774 and len(actual_bootstrap) == 1773\n          and set(actual_bootstrap) == set(expected_bootstrap) - omitted_paths)\n    for path, name in actual_bootstrap.items():\n        row = expected_bootstrap[path]\n        identity("actual original bootstrap body: " + path, files[name], row,\n                 ("bytes", "sha256", "git_blob_sha1"))\n        check("actual original bootstrap mode: " + path, modes[name] == int(row["mode"][-3:], 8))\n    for row in omitted:\n        expected = expected_bootstrap[row["packet_path"]]\n        provider = row["original_provider"]\n        check("omitted object exact immutable original provider binding",\n              expected["git_blob_sha1"] == provider["git_blob"]\n              and expected["bytes"] == provider["bytes"]\n              and expected["sha256"] == provider["sha256"]\n              and int(expected["mode"][-3:], 8) == provider["original_mode"])\n';
  replace("exact inherited historical object omission",oldOmission,newOmission,1);
  replace("reported bootstrap and retained omission",
    '"original_bootstrap_files": 1572, "retained_omissions": [],',
    '"original_bootstrap_files": 1774, "retained_omissions": omitted,',1);
  const staging = '\ndef stage_original_selection(target, files, modes, rows, out):\n    """Preserve physically verified original bytes before any archive JSON semantics."""\n    prefix = target["native_prefix"]\n    requested = set(target["top_level_export_paths"])\n    requested.add(prefix + "evidence/run.json")\n    requested.update(("runtime-evidence/runtime_manifest.json",\n                      "runtime-evidence/export_receipt.json", "runtime-evidence/job_outcomes.json"))\n    for item in target["targets"]:\n        relative = item["module"].replace(".", "/")\n        label = item["module"].split(".")[-1]\n        requested.update((prefix + "lean/" + relative + ".lean",\n                          prefix + "lean/Audits/" + label + ".lean",\n                          prefix + "objects/" + relative + ".olean"))\n        requested.update(prefix + "evidence/" + label + "." + stage + ".log"\n                         for stage in ("compile", "official_replay", "imported_audit"))\n    observed = {name for name in files if name.startswith(prefix + "evidence/")\n                and ("/imports/" not in name or name.endswith("/imports/intake.json"))}\n    chosen = sorted((requested | observed) & set(files))\n    stage_root = out / "STAGED_ORIGINALS"\n    stage_root.mkdir(exist_ok=False)\n    inventory = {"schema": 1, "status": "PHYSICAL_ZIP_BYTES_ONLY",\n                 "semantic_acceptance": None, "members": rows}\n    (out / "ORIGINAL_MEMBER_INVENTORY.json").write_bytes(json_bytes(inventory))\n    record = {"schema": 1, "status": "STAGED_ORIGINAL_BYTES_NOT_SEMANTIC_ACCEPTANCE",\n              "semantic_checks_started_when_staged": False,\n              "requested_members": sorted(requested),\n              "missing_requested_members": sorted(requested - set(files)),\n              "staged": [], "original_member_inventory": digest(json_bytes(inventory))}\n    manifest_path = out / "STAGED_ORIGINALS.json"\n    manifest_path.write_bytes(json_bytes(record))\n    for index, name in enumerate(chosen):\n        safe_name(name)\n        body = files[name]\n        staged_path = "STAGED_ORIGINALS/member_%05d.bin" % index\n        destination = out / staged_path\n        with destination.open("xb") as stream:\n            stream.write(body)\n            stream.flush()\n            os.fsync(stream.fileno())\n        check("exact pre-semantic selected-byte readback: " + name,\n              read_regular(destination, len(body)) == body)\n        record["staged"].append({"path": name, "staged_path": staged_path,\n            **digest(body), "original_zip_mode": modes[name]})\n        manifest_path.write_bytes(json_bytes(record))\n    return record\n\n\ndef recover_staged_selection(out, bounds):\n    manifest_path = out / "STAGED_ORIGINALS.json"\n    if not manifest_path.exists():\n        return {}, None\n    raw = read_regular(manifest_path, bounds["metadata_bytes"])\n    record = decode_json(raw)\n    check("staged originals never claim semantic acceptance",\n          record["status"] == "STAGED_ORIGINAL_BYTES_NOT_SEMANTIC_ACCEPTANCE"\n          and record["semantic_checks_started_when_staged"] is False)\n    selected = {}\n    for index, row in enumerate(record["staged"]):\n        path = safe_name(row["path"])\n        expected_path = "STAGED_ORIGINALS/member_%05d.bin" % index\n        check("exact numbered staging path and distinct original member",\n              row["staged_path"] == expected_path and "selected_originals/" + path not in selected)\n        body = read_regular(out / expected_path, bounds["member_bytes"])\n        identity("retained pre-semantic original: " + path, body, row,\n                 ("bytes", "sha256", "git_blob_sha1", "crc32"))\n        selected["selected_originals/" + path] = body\n    inventory = read_regular(out / "ORIGINAL_MEMBER_INVENTORY.json", bounds["metadata_bytes"])\n    identity("retained complete physical member inventory", inventory, record["original_member_inventory"])\n    selected["STAGED_ORIGINALS.json"] = raw\n    selected["ORIGINAL_MEMBER_INVENTORY.json"] = inventory\n    return selected, record\n\n';
  replace("bounded pre-semantic preservation helper",'\ndef verify_archive(packet, cfg, target, outer_raw, out):\n',staging+'\ndef verify_archive(packet, cfg, target, outer_raw, out):\n',1);
  replace("stage all selected originals before archive JSON interpretation",
    '    check("the complete original export manifest is present", target["export_member"] in files)\n',
    '    stage_original_selection(target, files, modes, rows, out)\n    check("the complete original export manifest is present", target["export_member"] in files)\n',1);
  const oldSelection = '    selected_names = set(top_level)\n    selected_names.update(object_names)\n    for row in target["targets"]:\n        relative = row["module"].replace(".", "/")\n        label = row["module"].split(".")[-1]\n        selected_names.add(native_prefix + "lean/" + relative + ".lean")\n        selected_names.add(native_prefix + "lean/Audits/" + label + ".lean")\n    selected_names.update(name for name in files if name.startswith("runtime-evidence/"))\n    selected_names.update(name for name in files if name.startswith(native_prefix + "evidence/")\n                          and ("/imports/" not in name or name.endswith("/imports/intake.json")))\n    selected = {"selected_originals/" + name: files[name]\n                for name in sorted(selected_names) if name in files}\n';
  replace("return the exact earlier-staged selection",oldSelection,'    selected, staged = recover_staged_selection(out, bounds)\n',1);
  replace("record pre-semantic staging as DATA only",
    '"missing_original_log": absence, "first_observed_identity_source": "THIS_ORIGINAL_ARCHIVE",',
    '"missing_original_log": absence, "first_observed_identity_source": "THIS_ORIGINAL_ARCHIVE",\n        "pre_semantic_staging": staged,',1);
  replace("preserve staged members even if semantics fail",
    '            candidate = out / "ORIGINAL_INNER.zip"\n',
    '            try:\n                selected, staged = recover_staged_selection(out, cfg["bounds"])\n                report["pre_semantic_staging"] = staged\n            except Exception as preservation:\n                report["selected_preservation_error"] = {"type": type(preservation).__name__,\n                    "message": str(preservation) if isinstance(preservation, RuntimeError) else "Selected DATA staging readback failed; raw original archives remain retained."}\n            candidate = out / "ORIGINAL_INNER.zip"\n',1);
  replace("retain exact spent-log failure on pass or failure publication",
    '    for name in ("PROVIDER_RUN.json", "PROVIDER_JOB.json", "PROVIDER_ARTIFACT.json",\n',
    '    for name in ("ORIGINAL_LOG_ACQUISITION_FAILURE.json", "ORIGINAL_TOOL_ERROR.json"):\n        if name not in selected:\n            publisher.add_bytes(name, read_regular(packet / "authority" / name, 8388608))\n    for name in ("PROVIDER_RUN.json", "PROVIDER_JOB.json", "PROVIDER_ARTIFACT.json",\n',1);
  let inverse = source;
  for (const group of [...groups].reverse()) {
    for (const edit of [...group.edits].reverse()) {
      if (inverse.slice(edit.offset_after,edit.offset_after+group.after.length)!==group.after) throw new Error("inverse mismatch "+group.name);
      inverse = inverse.slice(0,edit.offset_after)+group.before+inverse.slice(edit.offset_after+group.after.length);
    }
    if (pins(inverse).sha256 !== group.whole_before.sha256) throw new Error("inverse digest "+group.name);
  }
  if (inverse !== original) throw new Error("whole source inverse mismatch");
  return {source, delta:{schema:1,baseline:{file:"prior/eight16/collect_original.py",...pins(original)},current:pins(source),groups,whole_inverse_exact:true,
    copied_omission_logic:"Exact logical pattern retained from genuinely reviewed ca0c Twenty/Nineteen collector; current 1774/1773 counts and provider record are explicitly adapted.",
    execution:{python_ast:0,collector:0,helper:0,Lean:0,checker:0,model:0,provider_original:0,refs:0}}};
}
