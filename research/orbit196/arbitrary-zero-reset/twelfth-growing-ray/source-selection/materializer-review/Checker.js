function checkA0Exact39MaterializerSource(I,U){
  const checks=[];
  function require(v,label){if(!v)throw Error(label);checks.push({name:label,pass:true});}
  function same(a,b,label){require(U.equalLosslessValues(a,b),label);}
  function pin(r){const g=r.computed_git_blob||r.git_blob||r.git_blob_identity;if(r.computed_git_blob&&r.git_blob&&r.computed_git_blob!==r.git_blob)throw Error("Conflicting fixed record aliases");if(!Number.isSafeInteger(r.bytes)||r.bytes<0||!/^[0-9a-f]{40}$/.test(g)||!/^[0-9a-f]{64}$/.test(r.sha256))throw Error("Invalid fixed byte record");return{bytes:r.bytes,computed_git_blob:g,sha256:r.sha256};}
  function body(w,label){require(w&&typeof w.body==="string",label+" full body");U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),pin(w.record),label);checks.push({name:label+" exact complete identity",pass:true});return w.body;}
  function json(w,label){return JSON.parse(body(w,label));}
  function has(code,token,label){require(code.includes(token),label);}
  function before(code,first,last,label){require(code.indexOf(first)>=0&&code.indexOf(last)>code.indexOf(first),label);}
  function safe(name){return typeof name==="string"&&name.length>0&&!name.startsWith("/")&&!name.includes("\\")&&!name.includes("\0")&&name.split("/").every(p=>p&&p!=="."&&p!=="..");}
  const H=body(I.source,"Root DATA materializer"),S=json(I.spec,"Fixed DATA spec"),A=json(I.api,"Reviewed A0 native API"),X=json(I.selected38_index,"Previously saved exact38 publication"),R=json(I.ray_transport,"Previously saved complete ray transport");
  require(pin(I.source.record).computed_git_blob==="4528be60d6555cf03316c17a4a8407a9e44404aa"&&pin(I.spec.record).computed_git_blob==="507822e9205f849e1109403f23163b3f1fe8907f","Exact candidate source and fixed spec");
  const specLiteral=/^SPEC = (\{[\s\S]*?\})\n/m.exec(H);require(specLiteral!==null,"Literal complete fixed spec constant");same(pin(JSON.parse(specLiteral[1])),pin(I.spec.record),"Source pins complete selected spec");
  same(pin(S.accepted_component_api),pin(I.api.record),"Fixed API identity");same(pin(S.selected38_index),pin(I.selected38_index.record),"Fixed exact38 publication identity");
  require(S.schema==="p196-root179-a0-exact39-materializer-source-spec-v1"&&S.status==="SOURCE_ONLY_DATA_MATERIALIZER_NO_CURRENT_EXECUTION","Exact source-only DATA schema");
  require(S.current_execution===null&&S.current_destination===null&&S.current_original_intake===null,"No invented current execution, destination or intake");
  require(S.archive_rows.length===114&&new Set(S.archive_rows.map(r=>r.archive_member)).size===114&&new Set(S.archive_rows.map(r=>r.output_member)).size===114,"114 distinct archive-to-output rows");
  require(Object.keys(S.exact_output_files).length===116,"Complete116 output map");
  require(X.selection.modules===38&&X.selection.files===114&&X.selection.payload_bytes===36750336,"Previously selected38 scope retained");
  require(S.accepted38_archive.bytes===X.custody.carrier_bytes&&S.accepted38_archive.sha256===X.custody.carrier_sha256&&S.accepted38_archive.regular_members===X.custody.carrier_members,"Selected carrier whole size/SHA/member authority");
  require(S.accepted38_archive.selected_payload_bytes===X.selection.payload_bytes,"Selected carrier payload byte count");
  require(S.limits.archive_bytes===11815226&&S.accepted38_archive.bytes===11815226&&S.limits.member_count===121&&S.accepted38_archive.regular_members===121,"Exact11,815,226-byte121-member carrier bound");
  require(S.limits.total_uncompressed_bytes===67108864&&S.limits.max_member_bytes===16777216&&S.limits.ray_transport_bytes===1048576,"Finite64MiB aggregate,16MiB member,1MiB ray transport bounds");
  const oldRows=new Map(X.selection.records.map(r=>[r.destination,r]));
  require(oldRows.size===114,"Original selected record keys unique");
  let total=0;const modules=new Set(),counts={lean:0,olean:0,ilean:0};
  for(const row of S.archive_rows){
    require(safe(row.archive_member)&&safe(row.output_member),"Canonical selected paths "+row.archive_member);
    const old=oldRows.get(row.archive_member);require(old!==undefined,"Selected archive member is original "+row.archive_member);
    same(pin(row.record),pin(old),"Exact original byte mapping "+row.archive_member);
    same(pin(row.record),pin(S.exact_output_files[row.output_member]),"Exact installed byte mapping "+row.output_member);
    const ext=old.extension;require(["lean","olean","ilean"].includes(ext),"Known existing selected file kind "+row.archive_member);
    const stem=old.module.replace(/\./g,"/");
    require(row.archive_member===(ext==="lean"?"sources/":"objects/")+stem+"."+ext&&row.output_member===(ext==="ilean"?"sidecars/":"context/")+stem+"."+ext,"Source/object/sidecar namespace mapping "+row.archive_member);
    require(row.record.bytes>0&&row.record.bytes<=S.limits.max_member_bytes,"Selected member finite size "+row.archive_member);
    total+=row.record.bytes;modules.add(old.module);counts[ext]++;
  }
  same(counts,{lean:38,olean:38,ilean:38},"Exact38 source/object/sidecar triples");
  require(modules.size===38&&total===36750336&&total===S.accepted38_archive.selected_payload_bytes&&total<S.limits.total_uncompressed_bytes,"Exact selected payload total and aggregate capacity");
  const expectedMap={};
  for(const[path,r]of Object.entries(A.accepted_context))expectedMap["context/"+path]=pin(r);
  for(const[path,r]of Object.entries(A.accepted_sidecars))expectedMap["sidecars/"+path]=pin(r);
  same(S.exact_output_files,expectedMap,"Full116 DATA output exactly equals approved A0 context and sidecar API");
  require(Object.keys(A.accepted_context).length===78&&Object.keys(A.accepted_sidecars).length===38,"Exact78 context files and38 sidecars");
  require(Object.keys(S.exact_output_files).filter(x=>x.startsWith("context/")&&x.endsWith(".lean")).length===39&&Object.keys(S.exact_output_files).filter(x=>x.startsWith("context/")&&x.endsWith(".olean")).length===39,"Exact39 accepted source/object pairs");
  require(Object.keys(S.exact_output_files).every(safe)&&Object.keys(S.exact_output_files).every(p=>!p.startsWith("context/")||!p.endsWith(".ilean")),"Safe destinations and no sidecar in native context");
  const outputNames=Object.keys(S.exact_output_files);
  require(outputNames.every(p=>!outputNames.some(q=>q!==p&&q.startsWith(p+"/"))),"No destination file shadows another destination directory");
  require(A.direct_input_count===117&&A.direct_input_paths.length===117,"Later native interface requires117 direct inputs");
  same(A.direct_input_paths.filter(p=>!Object.hasOwn(S.exact_output_files,p)),["authority/host-input-validation.json"],"Only later host-validation file is absent");
  require(S.claims.selected38_payload_files===114&&S.claims.ray_source_object_files===2&&S.claims.total_materialized_files===116&&S.claims.host_validation_added_by_host===1&&S.claims.native_component_total_direct_inputs===117,"Honest116 versus117 counts");
  same(pin(S.ray.transport_record),pin(I.ray_transport.record),"Fixed complete ray transport bytes");
  require(R.schema===S.ray.transport_schema&&R.lossless_transport_complete===true&&R.new_mathematical_credit===0,"Saved ray transport is complete existing data only");
  same(pin(R.record),pin(S.ray.object_record),"Ray object authority identity");
  require(S.ray.source_record.computed_git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&S.ray.object_record.computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f","Exact existing generic ray source/object");
  require(S.ray.raw_body_bytes===602216&&S.ray.object_record.bytes===602216&&I.ray_transport.record.bytes===805702&&I.ray_transport.record.bytes<=S.limits.ray_transport_bytes,"Exact existing ray byte bounds");
  require(typeof R.base64==="string"&&R.base64.length===4*Math.ceil(S.ray.object_record.bytes/3)&&/^[A-Za-z0-9+/]*={0,2}$/.test(R.base64),"Saved binary transport has bounded base64 form; binary not decoded");
  same(pin(S.exact_output_files[S.ray.source_output]),pin(S.ray.source_record),"Exact ray source output mapping");
  same(pin(S.exact_output_files[S.ray.object_output]),pin(S.ray.object_record),"Exact ray object output mapping");
  require(!S.archive_rows.some(r=>r.output_member===S.ray.source_output||r.output_member===S.ray.object_output),"Two ray files do not overwrite selected38 outputs");
  has(H,'raw.decode("utf-8", errors="strict")',"Strict UTF8 JSON input");
  has(H,"object_pairs_hook=no_duplicates","Duplicate JSON keys rejected recursively");
  has(H,'require(key not in value, "Duplicate JSON key")',"Exact duplicate-key guard");
  before(H,'exact(spec_raw, SPEC, "fixed materializer spec")',"s = parse(spec_raw)","Whole spec authenticated before parsing");
  before(H,'exact(ray_transport, s["ray"]["transport_record"]',"ray = parse(ray_transport)","Whole ray transport authenticated before parsing");
  for(const token of ['p.is_absolute() and p.resolve(strict=True) == p','stat.S_ISREG(s.st_mode) and s.st_nlink == 1','os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)','before = os.fstat(fd)','before.st_size <= maximum','maximum + 1 - count','require(count <= maximum','after = os.fstat(fd)','("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")','count == before.st_size'])has(H,token,"Bounded stable input source guard "+token);
  for(const token of ['"\\\\" not in name and "\\0" not in name','not p.is_absolute() and str(p) == name','all(x not in ("", ".", "..") for x in p.parts)','not p.exists() and not p.is_symlink()','p.parent.resolve(strict=True) == p.parent','output != receipt_path and output not in receipt_path.parents'])has(H,token,"Literal path boundary "+token);
  before(H,'archive_record["sha256"] == expected_archive["sha256"]','with zipfile.ZipFile(io.BytesIO(archive)',"Whole carrier authenticated before ZIP parsing");
  for(const token of ['len(infos) == s["limits"]["member_count"] == 121','len({i.filename for i in infos}) == 121','safe_member(info.filename)','not info.is_dir() and kind in (0, stat.S_IFREG)','not (info.flag_bits & 1)','info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)','0 <= info.file_size <= s["limits"]["max_member_bytes"]','total <= s["limits"]["total_uncompressed_bytes"]','with z.open(info, "r") as stream:','raw = stream.read(info.file_size + 1)','require(len(raw) == info.file_size','inventory[info.filename] = record'])has(H,token,"Complete bounded ZIP member read "+token);
  require(!/\.extract(?:all)?\(/.test(H),"No ZIP extraction API bypasses selected path mapping");
  has(H,'exact(raw, row["record"], info.filename)',"Every selected body gets independent full identity verification");
  has(H,'sum(len(v) for v in installed_raw.values()) == expected_archive["selected_payload_bytes"]',"Exact114 selected payload sum checked");
  for(const token of ['ray["base64"].encode("ascii", errors="strict")','base64.b64decode(encoded, validate=True)','base64.b64encode(ray_raw) == encoded','exact(ray_raw, s["ray"]["object_record"]','exact(ray_source, s["ray"]["source_record"]'])has(H,token,"Strict future ray binary decoding and whole identity "+token);
  before(H,'require(set(installed_raw) == set(s["exact_output_files"])',"output.mkdir(mode=0o755)","Complete output membership checked before output creation");
  before(H,'exact(raw, s["exact_output_files"][name], "complete prepared " + name)',"output.mkdir(mode=0o755)","Every prepared body authenticated before any output write");
  for(const token of ['os.O_WRONLY | os.O_CREAT | os.O_EXCL','getattr(os, "O_NOFOLLOW", 0)','fd = os.open(path, flags, 0o444)','offset < len(raw)','require(n > 0','os.fsync(fd)','stable_bytes(path, len(raw)) == raw'])has(H,token,"Exclusive write and exact readback "+token);
  before(H,'write_new(output / safe_member(name), raw)','for p in sorted(output.rglob("*")):',"Whole installed tree scanned after writes");
  has(H,'require(not p.is_symlink(), "Installed symlink")',"Final tree rejects symlink entries");
  has(H,'raw = stable_bytes(p, s["exact_output_files"][relative]["bytes"])',"Final file read bounded by exact map");
  has(H,'require(actual == s["exact_output_files"]',"Final complete116 map equality");
  before(H,'require(actual == s["exact_output_files"]','receipt = {',"Receipt created only after exact final map");
  before(H,'receipt = {','write_new(receipt_path, receipt_raw)',"Receipt is a final separate exclusive write");
  for(const token of ['"installed_file_count": 116','"accepted_source_object_pairs": 39','"sidecars_outside_native_context": 38','"whole_file_readback": True','"runtime_authentication": False','"host_input_validation_created": False','"native_component_ready": False','"native_calls": 0','"provider_requests": 0','"new_lean_acceptance": False'])has(H,token,"Honest DATA receipt field "+token);
  require(S.claims.native_calls===0&&S.claims.provider_requests===0&&S.claims.runtime_authentication===false&&S.claims.host_input_validation===false,"Fixed DATA-only claim limits");
  require(!/(?:^|\n)\s*(?:from|import)\s+(?:subprocess|requests|socket|urllib|httpx)\b|(?:^|[^\w])(?:subprocess|requests|socket|urllib|httpx)\s*\.|os\.(?:system|popen)\s*\(|\b(?:exec|eval|compile)\s*\(/m.test(H),"No native, network or dynamic execution call in helper");
  require(X.provenance.r95_compatibility==="UNVERIFIED","Historical runtime compatibility remains explicitly unresolved");
  require(A.current_transport===null&&A.current_execution===null&&A.current_native_admission===null,"A0 actual transport and native admission remain unbound");
  return{schema:"p196-a0-exact39-materializer-independent-source-checks-v1",status:"PASS_SOURCE_REVIEW_NO_CONCRETE_FIXED_INPUT_BLOCKER",selected:{source:I.source.record,spec:I.spec.record,api:I.api.record},counts:{selected_archive_rows:114,selected_modules:38,context_files:78,sidecar_files:38,total_data_files:116,later_host_validation_files:1,native_direct_inputs:117,archive_members:121,archive_bytes:11815226,selected_payload_bytes:36750336,ray_object_bytes:602216},checks,source_review_limits:{python_ast_executed:false,materializer_executed:false,selected_archive_body_acquired:false,zip_crc_exercised:false,ray_binary_decoded:false,filesystem_safety_exercised:false,runtime_compatibility_proved:false,host_validation_created:false,native_acceptance_claimed:false},qualification:"Fixed-source/dataflow review only. ZIP reads use the standard ZipExtFile stream with full-member consumption; no live CRC or filesystem run is claimed. Exact byte pins and final-map checks precede the DATA receipt. Root must provide an owned fresh destination, authenticate the runtime and create the genuine117th host-validation file before native readiness.",check_count:checks.length};
}
