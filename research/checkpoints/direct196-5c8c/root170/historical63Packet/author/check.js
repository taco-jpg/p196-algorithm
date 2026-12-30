return async function verify(input, bodies, progress = async () => {}) {
  const H = new Function(input.hash_library.content)();
  const lexer = new Function(input.lexical_counterpart)();
  const results = [];
  const check = (ok, name, detail = null) => results.push({name, passed:!!ok, detail});
  const equal = (a,b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  function canonical(x) {
    if (Array.isArray(x)) return x.map(canonical);
    if (x && typeof x === "object") return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));
    return x;
  }
  const digest = (x,n) => typeof x === "string" && new RegExp("^[0-9a-f]{"+n+"}$").test(x);
  const safe = x => typeof x === "string" && !!x && !x.startsWith("/") &&
    !x.split("/").some(p=>p===""||p==="."||p==="..");
  const contentPin = (p,git=true,empty=false) => p && Number.isSafeInteger(p.bytes) &&
    (empty?p.bytes>=0:p.bytes>0) && digest(p.sha256,64) && (!git||digest(p.git_blob,40)) &&
    (p.bytes !== 0 || (p.sha256 === "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" && (!p.git_blob || p.git_blob === "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391")));
  const counter = xs => Object.fromEntries([...new Set(xs)].sort().map(k=>[k,xs.filter(x=>x===k).length]));
  function fingerprintScan(x) {
    if(Array.isArray(x)){const r=x.map(fingerprintScan);return{count:r.reduce((s,a)=>s+a.count,0),valid:r.every(a=>a.valid)};}
    if(!x||typeof x!=="object")return{count:0,valid:true};
    const found=Object.hasOwn(x,"bytes")&&Object.hasOwn(x,"sha256");
    const own=found?contentPin(x,Object.hasOwn(x,"git_blob"),true):true;
    const r=Object.values(x).map(fingerprintScan);
    return{count:(found?1:0)+r.reduce((s,a)=>s+a.count,0),valid:own&&r.every(a=>a.valid)};
  }
  function metadata(v,p) {
    const errors=[];const need=(ok,msg)=>{if(!ok)errors.push(msg);};
    need(v.schema===p.schema,"schema");
    const scan=fingerprintScan(v);
    need(scan.valid&&scan.count===p.reference_fingerprints,"fingerprints");
    if(p.kind==="native") {
      ["status","branch","inspected_head","limits","execution_order"].forEach(k=>need(equal(v[k],p[k]),k));
      need(v.repository==="taco-jpg/p196-algorithm","repository");
      need(v.subjects.length===p.subject_count,"subject count");
      need(v.providers.length===v.provider_count&&v.provider_count===p.provider_count,"provider count");
      need(v.providers.reduce((n,x)=>n+x.object.bytes,0)===v.provider_raw_bytes&&v.provider_raw_bytes===p.provider_raw_bytes,"provider size");
      need(equal(counter(v.subjects.map(s=>s.entry_status??s.status)),p.subject_status_counts),"subject statuses");
      need(equal(counter(v.providers.map(s=>s.provider.kind)),p.provider_kind_counts),"provider partition");
      const sm=v.subjects.map(s=>s.module),pm=v.providers.map(s=>s.module);
      need(new Set(sm).size===sm.length&&new Set(pm).size===pm.length&&!sm.some(x=>pm.includes(x)),"disjoint unique modules");
      const seen=new Set(pm);
      for(const s of v.subjects) {
        need(/^P196(?:\.[A-Za-z0-9_]+)+$/.test(s.module)&&contentPin(s.source),"subject identity");
        need(s.relative_source===s.module.replaceAll(".","/")+".lean","subject path");
        need(Array.isArray(s.audits)&&s.audits.length>0&&s.audits.every(a=>typeof a==="string"&&a),"subject endpoints");
        need(s.imports.every(im=>!im.startsWith("P196.")||seen.has(im)),"subject order");
        seen.add(s.module);
      }
      for(const s of v.providers) {
        need(/^P196(?:\.[A-Za-z0-9_]+)+$/.test(s.module)&&contentPin(s.source)&&contentPin(s.object,false),"provider identity");
        need(s.destination===s.module.replaceAll(".","/")+".olean","provider destination");
        need(s.imports.every(im=>!im.startsWith("P196.")||pm.includes(im)),"provider imports");
        const q=s.provider;
        if(q.kind==="direct_authenticated_git_blob")
          need(contentPin(q.object_blob)&&q.object_blob.sha256===s.object.sha256&&q.object_blob.bytes===s.object.bytes&&(!s.object.git_blob||s.object.git_blob===q.object_blob.git_blob),"direct join");
        else if(q.kind==="original_partial_archive_member")
          need(contentPin(q.member_manifest,false)&&q.member_manifest.sha256===s.object.sha256&&q.member_manifest.bytes===s.object.bytes&&safe(q.member)&&safe(q.archive)&&q.member_manifest.archive_type==="regular","archive metadata");
        else if(q.kind==="retained_gzip_carriers"){
          let offset=0;
          need(contentPin(q.compressed)&&q.parts.length>0,"gzip");
          q.parts.forEach((r,i)=>{need(r.index===i&&r.offset===offset&&contentPin(r.part)&&contentPin(r.carrier),"gzip parts");offset+=r.part.bytes;});
          need(offset===q.compressed.bytes,"gzip length");
        } else if(q.kind==="retained_zlib_base64_chunks")
          need(contentPin(q.compressed,false)&&q.parts.length>0&&new Set(q.parts.map(r=>r.path)).size===q.parts.length&&q.parts.every(r=>contentPin(r)&&safe(r.path)),"zlib metadata");
        else need(false,"provider kind");
      }
      need(v.runtime.archive.sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"&&v.legacy_checkout_archive.transport_only===true,"runtime scope");
    } else if(p.kind==="preparation"){
      need(equal(Object.keys(v),p.fields),"preparation fields");
      for(const[k,x]of Object.entries(v))if(k!=="schema"){
        if(Array.isArray(x))need(x.length>0&&x.every(y=>contentPin(y,true,true))&&new Set(x.map(y=>y.git_blob)).size===x.length,"preparation references");
        else need(contentPin(x),"preparation pin");
      }
    } else if(p.kind==="source"){
      need(v.status===p.status&&v.logical_root===p.logical_root&&equal(v.counts,p.counts)&&equal(v.operations,p.operations)&&Object.values(v.operations).every(x=>x===0),"source scope");
      need(v.subjects.length===2&&v.subjects.reduce((n,s)=>n+s.ordered_audits.length,0)===13,"source endpoints");
      for(const s of v.subjects)need(contentPin(s.source)&&s.remote_readback===true&&s.status==="SOURCE_ONLY_UNINVOKED"&&s.relative_source==="source/"+s.module.replaceAll(".","/")+".lean"&&s.ordered_audits.length===s.qualified_audits.length&&s.ordered_audits.every((a,i)=>a==="#print axioms "+s.qualified_audits[i].split(".").pop()),"source subject");
    } else if(p.kind==="publication"){
      need(v.status==="EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION"&&v.source_dispositions==="NOT_ASSESSED"&&v.compiler_or_provider_invocations===0&&!v.original_batch_synthesized&&!v.automatic_retry&&v.git_ref_updates===0&&v.issue_or_comment_writes===0,"publication scope");
    } else need(false,"kind");
    return errors;
  }
  for(const group of [input.selected,input.originals]){
    for(const[k,x]of Object.entries(group))if(x.content!==undefined)check(equal(H.pin(x.content),x.pin),"whole embedded input "+k);
  }
  const data=JSON.parse(input.selected.bindings.content);
  check(data.observed_commit==="65521c1032c7b0bd1d9aafb038c76923264d5cab","exact observed run11 commit");
  const classified=JSON.parse(input.originals.classification.content).schema_lines.filter(x=>x.startsWith("research/checkpoints/494839")).map(x=>x.slice(0,x.indexOf(": manifest schema"))).sort();
  check(equal(classified,Object.keys(data.bindings).sort())&&classified.length===63,"all and only 63 original unsupported paths");
  check(Object.keys(data.profiles).length===25&&input.original_manifest_bodies.length===25,"25 distinct original manifest bodies");
  const T=input.tree_evidence;
  check(T.commit.sha===data.observed_commit&&T.commit.tree.sha===T.root.sha,"commit/root binding");
  check(T.root.tree.find(x=>x.path==="research").sha===T.research.sha,"root/research binding");
  check(T.research.tree.find(x=>x.path==="checkpoints").sha===T.checkpoints.sha,"research/checkpoints binding");
  const files=new Map();
  for(const subtree of T.subtrees){
    const name=subtree.path.split("/").pop();
    check(!subtree.value.truncated&&T.checkpoints.tree.find(x=>x.path===name).sha===subtree.value.sha,"complete original subtree "+name);
    for(const row of subtree.value.tree)if(row.type==="blob")files.set(subtree.path+"/"+row.path,row);
  }
  const values=new Map();let pinCount=0;
  for(let i=0;i<input.original_manifest_bodies.length;i++){
    const p=input.original_manifest_bodies[i],raw=bodies[p.git_blob];
    check(typeof raw==="string","materialized original "+p.git_blob);
    if(typeof raw!=="string")continue;
    const pin=H.pin(raw);
    check(equal(pin,{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}),"original body identity "+p.git_blob);
    const v=JSON.parse(raw);values.set(p.git_blob,v);
    const errors=metadata(v,data.profiles[p.git_blob]);
    check(errors.length===0,"typed metadata "+p.git_blob,errors);
    pinCount+=fingerprintScan(v).count;
    for(const path of p.paths){
      const r=files.get(path);
      check(r&&r.sha===p.git_blob&&r.size===p.bytes&&r.mode===data.bindings[path].mode&&data.bindings[path].git_blob===p.git_blob,"original path/mode/body "+path);
    }
    if((i+1)%5===0)await progress({original_manifest_bodies_checked:i+1,total:25});
  }
  check(pinCount===130952,"all 130952 historical identity fingerprints checked");
  const sourceValues=new Map();
  for(const p of input.retained_source_bodies){
    const raw=bodies[p.git_blob];
    check(typeof raw==="string"&&equal(H.pin(raw),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}),"retained source body "+p.git_blob);
    sourceValues.set(p.git_blob,raw);
    const loc=data.retained_sources[p.git_blob],r=files.get(loc.path);
    check(r&&r.sha===p.git_blob&&r.size===p.bytes&&r.mode===loc.mode,"selected retained source path "+p.git_blob);
  }
  check(sourceValues.size===69,"69 complete source bodies");
  let sourceJoins=0;
  for(const[id,v]of values)for(const s of v.subjects??[]){
    if(sourceValues.has(s.source.git_blob)){
      check(equal(lexer.imports(sourceValues.get(s.source.git_blob)),s.imports),"retained actual import join "+id+" "+s.module);
      sourceJoins++;
    }
  }
  const pub=values.get(data.bindings[data.publication.path].git_blob),ix=JSON.parse(input.originals.publication_index.content);
  check(pub.published_files.length===239&&pub.zip_only_files.length===882,"original publication 239/882 partition");
  const merged=[...pub.published_files,...pub.zip_only_files];
  check(new Set(merged.map(r=>r.path)).size===merged.length&&merged.every(r=>safe(r.path)),"publication paths disjoint and safe");
  const normalized=merged.filter(r=>r.path!=="FILE_INDEX.json").map(({published_git_blob,...r})=>r).sort((a,b)=>a.path.localeCompare(b.path));
  check(equal(normalized,ix.files.slice().sort((a,b)=>a.path.localeCompare(b.path))),"full original publication/index row equality");
  check(ix.file_count===1120&&ix.original_file_count===1112&&ix.original_uncompressed_bytes===49443300,"original file-index totals");
  const zipMembers=merged.filter(r=>r.zip_member);
  check(zipMembers.length===1112&&new Set(zipMembers.map(r=>r.zip_member.original_zip_name)).size===1112&&zipMembers.every(r=>safe(r.zip_member.original_zip_name)&&r.zip_member.declared_bytes===r.bytes&&r.zip_member.original_unix_mode===33188&&r.zip_member.compression===8)&&zipMembers.reduce((n,r)=>n+r.bytes,0)===49443300,"all original ZIP member descriptors; no archive-byte claim");
  for(const r of pub.published_files){
    const original=files.get(pub.evidence_root+"/"+r.path);
    check(original&&original.sha===r.git_blob&&original.mode===r.git_mode&&original.size===r.bytes&&r.published_git_blob===r.git_blob,"actual stored publication tree row "+r.path);
  }
  const native=values.get("3884508eb3e4b70688a31e14388d198f80dbebe1");
  const profile=data.profiles["3884508eb3e4b70688a31e14388d198f80dbebe1"];
  for(const[title,mutate]of [
    ["altered status",v=>v.status="ACCEPTED"],
    ["missing subject",v=>v.subjects.pop()],
    ["direct object mismatch",v=>v.providers.find(x=>x.provider.kind==="direct_authenticated_git_blob").provider.object_blob.sha256="0".repeat(64)],
    ["gzip gap",v=>v.providers.find(x=>x.provider.kind==="retained_gzip_carriers").provider.parts[0].offset=1],
    ["unresolved import",v=>v.subjects[0].imports.push("P196.Missing.Original")],
    ["provider path escape",v=>v.providers[0].destination="../escape.olean"]
  ]){
    const v=JSON.parse(JSON.stringify(native));mutate(v);
    check(metadata(v,profile).length>0,"negative metadata fixture: "+title);
  }
  for(const id of ["a15e35f4864c883a2515f71552a5d018a1810c6c","76f581452b90dbcea807c327e80dac723921b220"]){
    const v=JSON.parse(JSON.stringify(values.get(id)));
    const empty=v.historical_input_custody.find(x=>x.bytes===0);
    check(equal({bytes:empty.bytes,sha256:empty.sha256,git_blob:empty.git_blob},H.pin("")),"exact original empty custody pin "+id);
    empty.sha256="0".repeat(64);
    check(metadata(v,data.profiles[id]).length>0,"negative noncanonical empty reference "+id);
  }
  const helper=input.selected.helper.content,tests=input.selected.tests.content;
  check(helper.includes("import audit_native43_original_manifests as native43")&&helper.includes("native43.verify_metadata(value, pin_tuple(profile) + tuple(legacy))"),"existing Native43 metadata reuse");
  check(helper.includes("identity = native43.identity")&&helper.includes("import lean_source")&&helper.includes('lean_source.imports(raw.decode("utf-8")) == item["imports"]'),"existing identity and lexical APIs reused");
  check(helper.includes('if name not in RECOGNIZED:\n        return None')&&helper.includes('need(actual == value, "supplied manifest differs from exact retained bytes")'),"exact-path recognition and actual supplied-value identity");
  check(helper.includes('target.resolve() == target')&&helper.includes('not target.is_symlink()')&&helper.includes('info.st_mode & 0o111'),"regular-file alias/mode enforcement");
  check(helper.includes('len(names) == len(set(names))')&&helper.includes('not info.flag_bits & 1')&&helper.includes('stat.S_ISLNK(info.external_attr >> 16)')&&helper.includes('identity(raw) == pin_tuple(row)'),"ZIP duplicate/encryption/symlink/member identity checks");
  check(!/extractall|\.extract\(|subprocess|urllib|requests|Popen|os\.system|exec\(/.test(helper),"no acquisition, execution or extraction calls");
  check(helper.includes('"provider_payloads_rehashed":False')===false&&helper.includes("provider_payloads_rehashed=False")&&helper.includes('"compiler_acceptance_claimed": False')&&helper.includes('"proof_promotion": False'),"explicit limited custody and no acceptance promotion");
  check(helper.includes('"needs-schema-review"')&&helper.includes('result["error"] = str(error)'),"recognized failures remain blocking");
  check([...tests.matchAll(/    def test_\w+/g)].length===14,"14 meaningful Python regressions supplied, not executed");
  check(tests.includes("for name in sorted(audit.RECOGNIZED)")&&tests.includes('self.assertEqual(result["status"], "inspected-archive-metadata", result)'),"future positive tests require the entire actual 63-path corpus");
  check(tests.includes("test_missing_or_changed_retained_source_fails")&&tests.includes("test_alias_and_mode_changes_fail")&&tests.includes("test_publication_partition_and_index_must_match")&&tests.includes("test_zip_member_bytes_and_unsafe_metadata_fail_closed"),"missing/tampered/symlink/ZIP regression coverage");
  check(input.qualification.python_tests==="NOT_RUN"&&input.qualification.archive_member_hashing==="NOT_RUN"&&input.qualification.native_invocations===0,"execution boundary retained");
  const failed=results.filter(x=>!x.passed);
  return {schema:"p196-native494839-author-check-result-v1",status:failed.length?"FAIL_SOURCE_METADATA":"PASS_SOURCE_METADATA_PYTHON_PENDING",checks:results.length,passed:results.length-failed.length,failed:failed.length,failures:failed,results,totals:{manifest_paths:63,unique_manifest_bodies:25,retained_source_bodies:69,actual_source_import_joins:sourceJoins,historical_identity_fingerprints:pinCount,published_tree_rows:239,declared_original_zip_members:1112},not_run:["Python syntax/import/tests","filesystem auditor execution","original ZIP member hashing","Lean/native/provider execution"],qualification:"JavaScript checks verified actual original text bytes, metadata and source imports. They do not replace the required Python/retained-ZIP/whole-gate execution."};
};