function reviewFourteenThird(I) {
  const checks=[];
  const obj=k=>JSON.parse(I.files[k].text);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const same=(a,b)=>eq(canon(a),canon(b));
  const chk=(id,pass,details)=>{checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});if(I.observe)I.observe(checks);};
  const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob_sha1:x.git_blob_sha1??x.git_blob??x.blob??x.sha});
  const pEq=(a,b)=>same(pin(a),pin(b));
  const filePin=k=>I.fingerprint(I.files[k].text);
  for(const [k,v] of Object.entries(I.files))chk("whole-input/"+k,pEq(I.fingerprint(v.text),v.pin));
  function patchText(body,groups,reverse){
    let t=body;
    for(const g of reverse?[...groups].reverse():groups){
      const before=reverse?g.after:g.before,after=reverse?g.before:g.after;
      const n=t.split(before).length-1;
      if(!before||n!==1)throw Error("nonunique executable preimage "+g.label+" "+n);
      t=t.replace(before,after);
    }
    return t;
  }
  function patchJSON(body,operations,reverse){
    let root=JSON.parse(body);
    for(const original of reverse?[...operations].reverse():operations){
      const o=reverse?{...original,op:original.op==="add"?"remove":original.op==="remove"?"add":original.op,before:original.after,after:original.before}:original;
      if(!o.path.length)throw Error("root replacement is forbidden");
      let parent=root;for(const key of o.path.slice(0,-1))parent=parent[key];
      const key=o.path.at(-1);
      if(o.op==="add"){
        if(Array.isArray(parent))parent.splice(key,0,JSON.parse(JSON.stringify(o.after)));
        else{
          if(Object.hasOwn(parent,key))throw Error("existing added property");
          const es=Object.entries(parent);
          es.splice(o.insert_at,0,[key,JSON.parse(JSON.stringify(o.after))]);
          for(const k of Object.keys(parent))delete parent[k];
          Object.assign(parent,Object.fromEntries(es));
        }
      }else{
        if(!same(parent[key],o.before))throw Error("metadata preimage "+o.path.join("/"));
        if(o.op==="remove"){if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
        else if(o.op==="replace")parent[key]=JSON.parse(JSON.stringify(o.after));
        else throw Error("unexpected metadata operation "+o.op);
      }
    }
    return JSON.stringify(root,null,2)+"\n";
  }
  function pyJSON(s,name){
    const line=s.split("\n").find(x=>x.startsWith(name+" = "));
    if(!line)throw Error("missing declaration "+name);
    const v=line.slice((name+" = ").length);
    return v.startsWith("json.loads(")?JSON.parse(JSON.parse(v.slice(11,-1))):JSON.parse(v);
  }
  function functionBody(s,name,indent=""){
    const marker=indent+"def "+name+"(";
    const start=s.indexOf(marker);if(start<0)throw Error("missing function "+name);
    const rest=s.slice(start+marker.length);
    const re=indent?new RegExp("^"+indent+"def ","m"):/^(?:def |class )/m;
    const next=re.exec(rest);
    return s.slice(start,next?start+marker.length+next.index:s.length);
  }
  const R=I.files.runner.text,OR=I.files.oldRunner.text,W=I.files.workflow.text,OW=I.files.oldWorkflow.text;
  const D=obj("delta"),M=obj("manifest"),O=obj("oldManifest"),IDs=obj("identities"),OIDs=obj("oldIds"),C=obj("closure"),T=obj("template"),IN=obj("installation");
  chk("exact-runner-25-groups",D.runner.group_count===25&&D.runner.groups.length===25&&patchText(OR,D.runner.groups,false)===R&&patchText(R,D.runner.groups,true)===OR);
  chk("exact-workflow-10-groups",D.workflow.group_count===10&&D.workflow.groups.length===10&&patchText(OW,D.workflow.groups,false)===W&&patchText(W,D.workflow.groups,true)===OW);
  chk("delta-complete-current-pins",Object.keys(D.current).every(k=>pEq(D.current[k],filePin(k))));
  const oldNames={template:"oldTemplate",manifest:"oldManifest",identities:"oldIds",closure:"oldClosure",installation:"oldInstallation"};
  for(const [k,old] of Object.entries(oldNames)){
    const d=D.metadata_maps[k];
    chk("metadata-whole-forward-inverse/"+k,d.operation_count===d.operations.length&&d.property_order_operations===0&&d.root_value_replacements===0&&
      d.operations.every(o=>o.path.length&&["add","remove","replace"].includes(o.op))&&
      patchJSON(I.files[old].text,d.operations,false)===I.files[k].text&&
      patchJSON(I.files[k].text,d.operations,true)===I.files[old].text,
      {operations:d.operations.length});
  }
  chk("metadata-521-zero-orders",Object.values(D.metadata_maps).reduce((n,x)=>n+x.operations.length,0)===521&&Object.values(D.metadata_maps).every(x=>x.property_order_operations===0));
  const approvedLabels=["description","packet","physical_custody","physical_custody_git","selected_providers","target","historical_count","selected_count","carrier_count","transport_totals","result_schema","restoration_count","final_gate_count","passed_status","executing_workflow","activation_status","activation_provider_count","identity_alias","zlib_import","fixed_ten_json_routes","fixed_historical_decoder","fixed_json_encoding","exact_ten_json_selection","fixed_json_raw_and_route_guard","fixed_json_decode_branch"];
  chk("exact-executable-edit-boundary",eq(D.runner.groups.map(x=>x.label),approvedLabels));
  const targetList=pyJSON(R,"TARGETS"), target=targetList[0], selected=pyJSON(R,"SELECTED_PROVIDERS"), fixed=pyJSON(R,"FIXED_HISTORICAL_JSON_OBJECTS"),F=obj("fixedJsonMap");
  chk("one-complete-current-target",targetList.length===1&&same(target,I.target)&&target.module===I.spec.module&&target.enabled===false&&target.activation_authority==="NONE_DISABLED_DESCRIPTOR_ONLY");
  chk("fixed-map-exact-python-json-value",same(fixed,F.modules)&&Object.keys(fixed).length===10);
  const commands=s=>s.split("\n").filter(x=>/^#(?:check |print axioms )/.test(x));
  const imports=s=>s.split("\n").filter(x=>/^import /.test(x)).map(x=>x.slice(7).trim());
  chk("source-exact-two-imports-and-eight-outputs",eq(imports(I.files.source.text),target.source_imports)&&eq(commands(I.files.source.text),target.source_commands)&&target.source_commands.length===8);
  chk("full-audit-exact-import-and-eight-outputs",eq(imports(I.files.audit.text),[target.module])&&eq(commands(I.files.audit.text),target.audit_commands)&&target.audit_commands.length===8);
  const queries=xs=>xs.map(x=>x.startsWith("#check ")?["check",x.slice(7)]:["axioms",x.slice(14)]);
  chk("query-event-order",same(queries(target.source_commands),target.source_queries)&&same(queries(target.audit_commands),target.audit_queries));
  chk("four-source-four-literal-two-predicate-inventory",
    [...I.files.source.text.matchAll(/^theorem /gm)].length===4&&[...I.files.audit.text.matchAll(/^theorem /gm)].length===4&&
    [...I.files.source.text.matchAll(/^def /gm)].length===2&&target.literal_declarations===4&&target.public_theorem_declarations===4&&target.predicate_declarations===2);
  chk("source-and-audit-all-three-pins",same(target.source_pin,[filePin("source").bytes,filePin("source").sha256])&&target.source_git_sha1===filePin("source").git_blob_sha1&&same(target.audit_pin,[filePin("audit").bytes,filePin("audit").sha256])&&target.audit_git_sha1===filePin("audit").git_blob_sha1);
  const SP=obj("sourcePeer");
  chk("source-genuine-peer-exact-candidate",pEq(SP.source,filePin("source"))&&pEq(SP.full_literal_audit,filePin("audit"))&&target.source_review_blob===filePin("sourcePeer").git_blob_sha1&&SP.reviewer!=="/root/uniform_gluing");
  chk("source-peer-current-status-qualified",SP.status==="PASS_CURRENT_SOURCE_AND_COMPLETE_LITERAL_REVIEW_NATIVE_PENDING"&&SP.current_comparisons===119&&SP.current_assessments===18);
  chk("target-three-required-gates",eq(target.required_leaf_stage_order,["compile","default_replay","full_literal_audit"])&&target.required_leaf_stage_count===3&&same(T.required_leaf_actions,target.required_leaf_stage_order));
  const protectedFunctions=["parse_queries","safe_member","git_blob_sha1","module_path","unique_json","exact_write","emit_leaf_failure_excerpt","emit_public_admitted_evidence"];
  for(const name of protectedFunctions)chk("unchanged-function/"+name,functionBody(R,name)===functionBody(OR,name));
  for(const name of ["download","native_environment","stage","fetch_source","original_gate5_archive","selected_archive","original_archive_object","execute"])
    chk("unchanged-native-or-transport-method/"+name,functionBody(R,name,"    ")===functionBody(OR,name,"    "));
  const ownerOld=functionBody(OR,"validate_owner_authorization").replace(I.oldWorkflowPath,I.spec.workflow);
  chk("owner-authority-exact-path-only",functionBody(R,"validate_owner_authorization")===ownerOld);
  chk("fixed-shared-concurrency-read-only",W.includes("group: p196-owner-native-verification-v1\n  cancel-in-progress: false")&&W.includes("  actions: read\n  contents: read")&&W.includes("P196_AUTHORITY_TOKEN: "+"$"+"{{ secrets.GITHUB_TOKEN }}")&&W.includes("B3410_ACTIONS_TOKEN: "+"$"+"{{ secrets.GITHUB_TOKEN }}"));
  chk("unchanged-runtime-and-resource-block",R.slice(R.indexOf("LIMITS ="),R.indexOf("class VerificationError"))===OR.slice(OR.indexOf("LIMITS ="),OR.indexOf("class VerificationError"))&&same(T.limits,obj("oldTemplate").limits)&&T.runner_budget_seconds===750);
  chk("unchanged-standard-pin",T.standard_pins_sha256===filePin("standard").sha256&&T.standard_pins_sha256===obj("oldTemplate").standard_pins_sha256);
  chk("all-161-donor-provider-records-literal",O.objects.length===161&&eq(M.objects.slice(0,161),O.objects));
  chk("all-224-donor-identities-literal",OIDs.objects.length===224&&eq(IDs.objects.slice(0,224),OIDs.objects));
  chk("all-old-import-edges-literal",Object.keys(O.accepted_imports).length===161&&Object.entries(O.accepted_imports).every(([n,deps])=>eq(M.accepted_imports[n],deps)));
  chk("five-archive-specs-literal",eq(M.archives,O.archives)&&Object.keys(M.archives).length===5);
  const names=M.objects.map(x=>x.module),imap=Object.fromEntries(IDs.objects.map(x=>[x.module,x])),omap=Object.fromEntries(M.objects.map(x=>[x.module,x]));
  chk("186-selected-249-identity-187-node-exact-count",names.length===186&&new Set(names).size===186&&IDs.objects.length===249&&new Set(IDs.objects.map(x=>x.module)).size===249&&same(new Set(names).size,186)&&eq(selected,names));
  chk("accepted-pool-target-disjoint",!names.includes(target.module)&&names.every(n=>Object.hasOwn(imap,n)));
  const deps=M.accepted_imports;
  const visiting=new Set(),seen=new Set(),top=[];
  function visit(n){if(n==="Std")return;if(visiting.has(n))throw Error("cycle "+n);if(seen.has(n))return;visiting.add(n);const list=n===target.module?target.source_imports:deps[n];if(!Array.isArray(list))throw Error("missing graph "+n);if(new Set(list).size!==list.length)throw Error("duplicate import "+n);for(const d of list)visit(d);visiting.delete(n);seen.add(n);top.push(n);}
  visit(target.module);
  chk("minimal-complete-acyclic-import-cone",seen.size===187&&names.every(n=>seen.has(n))&&Object.keys(deps).length===186);
  chk("closure-graph-and-topological-order",same(C.graph,{...deps,[target.module]:target.source_imports})&&eq(C.direct_imports,target.source_imports)&&C.target===target.module&&C.topological_order.length===186&&new Set(C.topological_order).size===186&&C.topological_order.every(n=>names.includes(n)&&deps[n].every(d=>d==="Std"||C.topological_order.indexOf(d)<C.topological_order.indexOf(n)))&&eq(C.external,["Std"]));
  chk("exact-39-parts-158-members-108575408-bytes",M.objects.reduce((a,x)=>a+x.parts.length,0)===39&&M.objects.filter(x=>x.encoding==="archive-member").length===158&&names.reduce((a,n)=>a+imap[n].bytes,0)===108575408);
  chk("counts-agree-in-four-places",same(C.counts,I.spec.provider_counts)&&same(T.expected_provider_counts,I.spec.provider_counts)&&same(IN.expected_provider_counts,I.spec.provider_counts)&&same(M.selected_provider_counts,I.spec.provider_counts));
  const A=obj("historicalAdditions"),H=obj("historicalManifest"),HM=Object.fromEntries(H.rows.map(x=>[x.module,x]));
  chk("only-exact-25-added-records",eq(names.slice(161),[obj("addon").module,...A.rows.map(x=>x.module)])&&A.rows.length===24&&new Set(A.rows.map(x=>x.module)).size===24);
  const dirs=obj("historicalDirectory"),threeDirs=obj("threeTwoDirectory");
  const dirMap=Object.fromEntries([...dirs,...threeDirs].map(x=>[x.path,x]));
  const aliasJoins=[];
  for(const row of A.rows){
    const n=row.module,current=omap[n],id=imap[n];
    chk("added-current-binding/"+n,pEq(id,row.raw_object)&&pEq(current.expected_object,row.raw_object)&&pEq(current.original_source,row.raw_source)&&eq(current.parts,row.parts)&&current.encoding===row.encoding&&eq(deps[n],row.imports)&&same(current.admission.original_authority,row.original_authority)&&id.permissions===420&&id.binding_match===true&&id.symlink===false&&id.original_native_permissions===null);
    if(n!=="P196.Actual196ThreeTwoObstruction"){
      const h=HM[n];
      chk("original-accepted-record/"+n,!!h&&pEq(h.raw_source,row.raw_source)&&pEq(h.raw_object,row.raw_object)&&eq(h.imports,row.imports)&&same(h.original_authority,row.original_authority)&&(h.object_transport.codec===row.encoding||(h.object_transport.codec==="concat-base64-gzip"&&row.encoding==="base64-gzip"&&h.object_transport.physical.length===1))&&h.object_transport.physical.length===row.parts.length&&h.object_transport.physical.every((p,i)=>pEq(p,row.parts[i])));
      const pointer=row.retained_actual126_row.json_pointer.match(/^\/rows\/(\d+)$/);
      chk("exact-retained-authority-selector/"+n,!!pointer&&H.rows[Number(pointer[1])]?.module===n&&pEq(row.retained_actual126_row.manifest,filePin("historicalManifest"))&&pEq(row.successful_transport_admission,filePin("historicalAdmission")));
    }
    for(const p of row.parts){const d=dirMap[p.path];aliasJoins.push({module:n,path:p.path,pass:!!d&&d.type==="file"&&d.sha===p.git_blob_sha1&&d.size===p.bytes&&d.html_url.includes("/"+p.commit+"/")});}
  }
  chk("all-24-existing-part-directory-aliases",aliasJoins.length===24&&aliasJoins.every(x=>x.pass),{rows:aliasJoins,unique_parts:new Set(A.rows.flatMap(r=>r.parts.map(p=>p.git_blob_sha1))).size});
  chk("historical-modes-not-imputed",A.rows.every(x=>x.original_filesystem_permissions===null&&x.current_restore_permissions===420)&&A.original_mode_unknown===true&&A.explicit_restoration_mode===420);
  for(const [n,f] of Object.entries(fixed)){
    const h=HM[n],a=A.rows.find(x=>x.module===n),route=h.object_transport,observed=h.observed_member_receipt.object;
    const expectedSchema=n.endsWith("RootOneGrowingRestriction")?"P196_CORE11_ORIGINAL_GROWING_PAIR_OPAQUE_ENCODED_COPY_V1":n.endsWith("RootOneNongrowingUniqueness")?"p196.core12.unchanged-original-record-copy.v1":"p196.hosted-registry-recovery.complete-prefix-capture.v1";
    chk("fixed-complete-route-and-four-layer-pins/"+n,same(f,a.fixed_json)&&same(f.part,a.parts[0])&&f.schema===expectedSchema&&f.member===route.member&&pEq(f.part,route.physical[0])&&pEq(f.encoded,route.encoded??observed.observed_encoded)&&pEq(f.compressed,route.compressed??observed.observed_compressed)&&pEq(f.raw,h.raw_object)&&pEq(f.raw,imap[n])&&(!route.encoded_sha256||route.encoded_sha256===f.encoded.sha256)&&f.encoded.bytes<=16*1024*1024&&f.raw.bytes<=64*1024*1024);
  }
  chk("ten-fixed-modules-only",eq(Object.keys(fixed).sort(),A.rows.filter(x=>x.encoding==="json-zlib-base64-file").map(x=>x.module).sort())&&M.objects.filter(x=>x.encoding==="json-zlib-base64-file").length===10);
  chk("exact-helper-whole-insertion",R.includes(I.files.fixedJsonHelper.text)&&D.runner.groups.find(x=>x.label==="fixed_historical_decoder").after===I.files.fixedJsonHelper.text+"def validate_closed_manifest(closure, custody):");
  const decoder=I.files.fixedJsonHelper.text;
  const safeguards=["FIXED_HISTORICAL_JSON_OBJECTS.get(module)",'record["parts"] == [fixed["part"]]','unique_json(carrier)','document.get("schema") == fixed["schema"]','safe_member(fixed["member"])','document["files"][fixed["member"]]','entry.get("encoding") == "zlib+base64"','value.encode("ascii", errors="strict")','len(encoded) <= 16 * CHUNK','base64.b64decode(encoded, validate=True)','zlib.decompressobj(15)','decoder.decompress(compressed, expected["bytes"] + 1)','decoder.eof and not decoder.unconsumed_tail and not decoder.unused_data'];
  chk("fixed-decoder-fail-closed-guards",safeguards.every(x=>decoder.includes(x))&&["carrier, fixed[\"part\"]","encoded, fixed[\"encoded\"]","compressed, fixed[\"compressed\"]","raw, fixed[\"raw\"]"].every(x=>decoder.includes(x)));
  const oldDecoder=I.files.acceptedDecoder.text;
  chk("decoder-origin-whole-accepted-function",I.files.historicalRunner.text.includes(oldDecoder));
  chk("two-real-schemas-preserve-original-executed-decoder",oldDecoder.includes('"P196_CORE11_ORIGINAL_GROWING_PAIR_OPAQUE_ENCODED_COPY_V1"')&&oldDecoder.includes('"p196.core12.unchanged-original-record-copy.v1"')&&oldDecoder.includes('"dbba8e0108c57c74a437e8898d70497c091f048a"')&&oldDecoder.includes('"9553654c349ff78db17d57e9d4faa1a5a0806240"'));
  chk("fixed-helper-no-execution-or-new-source",!/\b(?:exec|eval|subprocess|open|urlopen|compile)\s*\(/.test(decoder)&&!decoder.includes("write")&&!decoder.includes("decode_historical"));
  const tr=obj("threeTwoOriginal"),ta=obj("threeTwoAuthority"),ti=obj("threeTwoIndex").find(x=>x.module==="P196.Actual196ThreeTwoObstruction"),last=A.rows.at(-1);
  chk("three-two-original-exact-source-object-transport",!!ti&&ti.accepted_native===true&&pEq(ti.source,last.raw_source)&&pEq(ti.object,last.raw_object)&&pEq(ti.opaque,last.parts[0])&&pEq(ti.result,filePin("threeTwoOriginal"))&&eq(ti.imports,last.imports)&&pEq(tr.target.source,last.raw_source)&&pEq(tr.object,last.raw_object));
  chk("three-two-original-three-gate-qualification",tr.status==="PASSED"&&eq(tr.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"])&&tr.stages.every(x=>x.status==="passed"&&x.exit_code===0&&!x.wall_timeout)&&tr.same_object_unchanged===true&&tr.audited_public_theorems===4&&tr.provider_compilations===0&&tr.provider_replays===0&&ta.conclusion==="EXISTING_NATIVE_THREE_STAGE_AUTHORITY_RECOVERED_NO_NEW_PROOF"&&last.original_authority.historical_gate_qualification.includes("No modern full-literal"));
  chk("three-two-original-four-endpoint-standard-axioms",eq(ti.endpoints,tr.target.endpoints)&&Object.values(tr.build_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&same(tr.build_axioms,tr.imported_axioms));
  const N=obj("identityNormalization"),ops=N.metadata_inverse.operations;
  chk("exact-three-field-normalization",ops.length===3&&eq(ops.map(x=>x.path),[["rows",23,"raw_source","git_blob_sha1"],["rows",23,"raw_object","git_blob_sha1"],["rows",23,"parts",0,"git_blob_sha1"]])&&eq(ops.map(x=>x.after),[ti.source.blob,ti.object.blob,ti.opaque.blob])&&ops.every(x=>x.op==="add"));
  chk("normalization-whole-forward-inverse",patchJSON(I.files.precheckHistoricalAdditions.text,ops,false)===I.files.historicalAdditions.text&&patchJSON(I.files.historicalAdditions.text,ops,true)===I.files.precheckHistoricalAdditions.text);
  const ad=obj("admission"),addon=obj("addon"),aparts=obj("sourceSevenParts"),parent=omap[addon.module];
  chk("actual-source-seven-parent-binding",ad.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&ad.module===addon.module&&ad.actual.conclusion==="success"&&pEq(addon.admission,filePin("admission"))&&pEq(addon.expected_object,ad.object)&&pEq(parent.expected_object,ad.object)&&pEq(imap[addon.module],ad.object)&&eq(deps[addon.module],addon.imports));
  chk("source-seven-four-existing-ordered-parts",parent.parts.length===4&&parent.parts.every((p,i)=>p.order===i+1&&pEq(p,addon.parts[i])&&aparts.some(x=>x.path===p.path&&x.size===p.bytes&&x.sha===p.git_blob_sha1&&x.html_url.includes("/"+p.commit+"/"))));
  chk("actual-source-seven-executed-baseline",pEq(ad.control_peer,filePin("oldControlPeer")));
  const had=obj("historicalAdmission"),contract=had.repository_authority.claim.contract;
  chk("actual296-admission-binds-historical-manifest-engine",had.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&contract.runner_sha256===filePin("historicalRunner").sha256&&same(contract.closed_manifest_pin,[filePin("historicalManifest").bytes,filePin("historicalManifest").sha256])&&had.accepted_providers.count===126&&had.accepted_providers.compile===0&&had.accepted_providers.replay===0);
  const nils=["activation_id","approved_preparation_commit","current_control_review_pin","prior_accounting","owner_authorization","legacy_preflight","authority_delta_review","operative_ledger","source_consumption_record","current_root_ledger","current_genuine_control_review","physical_installation"];
  chk("disabled-fresh-authority-all-null",T.enabled===false&&nils.every(k=>T[k]===null)&&IN.current_review_body===null&&IN.preparation_commit===null&&IN.actual_head===null&&IN.owner_authorization===null&&IN.activation===null&&IN.ledger===null);
  chk("new-source-consumption-path",T.claim_path==="research/checkpoints/owner-native-verification/claims/"+filePin("source").sha256+".json"&&T.activation_path===I.spec.root+"/activations/"+filePin("source").sha256+".json"&&T.workflow_path===I.spec.workflow);
  chk("three-gates-current-provider-policy",same(T.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:186,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0})&&T.maximum_new_targets===1);
  chk("installation-ten-exact-files",IN.files.length===10&&new Set(IN.files.map(x=>x.path)).size===10&&IN.files.every(x=>{const k=x.kind==="source_peer"?"sourcePeer":x.kind;return !!I.files[k]&&pEq(x.pin,filePin(k))&&x.required===true;}));
  chk("installation-runtime-and-target-paths",IN.files.some(x=>x.path===I.spec.root+"/STANDARD_LIBRARY_PINS.json"&&pEq(x.pin,filePin("standard")))&&IN.files.some(x=>x.path===I.spec.root+"/"+target.source_archive_path)&&IN.files.some(x=>x.path===I.spec.root+"/"+target.audit_archive_path)&&IN.files.some(x=>x.path===I.spec.workflow));
  chk("installation-fresh-three-unbound-files",IN.required_fresh_files.length===3&&IN.required_fresh_files.every(x=>x.pin===null)&&IN.required_fresh_files.some(x=>x.path===T.claim_path)&&IN.required_fresh_files.some(x=>x.path===T.activation_path)&&IN.required_fresh_files.some(x=>x.path===I.spec.root+"/CURRENT_CONTROL_REVIEW.json"));
  chk("template-complete-source-peer-bindings",pEq(T.current_source_authority.source,filePin("source"))&&pEq(T.current_source_authority.audit,filePin("audit"))&&pEq(T.current_source_authority.source_peer,filePin("sourcePeer"))&&T.approved_runner_sha256===filePin("runner").sha256&&T.approved_workflow_sha256===filePin("workflow").sha256);
  chk("workflow-complete-current-hash-bindings",W.split(filePin("runner").sha256).length-1===2&&W.includes(filePin("identities").sha256)&&W.split(filePin("source").sha256).length-1===2&&W.includes(I.spec.workflow)&&W.includes(I.spec.root));
  return {schema:"p196-fourteen-third-genuine-current-control-comparisons-v1",reviewer:"/root/audit_existing",author:"/root/uniform_gluing",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,metadata_operations:521,runner_groups:25,workflow_groups:10,provider_counts:I.spec.provider_counts,operations:{author_suite_replays:0,native:0,provider_execution:0,codec_execution:0,payload_reads:0,refs:0}};
}
