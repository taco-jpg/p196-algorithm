(function verifyHeldDiagnostic(B,G,H){
 const checks=[],equal=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(label,value,detail){checks.push({label,pass:!!value,...(detail===undefined?{}:{detail})});}
 const J=n=>JSON.parse(B[n].text),source=B.publisher.text,wf=B.workflow.text,old=B.baseline_publisher.text;
 const cfg=J("config"),inv=J("inverse"),api=J("api"),contract=J("contract"),runtime=J("runtime"),graft=J("graft_canonical");
 const A=eval(B.api_tools.text),D=eval(B.derivation_tools.text),input=J("generator_inputs");
 for(const[name,b]of Object.entries(B)){const actual=G.textPin(b.text);ck("ordinary."+name+".git",actual.git_blob===b.pin.git_blob);ck("ordinary."+name+".sha256",actual.sha256===b.pin.sha256);ck("ordinary."+name+".bytes",actual.bytes===b.pin.bytes);}
 const generated=eval(B.generator.text)(input,D,G);
 ck("generator.publisher",generated.publisher===source);ck("generator.workflow",generated.workflow===wf);
 ck("generator.inverse",equal(generated.inverse,inv));ck("generator.runtime_paths",equal(generated.runtime_paths,runtime.paths.map(x=>x.path)));
 for(const[name,base,current]of[["publisher",old,source],["workflow",B.baseline_workflow.text,wf]]){
  const unit=inv[name];ck(name+".baseline_pin",equal(G.textPin(base),unit.baseline));ck(name+".current_pin",equal(G.textPin(current),unit.current));
  ck(name+".complete_forward",D.apply(base,unit.groups)===current);ck(name+".complete_reverse",D.apply(current,unit.groups,true)===base);
  let work=base;for(const [i,g]of unit.groups.entries()){ck(name+".group"+i+".offset_count",g.count===g.before_offsets.length&&g.count===g.after_offsets.length);ck(name+".group"+i+".exact_regions",g.before_offsets.every(p=>work.slice(p,p+g.before.length)===g.before));work=D.apply(work,[g]);ck(name+".group"+i+".after_regions",g.after_offsets.every(p=>work.slice(p,p+g.after.length)===g.after));}
 }
 ck("publisher.nine_complete_groups",inv.publisher.groups.length===9);ck("workflow.ten_complete_groups",inv.workflow.groups.length===10);
 const baseDecl=A.declarations(old),currDecl=A.declarations(source),key=d=>d.kind+":"+d.indent+":"+d.name;
 ck("API.complete_baseline_set",equal(api.declarations.map(x=>x.key),baseDecl.map(key)));
 ck("API.current_count",currDecl.length===26);
 for(const row of api.declarations){
  const before=baseDecl.find(x=>key(x)===row.key),after=currDecl.find(x=>key(x)===row.key);
  ck("API."+row.key+".baseline_span",before.text===row.baseline.text&&old.slice(row.baseline.start_utf16,row.baseline.end_utf16)===row.baseline.text);
  ck("API."+row.key+".baseline_header",old.slice(row.baseline.start_utf16,row.baseline.header_end_utf16)===row.baseline.header&&row.baseline.header_end_utf16<=row.baseline.end_utf16);
  ck("API."+row.key+".baseline_pin",equal(G.textPin(before.text),row.baseline.pin)&&equal(G.textPin(before.header),row.baseline.header_pin));
  ck("API."+row.key+".state",row.state===(!after?"removed":before.text===after.text?"unchanged":"changed"));
  if(after){ck("API."+row.key+".current_span",source.slice(row.current.start_utf16,row.current.end_utf16)===row.current.text&&after.text===row.current.text);ck("API."+row.key+".current_header",source.slice(row.current.start_utf16,row.current.header_end_utf16)===row.current.header&&row.current.header_end_utf16<=row.current.end_utf16);ck("API."+row.key+".current_pin",equal(G.textPin(after.text),row.current.pin)&&equal(G.textPin(after.header),row.current.header_pin));}
 }
 for(const row of api.new_declarations){const current=currDecl.find(x=>key(x)===key(row));ck("API.new."+key(row)+".span",source.slice(row.start_utf16,row.end_utf16)===row.text&&current?.text===row.text);ck("API.new."+key(row)+".header",source.slice(row.start_utf16,row.header_end_utf16)===row.header&&row.header_end_utf16<=row.end_utf16);ck("API.new."+key(row)+".pins",equal(G.textPin(row.text),row.pin)&&equal(G.textPin(row.header),row.header_pin));}
 ck("API.new_exact_set",equal(api.new_declarations.map(key),currDecl.filter(x=>!baseDecl.some(y=>key(y)===key(x))).map(key)));
 ck("API.inline_current",equal(api.current_inline_python,A.inlinePython(wf).map(x=>({...x,pin:G.textPin(x.text)}))));
 ck("API.inline_baseline",equal(api.baseline_inline_python,A.inlinePython(B.baseline_workflow.text).map(x=>({...x,pin:G.textPin(x.text)}))));
 const preserved=["class:0:NoRedirect","def:4:redirect_request","def:0:sha","def:0:git_blob","def:0:save","def:0:stop","def:0:upload_blob","def:0:inspect_packed_member","def:8:flush","def:8:add"];
 for(const name of preserved)ck("preserved."+name,api.declarations.find(x=>x.key===name)?.state==="unchanged");
 ck("removed.downloader",!currDecl.some(x=>x.name==="download")&&!source.includes('"/actions/artifacts/"'));
 ck("removed.generic_large_extractors",!currDecl.some(x=>["add_large_packed_member","add_large_fixed_journal_member"].includes(x.name)));
 const get=name=>currDecl.find(x=>x.kind==="def"&&x.name===name)?.text||"";
 const req=get("request");
 ck("request.no_redirect",req.includes("assert redirect is False")&&!req.includes('err.code == 302'));
 ck("request.finite_GET",req.includes("assert path in ALLOWED_GETS")&&!req.includes('path.startswith(("/actions/"'));
 ck("request.only_blob_tree_POST",req.includes('assert path in ("/git/blobs", "/git/trees")'));
 ck("request.no_ownlog_route",!source.includes('/logs')&&!source.includes('/artifacts/'));
 ck("no_proof_or_helper_invocation",!/\b(?:subprocess|importlib|exec|compile|eval)\s*[.(]/.test(source)&&!source.includes("recovered("));
 ck("one_outer_zip_open",(source.match(/zipfile\.ZipFile\(/g)||[]).length===1&&source.includes('with zipfile.ZipFile(archive, "r") as z:'));
 ck("no_generic_extraction",!source.includes(".extract(")&&!source.includes(".extractall(")&&!source.includes(".testzip("));
 ck("no_cap_change",source.includes("MAX_EXPANDED = 512 * 1024**2")&&source.includes("MAX_MEMBER = 64 * 1024**2")&&source.includes("PART = 4 * 1024**2"));
 const required={
 checked_local:['not stat.S_ISLNK(mode)','os.O_RDONLY | os.O_NOFOLLOW','stream.read(size + 1)','sha(data) == binding["sha256"]','git_blob(data) == expected_git','before.st_mtime_ns','after.st_mtime_ns'],
 reconstruct_held_archive:['archive["parts"] == 101','piece["offset"] == offset','piece["bytes"] == min(PART, archive["bytes"] - offset)','checked_local(root, piece)','digest.update(data)','digest.hexdigest() == archive["sha256"]','destination.open("xb")','os.fsync(output.fileno())'],
 validate_directory:['rows == frozen["members"]','== 171','== 604626651','== 395451756','frozen["size_guard_verdict"] == "FAIL"','== 536870912 < total','== 67108864 < maximum','info.filename not in names'],
 read_six_jsons:['== 6','set(SELECTED_JSON_NAMES)','info.compress_size == row["compressed_bytes"]','info.CRC == row["crc32"]','stream.read(row["bytes"] + 1)','stream.read(1) == b""','zlib.crc32(data) & 0xffffffff','== 1840406','== 184529'],
 inspect_selected_transport:['strict_json(data)','SelectedJsonView(raw)','inspect_packed_member(view, PACKED_ARTIFACT, infos)','len(view.read_names) == 6','"content_hash_verified": False'],
 diagnose_metadata:['raw["prefix_intake/source_pins.json"] == input_raw["append_plan"]','set(modules) == set(parent) | {module}','modules[name] == parent[name]','modules[module] == profile["fifth"]["expected_complete_record"]','intake["original_fifth_native_input"] == original_contract','intake["own_file_bindings"][name]','"full_recovered_validator_invoked": False','"actual626": None'],
 main:['current["run_attempt"] == 1','prior["total_count"] == len(prior["workflow_runs"]) == 1','[config["fixed_parent"]["commit"]]','reconstruct_held_archive(root, out, config, inputs["parts"])','validate_directory(infos, config, inputs["directory"])','read_six_jsons(z, infos, config)','assert len(STATE["files"]) == 8']
 };
 for(const[name,tokens]of Object.entries(required))for(const [i,token]of tokens.entries())ck("guard."+name+"."+i,get(name).includes(token),token);
 const main=get("main");ck("raw_before_semantics",main.indexOf('six_raw_json_publication_complete')<main.indexOf("inspect_selected_transport(")&&main.indexOf('six_raw_json_publication_complete')>main.indexOf("flush()"));
 ck("strict_duplicate_keys",get("unique_object").includes('assert key not in result')&&get("strict_json").includes("object_pairs_hook=unique_object")&&get("strict_json").includes("parse_constant=invalid_constant"));
 ck("restricted_view_only_read",currDecl.find(x=>x.kind==="class"&&x.name==="SelectedJsonView").text.includes("assert name in SELECTED_JSON_NAMES")&&!currDecl.some(x=>x.name==="open"&&x.indent===4));
 ck("resources.same_as_executed",["resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)","os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})"].every(x=>old.includes(x)&&source.includes(x)));
 for(const token of["timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s","persist-credentials: false","fetch-depth: 1","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])ck("workflow.inherited."+token,wf.includes(token)&&B.baseline_workflow.text.includes(token));
 ck("workflow.actual_publisher_bytes",wf.includes("assert p.stat().st_size == "+B.publisher.pin.bytes));ck("workflow.actual_publisher_sha",wf.includes(B.publisher.pin.sha256));
 for(const token of["r['generic_archive_guard']['status']=='FAIL'","r['actual626'] is None","r['selected_payload_read_count']==6","r['storage_materialization_verified'] is r['semantic_admission_performed'] is False"])ck("workflow.final."+token,wf.includes(token));
 const parts=J("input_parts"),directory=J("input_directory"),profile=J("input_profile"),parent=J("input_parent_map"),fifth=J("input_fifth_acceptance"),sixth=J("input_parent_acceptance"),failed=J("input_failed_collector_receipt"),guard=J("input_consumed_guard");
 ck("parts.count",parts.parts.length===101);ck("parts.archive",parts.archive_bytes===420172595&&parts.archive_sha256===cfg.archive.sha256&&parts.recompression===false);
 let off=0;for(const[i,p]of parts.parts.entries()){ck("part."+i+".path",p.path===cfg.held_graft.path+"/original_archives/18091001353/part-"+String(i).padStart(3,"0")+".bin");ck("part."+i+".extent",p.offset===off&&p.bytes===Math.min(4194304,420172595-off));ck("part."+i+".hashes",/^[a-f0-9]{40}$/.test(p.git_blob_sha)&&/^[a-f0-9]{64}$/.test(p.sha256));const rel=p.path.slice(cfg.held_graft.path.length+1),leaf=graft.leaves.find(x=>x.path===rel);ck("part."+i+".canonical_leaf",leaf?.sha===p.git_blob_sha&&leaf?.size===p.bytes&&leaf?.mode==="100644");off+=p.bytes;}
 ck("parts.total",off===420172595);
 ck("graft.count",graft.nodes.length===7&&graft.leaves.length===108);
 for(const n of graft.nodes)ck("graft.tree."+n.prefix,G.treeHash(n.entries)===n.sha);
 ck("graft.root",graft.root===cfg.held_graft.tree);
 const pathSafe=name=>typeof name==="string"&&name.length>0&&!name.startsWith("/")&&!/[\\\x00-\x1f]/.test(name)&&name.replace(/\/$/,"").split("/").every(x=>x!==""&&x!=="."&&x!=="..");
 ck("directory.count",directory.members.length===171&&directory.member_count===171);
 for(const[i,r]of directory.members.entries())ck("directory.path."+i,pathSafe(r.name)&&Number.isInteger(r.bytes)&&Number.isInteger(r.compressed_bytes)&&r.bytes>=0&&r.compressed_bytes>=0);
 ck("directory.unique_names",new Set(directory.members.map(x=>x.name)).size===171);
 ck("directory.total_failure",directory.members.reduce((a,x)=>a+x.bytes,0)===604626651&&directory.expanded_bytes===604626651&&directory.size_guard_verdict==="FAIL"&&directory.expanded_size_guard_passes===false&&directory.unchanged_total_expanded_cap===536870912);
 ck("directory.max_failure",Math.max(...directory.members.map(x=>x.bytes))===395451756&&directory.regular_member_size_guard_passes===false&&directory.unchanged_regular_member_cap===67108864);
 let selectedBytes=0,selectedCompressed=0;for(const row of cfg.selected_members){ck("selected."+row.name+".frozen",equal(row,directory.members.find(x=>x.name===row.name)));ck("selected."+row.name+".mode_bound",row.original_zip_mode==="0o100644"&&!row.directory&&row.bytes<=1825164&&row.bytes>0);selectedBytes+=row.bytes;selectedCompressed+=row.compressed_bytes;}
 ck("selected.exact_total",selectedBytes===1840406&&selectedCompressed===184529&&cfg.selected_members.length===6);
 ck("selected.no_nested",!cfg.selected_members.some(x=>["packed/intake_delta_content.zip","packed/MANIFEST.json","packed/INVENTORY.json"].includes(x.name)));
 ck("accepted.parent625",Object.keys(parent).length===625&&sixth.actual_input.pairs===625&&equal(sixth.actual_input.map,B.input_parent_map.pin));
 ck("accepted.profile_parent",equal(profile.parent.map,B.input_parent_map.pin)&&equal(profile.parent.admission,B.input_parent_acceptance.pin));
 ck("accepted.fifth_profile",equal(profile.fifth.admission,B.input_fifth_acceptance.pin)&&profile.module===fifth.module);
 ck("accepted.fifth_source_object",equal(profile.fifth.source,fifth.source)&&equal(profile.fifth.object,fifth.object)&&equal(profile.fifth.public_types,fifth.public_types));
 ck("accepted.only_new_module_absent",!Object.hasOwn(parent,profile.module)&&cfg.metadata_comparison.new_module===profile.module);
 for(const[name,row]of Object.entries(parent))ck("accepted.parent_complete_record."+name,typeof row.source==="string"&&typeof row.object==="string"&&/^[0-9a-f]{64}$/.test(row.source_sha256)&&/^[0-9a-f]{64}$/.test(row.object_sha256)&&Array.isArray(row.imports)&&row.provenance!==undefined);
 ck("guard.current_consumed",guard.status==="BOTH_ORIGINALS_AND_BOTH_OWNLOGS_CONSUMED_FOREVER_NO_REPEAT"&&equal(guard.producer,cfg.producer)&&guard.saved_tree===cfg.held_collector.saved_tree);
 ck("failed_collector.preserved",failed.status==="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"&&failed.current_tree===guard.saved_tree&&failed.publisher_commit===guard.collector.head&&failed.publisher_run===guard.collector.run);
 ck("failed_collector.no_semantic_credit",failed.distinct_Fifth_on_Sixth625_successor626_semantic_admission_performed===false);
 ck("plan.fixed_raw_pin",B.input_append_plan.pin.git_blob==="e73a19e3abca3a89d00a090da69dea4748f29a4e"&&J("input_append_plan").intake_sha256==="7ec603f61cbe71ba2242de7486f138d79ecf78faa3c03f0f5e1bd2051947d359");
 ck("runtime.counts",runtime.paths.length===112&&runtime.ordinary_count===11&&runtime.opaque_count===101);
 ck("runtime.unique",new Set(runtime.paths.map(x=>x.path)).size===112);
 const sparse=wf.split("          sparse-checkout: |\n")[1].split("          sparse-checkout-cone-mode:")[0].trim().split("\n").map(x=>x.trim().replace(/^\//,""));
 ck("runtime.sparse_exact",equal(sparse,runtime.paths.map(x=>x.path)));
 for(const row of runtime.paths){ck("runtime."+row.path+".pin",/^[a-f0-9]{40}$/.test(row.git_blob)&&/^[a-f0-9]{64}$/.test(row.sha256)&&row.bytes>0);if(row.kind==="opaque_held_archive_part")ck("runtime."+row.path+".no_body",row.author_body_GET_forbidden===true);}
 ck("claim.no_admission",cfg.output_qualifications.actual626===null&&contract.diagnostic_recovery_scope.actual626===null&&cfg.output_qualifications.semantic_admission_performed===false);
 ck("claim.generic_FAIL",cfg.generic_archive_guard.status==="FAIL"&&cfg.generic_archive_guard.overridden===false);
 ck("claim.no_execution",api.runtime_python_executed===false&&runtime.original_body_reads_by_author===0);
 const models=[];
 const model=rows=>rows.length===6&&new Set(rows.map(x=>x.name)).size===6&&rows.every(r=>cfg.selected_members.some(x=>equal(x,r)))&&rows.reduce((a,x)=>a+x.bytes,0)===1840406&&rows.reduce((a,x)=>a+x.compressed_bytes,0)===184529;
 models.push({label:"exact_six",expected:true,actual:model(cfg.selected_members)});
 for(const field of["bytes","compressed_bytes","crc32","name","original_zip_mode","directory"]){const rows=cfg.selected_members.map(x=>({...x}));rows[0][field]=typeof rows[0][field]==="number"?rows[0][field]+1:typeof rows[0][field]==="boolean"?!rows[0][field]:rows[0][field]+"X";models.push({label:"reject_changed_"+field,expected:false,actual:model(rows)});}
 models.push({label:"reject_duplicate",expected:false,actual:model([cfg.selected_members[0],...cfg.selected_members.slice(0,5)])});
 models.push({label:"reject_seventh_member",expected:false,actual:model([...cfg.selected_members,directory.members.find(x=>x.name==="packed/intake_delta_content.zip")])});
 models.push({label:"reject_omission",expected:false,actual:model(cfg.selected_members.slice(1))});
 for(const c of models)ck("qualified_JS_model."+c.label,c.actual===c.expected);
 const findings=[
 "The prior full outer archive remains rejected by its unchanged aggregate and ordinary-member size guards.",
 "The derivative is a separate fixed six-JSON diagnostic with original endpoint authority removed.",
 "Exactly101 held part identities and all171 saved metadata entries are fixed; no opaque body was read by author.",
 "The six JSON bounds total1840406 expanded and184529 compressed bytes; the nested ZIP and two large JSON manifests remain unread.",
 "The unchanged inspect_packed_member receives only an in-memory six-member view; its legacy restoration labels are not promoted.",
 "Raw selected JSONs are published before JSON/schema/record diagnostics, preserving a useful failure record without original retry.",
 "All625 accepted parent complete records and the exact original Fifth record are comparison inputs, not a constructed successor.",
 "Sourceplan e73a, phase-split appender f6e, packer2f0d and original624 Fifth provenance are retained.",
 "All resource and wall limits match the old collector; no runtime success or performance claim exists.",
 "The current consumed guard supersedes historical preterminal labels without rewriting original evidence.",
 "Network reads are confined to current self-run, current workflow run-list and current Git commit; writes remain blobs/trees only.",
 "No compiler, checker, recovery helper, ownlog, original endpoint, LOCAL object, ref or commit action is invoked.",
 "The complete positional inverse covers every changed source byte, while nine function bodies plus NoRedirect are exact.",
 "API spans are complete declaration text excluding trailing whitespace, covered separately by the whole inverse.",
 "The ten selection model cases run in JavaScript only; they are not execution of Python, ZipFile or the held archive.",
 "The future diagnostic cannot establish storage materialization, nested content hashes, full recovered validation or actual626 admission.",
 "A separately reviewed transport-recovery gate remains required after observing the actual six JSON files."
 ];
 return{schema:"p196.e8.fifth-intake04-held-six-json-diagnostic.author-static-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,findings,js_model_cases:models,python_executed:false,zip_payloads_read:false,actual626:null};
})