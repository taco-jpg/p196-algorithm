function reviewProvider321(F, external, H) {
  const checks=[],evidence={};
  const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>canon(a)===canon(b),J=p=>JSON.parse(F[p]);
  const pin=(label,text,p)=>{
    const a=H.id(text);ck(label+" bytes",a.bytes===p.bytes);ck(label+" SHA256",a.sha256===p.sha256);ck(label+" Git",a.git_blob===(p.git_blob??p.git_blob_computed));
  };
  const binding=J("AUTHOR_BINDING.json"),manifest=J("MANIFEST.json"),inputs=J("INPUT_MANIFEST.json"),spec=J("copy639_spec.json"),oldSpec=J("history/copy637_spec.json");
  ck("40 complete author files",Object.keys(F).length===40);
  for(const [label,rows] of [["author binding",binding.files],["payload manifest",manifest.files],["runtime input manifest",inputs.files]]){
    ck(label+" unique",new Set(rows.map(r=>r.path)).size===rows.length);
    for(const r of rows){ck(label+" exists "+r.path,typeof F[r.path]==="string");if(typeof F[r.path]==="string")pin(label+" "+r.path,F[r.path],r);}
  }
  ck("binding exact complete domain",eq(binding.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>x!=="AUTHOR_BINDING.json").sort()));
  ck("manifest exact complete payload domain",eq(manifest.files.map(x=>x.path).sort(),Object.keys(F).filter(x=>!["AUTHOR_BINDING.json","MANIFEST.json"].includes(x)).sort()));
  ck("binding total exact",binding.files.reduce((n,r)=>n+r.bytes,0)===binding.payload_bytes);
  ck("payload total exact",manifest.files.reduce((n,r)=>n+r.bytes,0)===manifest.payload_bytes);
  for(const [p,id] of Object.entries(spec.input_pins))pin("spec input "+p,F[p],id);
  ck("fresh independent core655 text",F["core655.json"]===external.core);
  ck("fresh independent acceptance text",F["original639_acceptance.json"]===external.intake);
  const src=F["copy_original639_selected321.py"],old=F["history/copy_original637_selected320.py"];
  pin("current source",src,{bytes:27418,sha256:"d704c7ab6e52edb31826566ee0816efe686572eb0ef00e4bce5d3d3031ab97e1",git_blob:"c0cea454c7e8d0bd942258dd0cb997f974c0534f"});
  pin("current spec",F["copy639_spec.json"],{bytes:9970,sha256:"f541e347ce55608954e85d2897aa69e0b768c0394028f2775336766fb4fe693a",git_blob:"f907f3c3b50da9d1012fb3f3e985ff2f4099bb5e"});
  const parentProvider=J("adopted_peers/original637_cap3742_review.json"),parentControls=J("adopted_peers/native639_cap_review.json");
  pin("full Cap3742 report",F["adopted_peers/original637_cap3742_review.json"],{bytes:14529,sha256:"07a21344506b5f1c2d652c6cc728deffb85fa8af28d829b356b3103d3f5d7050",git_blob:"becbf85dfc555662d371aee3fc0708e243d162f4"});
  pin("full Cap2448 report",F["adopted_peers/native639_cap_review.json"],{bytes:18459,sha256:"98a37e0d1b50e6ed0856f47c887e57fc319b5aaf0bfc22d00c4354f5911ba014",git_blob:"058e03634eae5f34dce144e406cee5485844d1fc"});
  pin("old source full peer binding",old,parentProvider.subject.script);
  pin("old spec full peer binding",F["history/copy637_spec.json"],parentProvider.subject.specification);
  pin("old core654 full peer binding",F["history/core654.json"],parentProvider.current_authority.core);
  for(const [p,q] of [["original639_target_plan.json","target_plan.json"],["evidence/original_run_new_targets.py.txt","run_new_targets.py"],["evidence/original_restore_runtime36.py.txt","restore_runtime36.py"],["evidence/original_workflow.yml.txt","workflow.template.yml.txt"]])
    pin("executed639 complete control "+p,F[p],parentControls.current_pins[q]);
  ck("prior full peer scope",parentProvider.coverage.independent_data_checks===3742&&parentProvider.coverage.failed===0&&parentProvider.findings.length===18&&parentControls.validation.checks===2448&&parentControls.validation.failed===0&&parentControls.findings.length===20);
  ck("prior native peer binding report",J("adopted_peers/native639_cap_binding.json").report.sha256===H.id(F["adopted_peers/native639_cap_review.json"]).sha256);
  ck("prior provider peer binding report",J("adopted_peers/original637_cap3742_binding.json").report.sha256===H.id(F["adopted_peers/original637_cap3742_review.json"]).sha256);
  ck("source pinned current spec",src.includes('SPEC_SHA = "'+H.id(F["copy639_spec.json"]).sha256+'"'));
  pin("unchanged downloader",F["historical_inventory_downloader.py"],{bytes:19237,sha256:"904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb",git_blob:"81f4341a476852ff688651c7265bfc33fc511e0c"});
  const stages=J("source_delta.json").stages,trace=[];let current=old;
  ck("30 ordered source stages",stages.length===30);
  for(let i=0;i<stages.length;i++){
    const s=stages[i],before=current,spans=[];let out="",last=0;
    if(s.kind==="literal"){
      let start=0,at;
      while((at=before.indexOf(s.old,start))!==-1){out+=before.slice(last,at);spans.push({at:out.length,old:s.old,next:s.replacement});out+=s.replacement;start=last=at+s.old.length;}
      out+=before.slice(last);ck("source stage"+i+" count",spans.length===s.occurrences);ck("source stage"+i+" exact offsets",eq(spans.map(x=>x.at),s.output_indexes));
    }else{
      ck("source stage"+i+" exact token kind",s.kind==="simultaneous_whole_tokens");
      const counts={};let m;const rx=/\b\d+\b/g;
      while((m=rx.exec(before))){if(!Object.hasOwn(s.mapping,m[0]))continue;out+=before.slice(last,m.index);spans.push({at:out.length,old:m[0],next:s.mapping[m[0]]});out+=s.mapping[m[0]];last=m.index+m[0].length;counts[m[0]]=(counts[m[0]]||0)+1;}
      out+=before.slice(last);ck("source stage"+i+" all token counts",eq(counts,s.counts));
    }
    current=out;trace.push({stage:i,spans,before:H.id(before),after:H.id(current)});
  }
  ck("whole source forward exact",current===src);
  for(let i=trace.length-1;i>=0;i--){const t=trace[i];for(let j=t.spans.length-1;j>=0;j--){const s=t.spans[j];ck("source inverse span "+i+"/"+j,current.slice(s.at,s.at+s.next.length)===s.next);current=current.slice(0,s.at)+s.old+current.slice(s.at+s.next.length);}ck("source inverse stage "+i,H.id(current).sha256===t.before.sha256);}
  ck("whole source inverse exact",current===old);evidence.source_forward_inverse=trace;
  const funcs=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)].map(m=>({name:m[1],at:m.index}));return a.map((d,i)=>({name:d.name,text:s.slice(d.at,a[i+1]?.at??s.indexOf('if __name__ == "__main__":',d.at)).trimEnd()+"\n"}));};
  const of=funcs(old),nf=funcs(src),get=(a,n)=>a.find(x=>x.name===n).text;
  ck("all12 functions",nf.length===12&&of.length===12);
  const utils=["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"];
  for(const n of utils)ck("literal complete utility "+n,get(of,n)===get(nf,n));
  ck("complete copy-member only cap change",get(nf,"copy_selected_member")===get(of,"copy_selected_member").replace('<= 641, "Selected body-open cap"','<= 643, "Selected body-open cap"'));
  ck("complete main only dispatch change",get(nf,"main")===get(of,"main").replace("return copy637(packet, work)","return copy639(packet, work)"));
  evidence.functions=nf.map(f=>({name:f.name,current:H.id(f.text),prior:H.id(get(of,f.name==="copy639"?"copy637":f.name)),literal:utils.includes(f.name),complete_body_read:true}));
  const diff=(a,b,path=[])=>{
    if(eq(a,b))return [];
    if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
      const r=[];for(const k of new Set([...Object.keys(a),...Object.keys(b)])){if(!Object.hasOwn(b,k))r.push({path:[...path,k],removed:a[k]});else if(!Object.hasOwn(a,k))r.push({path:[...path,k],added:b[k]});else r.push(...diff(a[k],b[k],[...path,k]));}return r;
    }return [{path,old:a,new:b}];
  };
  const sd=diff(oldSpec,spec);ck("exact complete89 specification changes",sd.length===89&&eq(sd,J("specification_delta.json").changes));
  const apply=(base,inverse)=>{const out=JSON.parse(JSON.stringify(base));for(const c of inverse?[...sd].reverse():sd){let x=out;for(const k of c.path.slice(0,-1))x=x[k];const k=c.path.at(-1);if(Object.hasOwn(c,"added")){if(inverse)delete x[k];else x[k]=c.added;}else if(Object.hasOwn(c,"removed")){if(inverse)x[k]=c.removed;else delete x[k];}else x[k]=inverse?c.old:c.new;}return out;};
  ck("complete specification forward",eq(apply(oldSpec,false),spec));ck("complete specification inverse",eq(apply(spec,true),oldSpec));evidence.specification_delta=sd;
  const core=J("core655.json"),oldCore=J("history/core654.json"),acc=J("original639_acceptance.json"),plan=J("original639_target_plan.json"),catalog=J("original639_provider_catalog.json"),prior=J("prior_selected320_pairs.json"),selected=J("selected321_pairs.json");
  const by=new Map(core.pairs.map((p,i)=>[p.module,{ordinal:i+1,...p}]));
  ck("655 exact current authority",core.accepted_count===655&&core.pairs.length===655&&by.size===655);
  ck("654 whole prior tuples literal",eq(core.pairs.slice(0,654),oldCore.pairs));
  ck("only accepted655 appended",eq(core.pairs.slice(654),acc.new_pairs)&&eq(acc.accepted_ordinals,[655]));
  ck("655 accepted prefix only",acc.status==="ACCEPTED_EXACT_FIRST_ORIGINAL_MODULE_ONLY"&&acc.whole_batch_passed===false&&acc.whole_batch_acceptance===false&&acc.previous_accepted_count===654&&acc.accepted_count===655);
  ck("original639 exact identity",acc.run===52059354202&&acc.job===160968527416&&acc.attempt===1&&acc.original_candidate==="adfaf2ff79070df719d5003eafa44e8980ac188c");
  ck("exact original success prefix",acc.successful_targets.length===1&&acc.successful_targets[0].position===1&&acc.successful_targets[0].module===plan.targets[0].module);
  ck("failed2/37 unattempted excluded",acc.failed_target.position===2&&acc.failed_target.module===plan.targets[1].module&&eq(acc.unattempted_targets,plan.targets.slice(2).map(t=>t.module))&&acc.unattempted_targets.length===37);
  ck("original39/239 scope",plan.targets.length===39&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===239);
  ck("original single catalog320",catalog.union_pairs===320&&catalog.selected_pairs===320&&catalog.current_tuple_authority===654&&eq(Object.keys(catalog.providers),["original637"]));
  ck("exact original plan catalog pin",H.id(F["original639_provider_catalog.json"]).sha256===plan.provider_catalog.sha256);
  ck("exact prior320 catalog data",prior.length===320&&eq(prior,[...catalog.providers.original637].sort((a,b)=>a.ordinal-b.ordinal)));
  const oldBy=new Map(prior.map(x=>[x.module,x])),fresh=acc.new_pairs[0].module,root="p196_native639_opening_rows_remaining/lean",abs="/home/runner/work/_temp/";
  ck("selected321 unique",selected.length===321&&new Set(selected.map(r=>r.module)).size===321);
  ck("selection equals old320 plus655",eq(selected.map(r=>r.module).sort(),[...prior.map(r=>r.module),fresh].sort()));
  let previous=0,total=0;const emitted=new Set(),paths=new Set(),expected=[];
  for(const r of selected){
    const label=r.ordinal+" "+r.module,a=by.get(r.module),isNew=r.module===fresh,o=isNew?acc.successful_targets[0]:oldBy.get(r.module);
    ck("current tuple "+label,a&&["module","imports","source_sha256","object_sha256"].every(k=>eq(r[k],a[k])));
    ck("current ordinal and ascending "+label,a&&r.ordinal===a.ordinal&&r.ordinal>previous);previous=r.ordinal;
    ck("accepted topological imports "+label,r.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));emitted.add(r.module);
    ck("exact provenance "+label,!!o&&r.original_location===root&&r.provenance===(isNew?"ORIGINAL639_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL639_SELECTED320_INPUT"));
    if(!isNew)ck("literal prior tuple "+label,["ordinal","module","imports","source_sha256","object_sha256"].every(k=>eq(r[k],o[k])));
    else ck("new exact actual original path "+label,r.ordinal===655&&o.object_path===abs+root+"/"+r.module.replaceAll(".","/")+".olean"&&o.original_builder_result.steps[0].command.at(-1)===abs+root+"/"+r.module.replaceAll(".","/")+".lean");
    for(const [kind,ext] of [["source",".lean"],["object",".olean"]]){
      const x=r[kind],rel=r.module.replaceAll(".","/")+ext,suffix=root+"/"+rel,size=isNew?(kind==="source"?plan.targets[0].source_bytes:o.object_bytes):o[kind].bytes;
      ck("member paths "+kind+" "+label,x.relative===rel&&x.archive_suffix===suffix&&x.original_absolute_path===abs+suffix);
      ck("member byte/hash "+kind+" "+label,x.bytes===size&&size>0&&size<=67108864&&x.sha256===r[kind+"_sha256"]&&/^[0-9a-f]{64}$/.test(x.sha256));
      ck("member copied-mode/unobserved "+kind+" "+label,x.mode==="0444"&&x.full_archive_member===null&&x.crc32===null&&x.archive_mode===null&&x.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
      ck("member canonical unique "+kind+" "+label,!paths.has(rel)&&!rel.startsWith("/")&&!rel.includes("..")&&!rel.includes("\\"));paths.add(rel);total+=size;
      expected.push({ordinal:r.ordinal,module:r.module,kind,relative:rel,archive_suffix:suffix,bytes:size,sha256:x.sha256});
    }
  }
  ck("642 proof bodies",paths.size===642&&expected.length===642);
  ck("proof bytes exact",total===237176409&&total===spec.selected_pair_bytes&&total===234989556+16141+2170712);
  const targets=plan.targets.slice(1),targetBy=new Map(targets.map(t=>[t.module,t])),needed=new Set(),seen=new Set(),unknown=[];
  const visit=m=>{if(!m.startsWith("P196."))return;if(by.has(m)){if(needed.has(m))return;needed.add(m);by.get(m).imports.forEach(visit);}else if(targetBy.has(m)){if(seen.has(m))return;seen.add(m);targetBy.get(m).direct_imports.forEach(visit);}else unknown.push(m);};
  targets.forEach(t=>t.direct_imports.forEach(visit));
  ck("remaining38 fully known",targets.length===38&&unknown.length===0);
  ck("independent minimal321 closure",needed.size===321&&eq([...needed].sort(),selected.map(r=>r.module).sort()));
  const closure=J("root_authority/accepted321_closure.json");
  ck("Root closure all exact tuples",eq(closure.pairs,selected.map(r=>({ordinal:r.ordinal,module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256}))));
  ck("Root closure exact38 modules",eq(closure.target_modules,targets.map(t=>t.module)));
  ck("failed/unattempted not accepted inputs",![acc.failed_target.module,...acc.unattempted_targets].some(m=>needed.has(m)));
  ck("accepted614654655 all retained",selected.some(r=>r.ordinal===614)&&selected.some(r=>r.ordinal===654)&&selected.some(r=>r.ordinal===655));
  evidence.independent_members=expected;evidence.independent_closure=[...needed].map(m=>by.get(m)).sort((a,b)=>a.ordinal-b.ordinal);
  const artifact=J("retained_artifact_metadata.json").artifacts[0],rt=spec.auxiliary_runtime_archive,guards=spec.guards,wf=F["evidence/original_workflow.yml.txt"],authz=J("transport_bound_authorization.json");
  ck("artifact exact accepted metadata",eq(artifact,acc.original_artifact));
  ck("artifact id/bytes/hash",artifact.id===17955377833&&artifact.size_in_bytes===1055085114&&artifact.digest==="sha256:9eea8e51f81ace0830c3490aca25d7733acc8f21b1b23678a24aa7dec9d3b773");
  ck("artifact exact run/head",artifact.workflow_run.id===acc.run&&artifact.workflow_run.head_sha===acc.original_candidate);
  ck("runtime exact size/hash",rt.bytes===560416578&&rt.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38");
  ck("runtime exact original639 retained path",rt.archive_suffix==="p196_native639_original637_copy320/runtime/P196_Completion36_Runtime_51818078399.zip"&&rt.original_absolute_path===abs+rt.archive_suffix&&rt.relative==="runtime/P196_Completion36_Runtime_51818078399.zip");
  ck("runtime custody original identity",rt.original_run_id===51818078399&&rt.original_artifact_id===17860608186&&rt.mode==="0444"&&rt.archive_mode===null&&rt.crc32===null&&rt.full_archive_member===null);
  ck("runtime exact executed-plan output",rt.archive_suffix===plan.paths.provider_work_children.original637+"/"+plan.providers[0].runtime_archive.relative&&rt.bytes===plan.providers[0].runtime_archive.bytes&&rt.sha256===plan.providers[0].runtime_archive.sha256);
  ck("643 total bodies and797592987 bytes",spec.opened_member_body_limit===643&&spec.selected_total_bytes===total+rt.bytes&&total+rt.bytes===797592987);
  ck("explicit full-archive cap",guards.max_archive_expanded_bytes===artifact.size_in_bytes&&guards.max_archive_expanded_bytes===1055085114);
  ck("10000/64MiB literal guards",guards.max_archive_members===10000&&guards.max_accepted_source_or_object_member_bytes===67108864);
  ck("runtime exact exception",guards.runtime_archive_exact_size_exception===560416578);
  ck("disk free exact1919786965",guards.transport_disk_free_minimum_bytes===artifact.size_in_bytes+total+rt.bytes+67108864&&guards.transport_disk_free_minimum_bytes===1919786965);
  for(const k of Object.keys(oldSpec.guards).filter(k=>!["max_archive_expanded_bytes","transport_disk_free_minimum_bytes"].includes(k)))ck("literal transport guard "+k,eq(guards[k],oldSpec.guards[k]));
  ck("native resource guards unchanged",eq(spec.explicit_transport_bound_delta.proof_guards,oldSpec.explicit_transport_bound_delta.proof_guards)&&eq(authz.native_resources,acc.resources));
  ck("explicit transport authority exact",authz.enclosing_artifact_id===artifact.id&&authz.max_archive_expanded_bytes===artifact.size_in_bytes&&authz.minimum_free_bytes===guards.transport_disk_free_minimum_bytes&&authz.original_selected_bytes===spec.selected_total_bytes);
  ck("actual upload compression0 and hidden",wf.includes("          compression-level: 0\n")&&wf.includes("          include-hidden-files: true\n")&&wf.includes("        if: always()\n"));
  ck("actual main root retained",wf.includes("            $"+"{{ runner.temp }}/p196_native639_opening_rows_remaining\n"));
  ck("actual runtime root retained",wf.includes("            $"+"{{ runner.temp }}/p196_native639_original637_copy320\n"));
  ck("actual one enclosing ZIP exclusion",wf.split("\n").filter(l=>l.trim().startsWith("!")).length===1&&wf.includes("!$"+"{{ runner.temp }}/p196_native639_original637_copy320/P196_Original637_52046888282.zip"));
  const con=J("consumer_contract.json"),receipt=con.receipt_expected;
  const er={schema:"p196-original639-selected321-byte-copy-receipt/v1",status:"PASS_BYTE_COPY_ORIGINAL639_SELECTED321_AND_RUNTIME_ONLY",provider_authority_count:655,artifact_id:17955377833,artifact_run_id:52059354202,artifact_head:acc.original_candidate,expected_zip_sha256:spec.artifact.sha256,expected_zip_bytes:1055085114,core655_sha256:H.id(F["core655.json"]).sha256,copy_spec_sha256:H.id(F["copy639_spec.json"]).sha256,historical_downloader_sha256:H.id(F["historical_inventory_downloader.py"]).sha256,download_attempts:1,copied_pairs:321,copied_source_files:321,copied_object_files:321,copied_runtime_archives:1,selected_pair_bytes:237176409,selected_bytes:797592987,opened_archive_member_bodies:643,archive_prefix_previously_observed:false,new_acceptance_claim:false,original639_gate_or_intake_reexecuted:false,ready_for_new_proof_gate:false,prior_authority_reused_without_reassessment:true,actual_zip_sha256:spec.artifact.sha256,download_status:"DOWNLOADED_EXACT_ZIP"};
  ck("all exact consumer receipt fields",eq(receipt,er));
  ck("nested emitted pair hashes",con.pair_hashes_are_nested===true&&con.flat_source_object_hashes_in_emitted_pair===false);
  ck("complete runtime interface",eq(con.runtime_archive,rt));
  ck("exact emitted filenames/schema key",con.receipt_file==="copy639_receipt.json"&&con.members_file==="selected321_members.json"&&con.members_sha256_field==="selected321_manifest_sha256");
  const required=[
    "MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES","MAX_MEMBER = 64 * 1024 * 1024",
    'require(len(infos) <= 10000, "Archive member count cap")','expanded += info.file_size',
    'require(expanded <= MAX_ARCHIVE_EXPANDED, "Archive expanded-byte cap")',
    'require(len(matches) == 1, "Reviewed original-work suffix must be unique")',
    'require(current_prefix == prefix, "All selected members need one archive prefix")',
    'require(len(resolved) == 643, "Resolved selected-member count")',
    'with archive.open(info, "r") as source, destination.open("xb") as out:',
    'destination.chmod(0o444)','require(file_sha(destination) == expected["sha256"], "Written bytes differ")',
    'receipt["opened_archive_member_bodies"] <= 643','receipt["selected_pair_bytes"] <= PAIR_BYTES',
    'require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")',
    '(work / "selected321_members.partial.json").write_bytes(encoded(copied))',
    '(work / "copy639_receipt.json").write_bytes(encoded(receipt))',
    'return_code = 2','work.mkdir(mode=0o700)','not part.is_symlink()','sys.dont_write_bytecode = True',
    'str(path) == body','not (info.flag_bits & 1)','stat.S_IFREG, stat.S_IFDIR',
    'require(work != packet and packet not in work.parents and work not in packet.parents',
    'require(not work.exists() and work.parent.is_dir(), "Work directory must be fresh")',
    'receipt["download_attempts"] = 1','require(not download.exists() and not download.with_suffix(".download").exists()',
    'runtime=True','cap = RUNTIME_BYTES if runtime else MAX_MEMBER',
    'require(status == "DOWNLOADED_EXACT_ZIP", "Unexpected fresh-copy status")'
  ];
  for(const s of required)ck("exact execution guard "+s,src.includes(s));
  ck("one selected body-open site",(src.match(/archive\.open\(/g)||[]).length===1);
  ck("one downloader call",(src.match(/module\.download_artifact\(/g)||[]).length===1);
  ck("one enclosing ZIP directory open",(src.match(/zipfile\.ZipFile\(/g)||[]).length===1);
  ck("no extraction API",!/\.(extract|extractall)\(/.test(src));
  ck("no subprocess/eval/exec code",!/\bsubprocess\b|\bos\.system\b|\beval\(|\bexec\(/.test(src));
  ck("token/error privacy literal",get(nf,"safe_error")===get(of,"safe_error")&&!/receipt\[[^\n]*token|print\(token|traceback|exc_info/.test(src.split("\n").filter(l=>!l.trimStart().startsWith("#")).join("\n")));
  for(const n of con.zero_counters)ck("literal zero counter "+n,src.includes('"'+n+'": 0'));
  ck("nine exact zero counters",con.zero_counters.length===9);
  ck("unobserved prefix/mode/CRC explicit",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false&&spec.member_identity.archive_modes_observed===false);
  ck("only provider/downloader future ASTs",eq(inputs.python_asts,["copy_original639_selected321.py","historical_inventory_downloader.py"]));
  return {schema:"p196-original639-selected321-cap-recovery-validation/v1",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),all_checks:checks,evidence};
}