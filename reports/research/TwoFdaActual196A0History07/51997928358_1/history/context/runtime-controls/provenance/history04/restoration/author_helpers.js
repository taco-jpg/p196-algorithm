function(input,pinOf,makeDelta,applyDelta){
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p3=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes});
 const ck=(id,pass,detail)=>out.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const objs={};for(const[k,v]of Object.entries(input)){if(v&&typeof v.raw==="string"){ck("identity:"+k,eq(p3(pinOf(v.raw)),p3(v.pin)));if(/^\s*[\[{]/.test(v.raw))objs[k]=JSON.parse(v.raw);}}
 const old=objs.old_manifest,m=objs.manifest,ro=objs.old_registry,r=objs.registry,mo=objs.old_metadata,meta=objs.metadata,root=objs.root,packet=objs.packet,d=objs.source_delta;
 const before=input.old_helper.raw,after=input.helper.raw;
 const spans=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((x,i)=>[x[1],s.slice(x.index,a[i+1]?.index??s.length)]));};
 const bs=spans(before),as=spans(after);
 ck("functions.count",Object.keys(bs).length===28&&eq(Object.keys(bs),Object.keys(as)));
 let work=before,shift=0;
 for(const x of d.changed_full_spans){ck("span.old:"+x.id,before.slice(x.start,x.end)===x.before);ck("span.offset:"+x.id,x.original_offset===x.start&&x.sequential_final_offset===x.start+shift);const j=x.start+shift;ck("span.current:"+x.id,work.slice(j,j+x.before.length)===x.before);work=work.slice(0,j)+x.after+work.slice(j+x.before.length);shift+=x.after.length-x.before.length;}
 ck("full.forward",work===after);
 for(const x of [...d.changed_full_spans].reverse()){const j=x.sequential_final_offset;ck("span.reverse:"+x.id,work.slice(j,j+x.after.length)===x.after);work=work.slice(0,j)+x.before+work.slice(j+x.after.length);}
 ck("full.reverse",work===before);
 ck("source.delta.ids",eq(d.changed_full_spans.map(x=>x.id),["header_constants_and_description","validate_added_root_authority","collect_historical_members","hydrate"]));
 for(const n of d.unchanged_functions)ck("unchanged.function:"+n,bs[n]===as[n]);
 ck("unchanged.count",d.unchanged_functions.length===25);
 ck("fine.edit.count",d.fine_grained_edits.length===37);
 const counts={MANIFEST_BYTES:input.manifest.pin.bytes,REGISTRY_BYTES:input.registry.pin.bytes,INPUT_PAIRS:140,INPUT_MEMBERS:280,TOTAL_RAW_MEMBER_BYTES:73743076,BASE_INPUT_PAIRS:136,BASE_INPUT_MEMBERS:272,BASE_TOTAL_RAW_MEMBER_BYTES:66087263,PACKET_BYTES:14777717,MAX_TOTAL_FETCH_BYTES:38913750};
 for(const[k,v]of Object.entries(counts))ck("constant:"+k,after.includes(k+"="+v+"\n"));
 for(const[k,v]of Object.entries({MANIFEST_SHA:input.manifest.pin.sha256,REGISTRY_SHA:input.registry.pin.sha256,MANIFEST_BLOB:input.manifest.pin.blob,REGISTRY_BLOB:input.registry.pin.blob}))ck("pin.constant:"+k,after.includes(k+'="'+v+'"\n'));
 const md=makeDelta(input.old_manifest.raw,input.manifest.raw);
 ck("manifest.delta.forward",applyDelta(input.old_manifest.raw,md,false)===input.manifest.raw);
 ck("manifest.delta.reverse",applyDelta(input.manifest.raw,md,true)===input.old_manifest.raw);
 ck("baseline139.manifest",eq(m.baseline139.manifest,p3(input.old_manifest.pin)));
 ck("baseline139.registry",eq(m.baseline139.registry,p3(input.old_registry.pin)));
 ck("baseline139.metadata",eq(m.baseline139.module_map,p3(input.old_metadata.pin)));
 ck("baseline139.helper",eq(m.baseline139.helper,p3(input.old_helper.pin)));
 ck("base136.exact",eq(m.base136,old.base136));ck("actual6.exact",eq(m.actual6_catalog,old.actual6_catalog));
 for(let i=0;i<3;i++)ck("old.added.record:"+i,eq(m.added_original_pairs[i],old.added_original_pairs[i]));
 ck("old.member.authority.exact",eq(m.original_member_copy_audit,old.original_member_copy_audit));
 ck("base.transport.exact",eq(m.transport_policy,old.transport_policy));
 for(let i=0;i<302;i++)ck("fetch.inherited:"+i,i===293?eq(p3(m.fetch_catalog[i]),p3(input.metadata.pin)):eq(m.fetch_catalog[i],old.fetch_catalog[i]));
 ck("fetch.count",m.fetch_catalog.length===304&&new Set(m.fetch_catalog.map(x=>x.blob)).size===304);
 ck("fetch.total",m.fetch_catalog.reduce((a,x)=>a+x.bytes,0)===38913750&&m.limits.total_exact_fetch_bytes===38913750);
 ck("fetch.maximum",m.fetch_catalog.every(x=>x.bytes>0&&x.bytes<=2097152&&(!Object.hasOwn(x,"mode")||x.mode===292)));
 ck("fetch.current.root",eq(p3(m.fetch_catalog[302]),p3(input.root.pin)));
 ck("fetch.current.packet",eq(p3(m.fetch_catalog[303]),p3(input.packet.pin)));
 ck("registry.count",r.count===140&&r.pairs.length===140);
 ck("metadata.count",Object.keys(meta.modules).length===140&&meta.counts.pairs===140&&meta.counts.members===280);
 for(let i=0;i<139;i++){ck("registry.inherited:"+i,eq(r.pairs[i],ro.pairs[i]));const n=Object.keys(mo.modules)[i];ck("metadata.inherited:"+n,eq(meta.modules[n],mo.modules[n])&&Object.keys(meta.modules)[i]===n);}
 const names=r.pairs.map(x=>x.module),positions=Object.fromEntries(names.map((x,i)=>[x,i]));
 ck("names.exact",eq(names,m.topological_order)&&eq(names,Object.keys(meta.modules)));
 ck("metadata.registry",eq(p3(meta.registry),p3(input.registry.pin))&&meta.registry.mode===292);
 ck("new.counts",eq(meta.counts,{pairs:140,members:280,raw_member_bytes:73743076,base_pairs:136,base_members:272,base_raw_bytes:66087263,added_pairs:4,added_members:8,added_raw_bytes:7655813,accepted_project_edges:231}));
 let sb=0,ob=0;const edges=[];
 for(const n of names){const row=meta.modules[n];sb+=row.source_bytes;ob+=row.object_bytes;ck("module.identity:"+n,row.source_sha256===r.pairs[positions[n]].source_sha256&&row.object_sha256===r.pairs[positions[n]].object_sha256&&row.new_compilation===false);for(const dep of row.imports)if(dep!=="Std"){edges.push({from:n,to:dep});ck("edge:"+n+"->"+dep,dep in positions&&positions[dep]<positions[n]);}}
 ck("raw.total",sb===1274244&&ob===72468832&&sb+ob===73743076);
 ck("edge.total",edges.length===231&&eq(edges,meta.accepted_project_edges)&&m.accepted_project_edges===231);
 ck("partition",eq(m.transport_partition,{existing_exporter04:6,original_recovery01:61,original_recovery02:69,root_admitted_actual196_originals:4}));
 ck("input.scope",m.input_pairs===140&&m.input_members===280&&m.input_raw_bytes===73743076);
 ck("requirements",Object.values(m.requirements).every(v=>v===true));
 ck("no.hydration",m.hydration_invoked===false);
 const b=m.added_original_pairs[3],c=b.original_context,p=b.original_complete_pair,n=b.module;
 ck("added.name",n==="P196.Actual196OverflowPredecessor"&&b.label==="Predecessor");
 ck("added.registry",eq(b.registry_pair,r.pairs[139]));ck("added.metadata",eq(b.accepted_metadata_record,meta.modules[n]));
 ck("added.root",eq(p3(b.root_admission),p3(input.root.pin)));
 ck("added.raw.authority",eq(p3(b.original_record_text_authority),p3(input.raw_authority.pin)));
 ck("root.schema",root.schema==="p196-history03-root-original-predecessor-admission-v1"&&root.schema===b.root_admission_schema);
 ck("root.status",root.status==="ADMITTED_ORIGINAL_STRICT_SAME_OBJECT_REPLAY_FOUR_PRINTS"&&root.status===b.root_admission_status);
 ck("root.scope",root.module===n&&root.decimal196_resolved===false);
 ck("root.checks",eq(root.root_checks,{data:50,manual:4,total:54,raw_records:19,raw_bytes:2021537}));
 ck("root.execution",eq(root.execution,{new_proof_invocations:0,new_replays:0,old_object_decodes:0,new_object_raw_verifications:1,original_reruns:0}));
 ck("root.original",root.original.source_commit===c.source_commit&&String(root.original.run_id)===c.run_id&&String(root.original.attempt)===c.run_attempt&&c.run_id==="51943899069"&&c.run_attempt==="1"&&root.original.final_report===b.original_report_commit);
 ck("root.whole.failure",eq(root.original.whole_outcome,{completed_pairs:1,printed_endpoints:4,failed_targets:["P196.Actual196AZeroInterior","P196.Actual196AZeroEarlierClock"],blocked_targets:6,conclusion:"failure"}));
 ck("root.compact",eq(root.evidence.compact,p3(input.compact.pin))&&eq(root.evidence.compact,p3(b.original_complete_prefix)));
 ck("root.raw.check",eq(root.evidence.raw_verification,p3(input.raw_authority.pin)));
 ck("root.endpoints",eq(root.endpoints,p.endpoints)&&root.endpoints.length===4);
 ck("root.axioms",eq(root.standard_axioms_only,["propext","Classical.choice","Quot.sound"])&&eq(Object.fromEntries(root.endpoints.map(x=>[x,root.standard_axioms_only])),p.axioms));
 ck("original.stages",eq(p.stages.map(x=>x.name),["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0"])&&p.stages.every(x=>x.exit_code===0));
 ck("original.context",c.accepted_input_count===139&&c.captured_endpoint_count===4&&c.original_master_status==="failed"&&c.original_process_returncode===1&&eq(c.captured_complete_targets,[n])&&eq(c.original_completed_targets,[n]));
 ck("original.blocked",eq(c.original_blocked_targets,["P196.Actual196OverflowSkewNine","P196.Actual196AZeroFirstOddNine","P196.Actual196AZeroAlternatingRise","P196.Actual196AZeroOnsetTenExclusion","P196.Actual196AZeroOnsetTwelveExclusion"]));
 ck("original.no.claim",c.acceptance_claimed===false&&c.accepted_dependency_payloads_embedded===false&&c.original_master_was_not_rewritten===true&&c.terminal_or_missing_outcomes_were_not_synthesized===true&&eq(c.unaccepted_object_inventory,{}));
 ck("packet.scope",packet.schema==="p196.actual196-a0-history140.original-pair-portable.v1"&&packet.module===n&&packet.record_count===2&&packet.raw_source_object_bytes===1445189);
 ck("packet.no.decode",packet.compressed_data_texts_preserved===true&&packet.source_object_raw_bytes_decoded_here===0&&packet.proof_invocations===0&&packet.accepted_rebuilds===0&&packet.new_admissions===0&&b.preparation_raw_decode===false);
 ck("packet.authority",eq(packet.original_complete_prefix,b.original_complete_prefix)&&eq(packet.root_admission,b.root_admission)&&eq(packet.original_context,c)&&eq(packet.original_complete_pair,p));
 for(const kind of ["source","object"]){const rec=packet.records[kind],rb=b.record_bindings[kind],enc=JSON.parse(rec.raw_record_text),slice=rb.original_character_slice;
  ck("record.binding:"+kind,eq(Object.fromEntries(Object.entries(rec).filter(([k])=>k!=="raw_record_text")),rb));
  ck("record.pin:"+kind,eq(pinOf(rec.raw_record_text),rb.record_text));
  ck("record.original.text:"+kind,input.compact.raw.slice(slice.start,slice.end_exclusive)===rec.raw_record_text);
  ck("record.encoded.identity:"+kind,enc.bytes===rb.raw.bytes&&enc.sha256===rb.raw.sha256&&enc.encoding==="zlib+base64"&&eq(Object.keys(enc).sort(),["bytes","data","encoding","sha256"]));
  ck("record.stream.identity:"+kind,enc.data.length===rb.compressed_base64_characters&&pinOf(enc.data).sha256===rb.compressed_base64_text_sha256);
  ck("record.root.identity:"+kind,eq(p3(root[kind]),rb.raw)&&p[kind+"_sha256"]===root[kind].sha256);
  ck("record.metadata.identity:"+kind,eq(p3(meta.modules[n][kind+"_record"]),rb.raw)&&meta.modules[n][kind+"_bytes"]===rb.raw.bytes&&meta.modules[n][kind+"_sha256"]===rb.raw.sha256);
  ck("record.paths:"+kind,p[kind+"_path"]===rb.original_path&&rb.original_path==="gate/payload/"+rb.destination&&meta.modules[n][kind]===rb.destination);
 }
 ck("original.raw.sum",b.record_bindings.source.raw.bytes+b.record_bindings.object.raw.bytes===1445189&&m.input_raw_bytes-old.input_raw_bytes===1445189);
 const code=[
 ["explicit.optimization.guard",'if not __debug__:\n        raise RuntimeError("Assertions must remain enabled")'],
 ["four.argument.entry","def hydrate(manifest_path,registry_path,destination,receipt_path):"],
 ["shared.transport",'transport={"retry_deadline":None,"retry_count":0,"diagnostics":[]}'],
 ["shared.get",'cache[key]=fetch_blob(pin,transport)'],
 ["catalog.exhaustion","assert set(cache)==set(allowed) and fetched_bytes==MAX_TOTAL_FETCH_BYTES"],
 ["validation.before.create","bodies,pins,expected,fingerprints,archive_evidence,added_originals=collect_historical_members(manifest,registry,get)"],
 ["runtime.raw.validation",'body=check_pin(bounded_decode(encoded,"zlib+base64"),selected["raw"])'],
 ["runtime.source.imports",'assert imports==binding["imports"]==binding["accepted_metadata_record"]["imports"]'],
 ["result.member.list",'"dependency_pairs":INPUT_PAIRS,"members":bindings,"member_count":INPUT_MEMBERS'],
 ["result.zero.proofs",'"raw_member_bytes":total,"proof_invocations":0,"accepted_proof_rebuilds":0'],
 ["result.retry.limit",'assert 0<=transport["retry_count"]<=3 and len(transport["diagnostics"])<=4'],
 ["old.actual6.selected",'assert manifest["actual6_catalog"]["selected_modules"]==added_names[:3]']
 ];
 for(const[id,t]of code)ck("source.guard:"+id,after.includes(t));
 ck("write.after.all.validation",after.indexOf("destination.mkdir(mode=0o700)")>after.indexOf("bodies,pins,expected,fingerprints,archive_evidence,added_originals=collect_historical_members(manifest,registry,get)"));
 ck("no.new.process.api",!/\b(?:subprocess|Popen|os\.system|exec|eval|compile|importlib)\s*[(.]/.test(after));
 return{schema:"p196.actual196-history04-restoration.author-data-audit.v1",status:out.every(x=>x.pass)?"PASS_DATA_ONLY":"FINDINGS",checks:out.length,passed:out.filter(x=>x.pass).length,findings:out.filter(x=>!x.pass),records:out,manifest_delta:md,scope:{input_pairs:140,members:280,raw_member_bytes:73743076,new_pair_raw_bytes:1445189,unique_fetches:304,source_full_spans:4,literal_edits:37,unchanged_functions:25,original_raw_decode:0,old_object_decode:0,helper_invocation:0,proof_invocation:0,accepted_rebuild:0}};
}
