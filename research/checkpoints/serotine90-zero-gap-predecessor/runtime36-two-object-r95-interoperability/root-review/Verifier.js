function verifyRootInteropComponent(input){
 const U=new Function(input.byte_utility+";return P196RawDataBytes;")();
 const checks=[];const check=(name,ok)=>{checks.push({name,status:ok?"PASS":"FAIL"});if(!ok)throw Error(name);};
 const pin=r=>({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
 const same=(a,b)=>U.equalLosslessValues(a,b);const id=s=>pin(U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)));
 const fs=new Map(input.files.map(f=>[f.relative,f]));const body=p=>fs.get(p).body;const data=p=>U.parseLosslessJSON(body(p)).value;
 check("17 distinct complete selected files",fs.size===17&&input.files.length===17);
 for(const f of input.files)check("selected complete byte identity "+f.relative,same(id(f.body),pin(f.record)));
 const s=data("interop-spec.json"),root=data("parent/root-admission.json"),raw=data("parent/continuation-acceptance.json"),peer=data("parent/independent-review.json"),binding=data("run-binding.inactive.json"),code=body("interoperability.py"),hand=data("provenance/R95InteroperabilityInputs.json");
 for(const [path,sha] of [["parent/root-admission.json","d06efefc91a98e9d7b1c8c749182c71212160a20"],["parent/continuation-acceptance.json","d9150bd2476f080b2cbd1aa45779fafe9cc1790b"],["parent/independent-review.json","83e03790f12e871829dafa96089164fc71929158"],["interop-spec.json","adaac70c5e7033e8f1205ea77e8afc17f5996043"],["interoperability.py","0259b6b7be728c7d28f54e14c0af3c89dca3f99c"]])check("Root-known original authority "+path,id(body(path)).git_blob===sha);
 const parent=s.admitted_parent;
 for(const [key,value] of Object.entries({source_commit:"103f220a8b01f6adac22aab770041b0fb2965356",base_commit:"aef991d88fea5717eea4c0caec130141e3aef7d3",run_id:52043087589,job_id:160916187701,attempt:1})){check("actual317 three-way execution "+key,raw[key]===value&&root[key]===value&&parent[key]===value&&peer.original_execution[key]===value);}
 check("actual317 full60 exact same context",same(root.retained_context,peer.final60_context)&&same(root.retained_context,Object.fromEntries(Object.entries(raw.final_context_records).map(([p,r])=>[p,pin(r)]))));
 check("known current carrier identity",parent.artifact_id===17949691791&&parent.carrier_record.bytes===4717784413&&parent.carrier_record.sha256==="c97b4bc39b15e922df9d847a141620c3e84dd252813e55c384ecc8c297d75d79");
 check("actual carrier binding",pin(parent.carrier_binding_record).git_blob==="1e013147edc41c8c3a235ac1ab647c87609a3cf6"&&parent.carrier_binding_record.bytes===212644);
 check("old25 preserved new27 bounded",s.counts.retained_parent_objects===25&&s.counts.retained_parent_context_files===60&&s.counts.final_objects===27&&s.counts.final_context_files===68);
 check("two replays two full audits no compile",s.counts.source_compiles===0&&s.counts.object_replays===2&&s.counts.full_audit_files===2&&s.counts.native_stages===4&&s.counts.full_endpoints===8&&s.counts.explicit_arguments===68&&s.counts.dependency_replays===0&&s.mathematical_credit===0);
 const seen=new Set(Object.keys(root.fresh_modules));let total=0,arity=0;
 const baseModules=new Map(Object.entries(root.retained_context).filter(([p])=>p.endsWith(".lean")&&!p.startsWith("ImportedAudits/")).map(([p,r])=>[p.slice(0,-5).replaceAll("/","."),r]));
 for(const dep of hand.source_comparison.slice(0,5))check("actual source supplier remains exact "+dep.module,same(pin(dep.identity),pin(baseModules.get(dep.module))));
 for(const t of s.targets){
  check("candidate disjoint from retained25 "+t.module,!(t.context_object in root.retained_context));
  const src=body(t.source.path),audit=body(t.audit.path);
  check("native unchanged source "+t.module,same(id(src),pin(t.source)));
  check("native corrected audit "+t.module,same(id(audit),pin(t.audit))&&same(pin(t.audit),pin(hand.audit_correspondence.find(r=>r.module===t.module).native)));
  const imports=[...src.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  check("actual imports "+t.module,same(imports,t.imports));
  for(const dep of t.imports)check("all project imports already present "+t.module+" -> "+dep,baseModules.has(dep)||seen.has(dep));
  const capsule=data(t.capsule.path),members=new Map(capsule.files.map(f=>[f.path,f]));
  for(const payload of t.payload_members){const original=members.get(payload.path);check("original payload present "+payload.path,original&&original.encoding==="base64");const bytes=U.decodeCanonicalBase64(original.content,U.LIMITS.logical_record_bytes);check("complete original accepted payload "+payload.path,same(pin(U.rawIdentity(bytes)),pin(payload.identity))&&U.rawIdentity(bytes).bytes===original.identity.bytes&&U.rawIdentity(bytes).sha256===original.identity.sha256);}
  for(const st of t.full_statements){check("whole public statement occurs once "+st.endpoint,src.split(st.public_header).length===2);check("whole full audit occurs once "+st.endpoint,audit.split(st.full_header+":= by").length===2);check("audit calls literal endpoint "+st.endpoint,audit.includes(st.endpoint.split(".").pop()));total++;arity+=st.explicit_arguments;}
  check("standard axiom observations only "+t.module,Object.values(t.expected_axioms).every(xs=>xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
  seen.add(t.module);
 }
 check("eight full endpoints 68 arguments",total===8&&arity===68);
 check("future identities are not invented",Object.values(s.future_current_execution).every(v=>v===null));
 check("inactive binding remains inactive",binding.state!=="ROOT_BOUND_SUCCESSFUL25_PARENT_FOR_INTEROPERABILITY"&&binding.source_commit===null&&binding.run_id===null&&binding.job_id===null);
 check("native stages reject source compile",code.includes('require(kind in ("replay", "audit"), "No source compilation is supported")')&&!code.includes("self.compile("));
 check("actual parent authentication before compiler",code.indexOf("        self.prepare()")<code.indexOf('        self.compiler_observation("before-native")'));
 check("all same context bytes survive each stage",code.includes('require(after == before, "Replay/full audit changed any context byte or stat")'));
 check("raw originals mandatory on each attempted stage",code.includes('self.export("stage", name)')&&code.includes("not self.raw_exporter.missing_members"));
 check("failure retains exact partial receipts",code.includes('"present_objects_are_not_acceptance": True')&&code.includes('"FAILED_NO_COMPLETE_INTEROPERABILITY_ACCEPTANCE"'));
 check("native compatibility is never inferred from matching tools",s.incompatibility_policy&&hand.runtime_comparison.standard_library_full_byte_interchangeability_established===false);
 return {schema:"p196-root179-two-object-interop-focused-source-review-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,parent_admission:"d06efefc91a98e9d7b1c8c749182c71212160a20",selected_controller:"0259b6b7be728c7d28f54e14c0af3c89dca3f99c",selected_spec:"adaac70c5e7033e8f1205ea77e8afc17f5996043",actual_native_interoperability:false,provider_acquisitions:0,python_ast_execution:false,mathematical_credit:0,qualification:"This is independent static/data review. The exact four real processes remain necessary in the authenticated R95 context."};
}