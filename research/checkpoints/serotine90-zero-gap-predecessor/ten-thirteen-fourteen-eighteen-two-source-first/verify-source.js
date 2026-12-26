function verifyTwoSourceSubset(I) {
  const U=Function(I.byte_utility_source+"\nreturn P196RawDataBytes;")();
  const exactObjectValue=Function(I.exact_object_value_code+"\nreturn exactObjectValue;")();
  const id=s=>U.rawIdentity(U.utf8Encode(s)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[];function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error("FAILED: "+name);}
  const records=Object.fromEntries(I.documents.map(r=>[r.key,r]));
  const D=Object.fromEntries(I.documents.map(r=>[r.key,r.key==="notes"?r.body:JSON.parse(r.body)]));
  const F="P196.Foundations.LychrelDigitSums";
  const roots=D.copies.rows.map(r=>r.module);
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const occurrences=(s,x)=>x? s.split(x).length-1:0;
  const closure=(rr)=>{const done=new Set(),active=new Set(),edges=[];function visit(m){if(done.has(m))return;if(active.has(m))throw Error("cycle");if(typeof I.all_sources[m]!=="string")throw Error("missing source "+m);active.add(m);for(const n of imports(I.all_sources[m]))if(n.startsWith("P196.")){edges.push([m,n]);visit(n);}active.delete(m);done.add(m);}for(const m of rr)visit(m);return {nodes:[...done].sort(),edges:edges.sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)))};};
  check("byte utility immutable source",id(I.byte_utility_source).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  check("exact selected source identities",same(D.copies.rows.map(r=>r.source_git_blob),["5cd13eac750431f537675684831466c226b25506","210ae1c68db4f26908094d3a831105f7bab9fb85"]));
  check("selected2/full6/51 exact arities",D.copies.rows.length===2&&D.api.endpoints.length===6&&same(D.api.endpoints.map(e=>e.argument_count),[8,8,8,8,10,9])&&D.api.endpoints.reduce((s,e)=>s+e.argument_count,0)===51);
  check("original API projection literal",same(D.api.modules,I.original_api.modules.slice(0,2))&&same(D.api.endpoints,I.original_api.endpoints.filter(e=>roots.includes(e.module)))&&Object.keys(D.api.support_definitions).length===3&&Object.entries(D.api.support_definitions).every(([k,v])=>v===I.original_api.support_definitions[k]));
  check("original complete type projection literal",same(D.types.endpoints,I.original_types.endpoints.filter(e=>roots.includes(e.module)))&&same(D.types.support_definitions,D.api.support_definitions));
  for(const r of D.copies.rows){
    const o=I.original_rows.find(x=>x.module===r.module),a=D.audits.rows.find(x=>x.module===r.module);
    check("unchanged source "+r.module,o.body===r.source_body&&I.all_sources[r.module]===r.source_body&&id(r.source_body).computed_git_blob===r.source_git_blob&&id(r.source_body).bytes===r.source_bytes);
    check("unchanged full audit "+r.module,o.audit===r.audit_body&&id(r.audit_body).computed_git_blob===r.audit_git_blob&&id(r.audit_body).bytes===r.audit_bytes&&a.body===r.audit_body);
    check("exact direct imports "+r.module,same(imports(r.source_body),r.imports)&&same(imports(r.audit_body),[r.module]));
    const ee=D.api.endpoints.filter(e=>e.module===r.module);
    check("public inventory complete "+r.module,(r.source_body.match(/^theorem /gm)||[]).length===ee.length&&(r.source_body.match(/^#print axioms /gm)||[]).length===ee.length&&(r.audit_body.match(/^example\b/gm)||[]).length===ee.length);
    check("audit inputs complete "+r.module,same(a.full_example_headers,ee.map(e=>e.header.replace(/^theorem \S+/,"example")))&&same(a.endpoints,ee.map(e=>e.declaration))&&same(a.explicit_arguments,ee.map(e=>e.argument_count)));
    for(const e of ee){
      check("full source boundary "+e.declaration,typeof e.header==="string"&&e.header.length>20&&e.proof_boundary===e.header+" := by"&&occurrences(r.source_body,e.proof_boundary)===1&&e.argument_count===e.arguments.length&&e.header.endsWith(e.result));
      const h=e.header.replace(/^theorem \S+/,"example")+" := by";
      const call=" exact "+e.declaration+" "+e.arguments.join(" ");
      check("full direct imported application "+e.declaration,occurrences(r.audit_body,h)===1&&occurrences(r.audit_body.replace(/\s+/g," "),call)===1);
    }
  }
  for(const [name,body]of Object.entries(D.api.support_definitions))check("nonempty complete support "+name,typeof body==="string"&&body.length>20&&D.copies.rows[0].source_body.includes(body));
  const C=closure(roots);
  check("actual three-node closure",same(C.nodes,[F,...roots].sort())&&C.edges.length===2&&same(C.edges,[...D.graph.edges].sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)))));
  check("exact source-derived graph nodes",same(D.graph.nodes.map(n=>n.module).sort(),C.nodes)&&D.graph.nodes.every(n=>id(I.all_sources[n.module]).computed_git_blob===n.source_git_blob&&id(I.all_sources[n.module]).bytes===n.source_bytes&&same(imports(I.all_sources[n.module]),n.direct_imports)));
  check("no Agent104 or R134 selected dependency",C.nodes.every(m=>!m.includes("Agent104")&&!m.includes("Research82")&&!m.includes("Research134")));
  const attachment=I.original_rows[2].module,AC=closure([attachment]);
  check("excluded attachment retains actual19-node graph",AC.nodes.length===19&&same(AC.nodes,[...D.subsetAnalysis.excluded_10131418_attachment.actual_closure.modules].sort()));
  const agent104=AC.nodes.filter(m=>m.includes("Agent104P620Witness"));
  check("all three Agent104 routes remain attachment-only",agent104.length===3&&agent104.every(m=>!C.nodes.includes(m))&&same(agent104.sort(),[...D.subsetAnalysis.excluded_10131418_attachment.unresolved_agent104_modules].sort()));
  check("attachment real import edge preserved",imports(I.all_sources[attachment]).includes(D.subsetAnalysis.excluded_10131418_attachment.dependency_entry_path[1]));
  const opt=D.subsetAnalysis.optional_r134_independent_1041418,OC=closure([opt.module]),orow=I.original104_rows.find(r=>r.module===opt.module);
  check("1041418 generic actual Foundation-only",same(OC.nodes,[F,opt.module].sort())&&same(OC.edges,[[opt.module,F]])&&id(orow.body).computed_git_blob===opt.source_git_blob&&orow.source_bytes===opt.source_bytes);
  check("1041418 generic full3/29 literal audit",opt.public.length===3&&same(opt.public.map(e=>e.arity),[8,8,13])&&opt.public.reduce((s,e)=>s+e.arity,0)===29&&id(orow.audit).computed_git_blob===opt.audit_git_blob&&opt.public.every(e=>orow.body.includes(e.header+" := by")&&orow.audit.includes(e.header.replace(/^theorem \S+/,"example")+" := by")));
  check("1041418 generic remains unselected",opt.selected_in_this_packet===false&&!roots.includes(opt.module)&&D.contract.optional_1041418_generic_selected===false);
  const num=D.subsetAnalysis.r134_dependent_1041418_numeric,NC=closure([num.module]);
  check("1041418 numeric real R134 edge",NC.nodes.length===5&&same(NC.nodes,[...num.actual_closure.modules].sort())&&imports(I.all_sources[num.module]).includes(num.required_existing_supplier)&&id(I.all_sources[num.required_existing_supplier]).computed_git_blob===num.supplier_source);
  const S=JSON.parse(I.original239.spec_raw),M=JSON.parse(I.original239.manifest_raw),V=JSON.parse(I.original239.verification_raw),A=JSON.parse(I.original239.full_audits_raw),FI=D.foundationInput;
  check("original239 spec immutable",id(I.original239.spec_raw).computed_git_blob==="e3a7e73d41d84b9044ed06af91cbd91bd7c4773d");
  check("actual239 manifest immutable",id(I.original239.manifest_raw).computed_git_blob==="527ec830e379d11f4ceedc1659ff426e13fd88e0");
  check("actual239 canonical report immutable",id(I.original239.verification_raw).computed_git_blob==="a30724860f17b056743485e02943c2986f4a894a");
  check("actual239 imported report immutable",id(I.original239.full_audits_raw).computed_git_blob==="f39eb381bcf1eb797dac5371f6213021b762a499");
  check("original239 accepted63/441 scope",S.all_parent_modules.length===63&&Object.keys(S.all_parent_keys).length===63&&Object.keys(S.owner_pins).length===25&&Object.keys(A.all441_product_fingerprints_before).length===441&&Object.keys(A.all441_product_fingerprints_after).length===441);
  check("exact Foundation original239 key",S.all_parent_modules.includes(F)&&S.all_parent_keys[F]===FI.module_key&&M.accepted_dependencies[F]===FI.module_key&&FI.module_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
  check("R134 outside original239 accepted set",!S.all_parent_modules.includes(num.required_existing_supplier)&&num.supplier_in_original239===false);
  check("Foundation source retained and source-bound",FI.source_body===I.all_sources[F]&&id(FI.source_body).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&id(FI.source_body).sha256===V.source_modules_sha256[F]&&same(imports(FI.source_body),["Std"]));
  check("original toolchain identical",V.toolchain===FI.toolchain&&V.compiler_version===FI.compiler_version&&FI.toolchain==="leanprover/lean4:v4.19.0");
  check("historical verified status qualified",V.status==="passed"&&A.status==="ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"&&FI.parent.whole_accepted_modules===63&&FI.parent.whole_accepted_products===441);
  const before=exactObjectValue(I.original239.full_audits_raw,"all441_product_fingerprints_before"),after=exactObjectValue(I.original239.full_audits_raw,"all441_product_fingerprints_after");
  check("exact seven Foundation product paths",FI.products.length===7&&new Set(FI.products.map(p=>p.path)).size===7&&FI.products.every(p=>p.path.includes("/P196/Foundations/LychrelDigitSums.")));
  for(const p of FI.products){const x=exactObjectValue(before,p.path),y=exactObjectValue(after,p.path),z=JSON.parse(x);check("raw stat epoch retained "+p.path,x===y&&x===p.original_before_fingerprint_raw_json&&y===p.original_after_fingerprint_raw_json&&z.bytes===p.bytes&&z.sha256===p.sha256&&p.raw_fingerprint_equal===true);}
  check("native and acquisition binding NULL",Object.values(FI.runtime).every(x=>x===null)&&Object.values(D.contract.future_runtime).every(x=>x===null)&&D.api.native_binding===null);
  check("parent source and product scope unchanged",FI.parent.source===S.source_commit&&FI.parent.run_id===S.run_id&&FI.parent.job_id===S.job_id&&same(FI.acceptance_authority,M.acceptance_authorities[F]));
  check("no new proof/runtime operation",D.contract.proof_or_type_edits===0&&D.contract.census_queries===0&&D.contract.first_compilations_performed===0&&D.contract.kernel_replays_performed===0&&D.contract.provider_acquisitions===0&&D.contract.ref_mutations===0);
  const P=I.published423.published,raw=U.decodeCanonicalBase64(P.source_base64),ZI=U.rawIdentity(raw);
  check("published423 entire ZIP authenticated",ZI.bytes===1381887&&ZI.computed_git_blob==="815a447703488a96130f5122e831070b35302f9e"&&ZI.sha256==="541f4a40dc7ab97858e12c9fd04ae3204c0b6238ba26877ff4e9762a4b6e6edc"&&same(ZI,P.identity));
  const u16=o=>raw[o]|raw[o+1]<<8,u32=o=>(raw[o]|raw[o+1]<<8|raw[o+2]<<16|raw[o+3]<<24)>>>0;
  let end=-1;for(let p=raw.length-22;p>=Math.max(0,raw.length-65557);--p)if(u32(p)===0x06054b50&&p+22+u16(p+20)===raw.length){end=p;break;}
  check("ZIP complete single-disk EOCD",end>=0&&u16(end+4)===0&&u16(end+6)===0&&u16(end+8)===u16(end+10));
  const rows=[],count=u16(end+10),cd=u32(end+16),cdlen=u32(end+12);let pos=cd;
  for(let i=0;i<count;i++){if(u32(pos)!==0x02014b50)throw Error("central directory");const n=u16(pos+28),x=u16(pos+30),c=u16(pos+32);rows.push({name:U.utf8Decode(raw.slice(pos+46,pos+46+n)),flags:u16(pos+8),method:u16(pos+10),crc32:u32(pos+16),compressed_bytes:u32(pos+20),bytes:u32(pos+24),local_offset:u32(pos+42)});pos+=46+n+x+c;}
  check("ZIP exact59 central member table",count===59&&pos===cd+cdlen&&pos===end&&new Set(rows.map(r=>r.name)).size===59&&same(rows,D.smallCarrier.members));
  let cursor=0;const local=[];
  for(const r of [...rows].sort((a,b)=>a.local_offset-b.local_offset)){const p=r.local_offset;if(p!==cursor||u32(p)!==0x04034b50)throw Error("local gap");const n=u16(p+26),x=u16(p+28),name=U.utf8Decode(raw.slice(p+30,p+30+n)),start=p+30+n+x,stop=start+r.compressed_bytes;if(name!==r.name||u16(p+6)!==r.flags||u16(p+8)!==r.method||u32(p+14)!==r.crc32||u32(p+18)!==r.compressed_bytes||u32(p+22)!==r.bytes||r.flags!==0||![0,8].includes(r.method)||stop>cd||name.includes("\\")||name.startsWith("/")||name.split("/").some(s=>!s||s==="."||s===".."))throw Error("invalid local "+name);local.push({name,local_header_matches:true,data_start:start,data_end:stop});cursor=stop;}
  check("ZIP all local headers and payload spans cover exactly",cursor===cd&&same(local,D.smallCarrier.local_header_checks)&&rows.reduce((s,r)=>s+r.bytes,0)===4806853);
  const names=rows.map(r=>r.name);
  check("Foundation seven products physically absent",FI.products.every(p=>!names.includes(p.path))&&D.smallCarrier.foundation_products_present.length===0&&names.filter(n=>n.includes("Foundations/LychrelDigitSums")).length===1&&names.includes("lean/P196/Foundations/LychrelDigitSums.lean"));
  check("no nested ZIP or genuine ledger in published bundle",!names.some(n=>/\.zip$/i.test(n)||/kernel-replay-ok\.json$/.test(n))&&D.smallCarrier.ledger_members.length===0&&D.smallCarrier.nested_zip_members.length===0);
  const B=JSON.parse(I.published423.binding_raw);
  check("original binding immutable separate provenance",id(I.published423.binding_raw).computed_git_blob==="2626dbfa86536a7e23eea7cb4880f6da7f929676");
  check("original nested ZIP reference not copied",B.original_archive_members["_temp/r74-gate/dependency-products-after.zip"].bytes===6667047&&B.original_archive_members["_temp/r74-gate/dependency-products-after.zip"].sha256==="e633921aef7c70c9736899ac65288cd3374513739ba73bf7b8bee9168e0cde04"&&D.smallCarrier.original_nested_zip_present_in_published_bundle===false);
  check("carrier finding not promoted to admission",D.smallCarrier.status==="PUBLISHED_SMALL_BUNDLE_DOES_NOT_CONTAIN_FOUNDATION_PRODUCTS"&&D.smallCarrier.original_archive_reads===0&&D.smallCarrier.original_provider_acquisitions===0&&D.contract.published_small_carrier_status===D.smallCarrier.status);
  check("bounded ownership root public notice",I.ownership.root_comment.id===8070813629&&I.ownership.snapshot_comment_count===114&&same(D.ownership.exact_matching_comments,[I.ownership.root_comment])&&id(I.ownership.root_comment.body).computed_git_blob===I.ownership.root_comment.body_identity.computed_git_blob);
  check("child no duplicate native action confirmation retained",same(D.ownership.child_confirmation,I.ownership.child_confirmation)&&I.ownership.child_confirmation.new_claim===false&&I.ownership.child_confirmation.provider_actions===0);
  check("registry fragment not installed",D.registry.base===null&&D.registry.new_project_membership_claimed===false&&same(D.registry.modules,roots)&&same(D.registry.roots,roots)&&same(D.registry.existing_imports,[F]));
  check("existing native9 unchanged",same(D.subsetAnalysis.frozen_native9_scope,{sources:9,firsts:9,endpoints:11,args:120,changed:false})&&same(D.contract.frozen_native9_scope,D.subsetAnalysis.frozen_native9_scope));
  check("complete twelve-document inverse count",I.inverse.documents.length===12&&I.inverse.stage_count===12&&I.inverse.position_count===12&&I.inverse.copy_pairs.length===4&&I.inverse.source_files_changed===0&&I.inverse.audit_files_changed===0&&I.inverse.original_documents_mutated===false);
  for(const r of I.inverse.documents){const actual=records[r.key],f=r.forward,v=r.inverse;check("whole exact creation/projection inverse "+r.key,r.before===f.delete&&r.after===f.insert&&f.start===0&&v.start===0&&v.delete===r.after&&v.insert===r.before&&r.after===actual.body&&same(id(r.before),r.before_identity)&&same(id(r.after),r.after_identity)&&same(id(actual.body),{bytes:actual.bytes,computed_git_blob:actual.computed_git_blob,sha256:actual.sha256}));}
  check("four whole copied source/audit bodies unchanged",I.inverse.copy_pairs.every(r=>r.before===r.after&&same(id(r.before),r.identity)));
  check("original API and types survive inverse",I.inverse.documents.find(r=>r.key==="api").before===JSON.stringify(I.original_api,null,2)+"\n"&&I.inverse.documents.find(r=>r.key==="types").before===JSON.stringify(I.original_types,null,2)+"\n");
  return {schema:"p196-10131418-two-source-assembly-checks-v1",status:"PASS_SOURCE_ASSEMBLY_ONLY_NATIVE_PENDING",passed:checks.length,failed:0,checks,scope:{sources:2,full_endpoints:6,explicit_arguments:51,existing_dependency_count:1,actual_nodes:3,actual_project_edges:2},optional1041418:{selected:false,source_count:1,full_endpoints:3,explicit_arguments:29},small_published423:{bytes:1381887,members:59,foundation_products:0,nested_zip_members:0,ledger_members:0},operations:{original_provider_acquisitions:0,native_invocations:0,proof_replays:0,transition_queries:0,ref_mutations:0}};
}
