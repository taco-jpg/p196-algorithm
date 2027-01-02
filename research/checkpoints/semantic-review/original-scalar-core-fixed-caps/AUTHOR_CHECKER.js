function checkScalarCoreFixedCaps45Repair(I,H){
const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=H.equal,pin=H.textPin,B=s=>H.utf8(s).length,norm=s=>s.replace(/\s+/g,"");
const parsed=s=>H.contractDeclarations(s).map(d=>{if(!d.private&&d.full_declaration.includes(" := by"))d.full_header=d.full_declaration.slice(0,d.full_declaration.indexOf(" := by"));return d;});
ck("schema",I.schema==="P196_SCALAR_CORE_FIXED_CAPS_NATIVE45_REPAIR_INPUT_V1");
for(const k of ["source","driver"])ck(k+".whole",eq(pin(I[k].raw),I[k].pin)&&eq(I.subject[k],I[k].pin));
for(const[k,d]of Object.entries(I.docs))ck("document."+k,eq(pin(JSON.stringify(d,null,2)+"\n"),I.document_pins[k]));
const own=parsed(I.source.raw),decls=I.docs.DECLARATIONS.declarations,pubs=own.filter(x=>!x.private),types=I.docs.TYPES.types;
ck("18_declarations_16_private_2_public",own.length===18&&decls.length===18&&pubs.length===2);
for(let i=0;i<own.length;i++){const a=own[i],b=decls[i];ck("decl.body."+a.name,a.full_declaration===b.full_declaration);ck("decl.header."+a.name,a.full_header===b.full_header);ck("decl.visibility."+a.name,a.private===b.private&&b.visibility===(a.private?"private":"public"));ck("decl.owner."+a.name,eq(b.source,I.source.pin)&&b.module===I.subject.module);ck("decl.utf16."+a.name,a.source_start_utf16===b.source_start_utf16&&a.source_end_utf16===b.source_end_utf16);ck("decl.byte."+a.name,B(I.source.raw.slice(0,a.source_start_utf16))===b.source_start_byte&&B(I.source.raw.slice(0,a.source_end_utf16))===b.source_end_byte);ck("decl.identities."+a.name,eq(pin(a.full_header),b.header_identity)&&eq(pin(a.full_declaration),b.declaration_identity));}
ck("two_complete_types",types.length===2);
for(let i=0;i<pubs.length;i++){const a=pubs[i],t=types[i],e=t.complete_imported_example,j=e.lastIndexOf(":="),it=e.slice(e.indexOf(":")+1,j).trim();ck("type.name."+i,t.qualified_name===I.subject.namespace+"."+a.name);ck("type.source."+i,norm(t.complete_source_type)===norm(H.typeFromHeader(a.full_header))&&t.complete_source_header===a.full_header);ck("type.imported."+i,norm(t.complete_imported_type)===norm(t.complete_source_type)&&t.complete_imported_type===it);ck("type.driver."+i,I.driver.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===e&&norm(e.slice(j+2))===t.qualified_name);ck("type.identities."+i,eq(pin(t.complete_imported_type),t.type_identity)&&eq(pin(e),t.example_identity));ck("type.current_provenance."+i,eq(t.source,I.source.pin)&&t.source_start_utf16===a.source_start_utf16&&t.source_end_utf16===a.source_end_utf16&&t.source_start_byte===B(I.source.raw.slice(0,a.source_start_utf16))&&t.source_end_byte===B(I.source.raw.slice(0,a.source_end_utf16)));}
const audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
ck("two_ordered_source_and_driver_audits",eq(audits(I.source.raw),types.map(t=>t.qualified_name))&&eq(audits(I.driver.raw),types.map(t=>t.qualified_name))&&eq(I.docs.TYPES.ordered_axiom_audits,types.map(t=>t.qualified_name)));
ck("whole_driver",I.docs.TYPES.full_driver_utf8===I.driver.raw);
for(const[k,w]of Object.entries(I.authority_records))ck("authority."+k,eq(pin(w.raw),w.pin)&&eq(w.pin,I.authority[k]));
const providers=JSON.parse(I.authority_records.providers.raw).providers,rat=JSON.parse(I.authority_records.ratification.raw),current=JSON.parse(I.authority_records.current.raw);
ck("actual221",providers.length===221&&rat.counts.providers===221&&rat.counts.exclusions===1171&&current.count===1171);
for(const k of ["providers","current","adoption"])ck("ratified."+k,eq(rat[k],I.authority[k]));
ck("retained214",rat.first214_complete_rows_literal===true&&rat.counts.admitted===7&&rat.recompilation_of_admitted_sources_authorized===false);
const cl=I.docs.CLOSURE,qual=I.docs.QUALIFICATION,nodes=new Map(cl.nodes.map(n=>[n.module,n])),order=new Map(cl.topological_order.map((m,i)=>[m,i])),imports=s=>[...H.maskLean(s).matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
ck("closure.counts",eq(cl.counts,{qualified:42,pending:0,own:1,total:43})&&nodes.size===43&&cl.nodes.length===43&&order.size===43);
ck("closure.root",cl.root===I.subject.module&&cl.topological_order.at(-1)===I.subject.module);
ck("exact_two_direct_imports",eq(imports(I.source.raw),["P196.OriginalMotifScalarCoreProjection","P196.OriginalMotifDecimalWidth"]));
let foundEdges=[];
for(const n of cl.nodes){ck("closure.whole."+n.module,eq(pin(n.full_source_utf8),n.source));ck("closure.imports."+n.module,eq(imports(n.full_source_utf8),n.imports));
 for(const imp of n.imports.filter(x=>x.startsWith("P196."))){foundEdges.push({from:n.module,to:imp});ck("closure.edge."+n.module+"."+imp,nodes.has(imp)&&cl.edges.some(e=>e.from===n.module&&e.to===imp));ck("closure.order."+n.module+"."+imp,order.get(imp)<order.get(n.module));}
 if(n.status==="QUALIFIED_ACTUAL221"){const j=providers.findIndex(p=>p.module===n.module),r=providers[j],q=n.qualification;ck("qualified.identity."+n.module,j>=0&&eq(r.source,n.source)&&eq(r.object,n.object));ck("qualified.row."+n.module,q.provider_index===j&&q.path==="providers["+j+"]"&&eq(q.authority,I.authority.providers));ck("qualified.scope."+n.module,eq(qual.qualified_imports.find(x=>x.module===n.module),q)&&eq(q.source,r.source)&&eq(q.object,r.object)&&eq(q.source_API,r.source_API??null)&&eq(q.source_peer,r.source_peer??null));}
 else if(n.module===I.subject.module){ck("own.pending",n.status==="SOURCE_ONLY_UNCOMPILED"&&n.object===null&&eq(n.source,I.source.pin)&&eq(n.qualification,qual.own));ck("own.not_admitted",!providers.some(p=>p.module===n.module&&eq(p.source,n.source)));}
 else{ck("no_unqualified_import."+n.module,false);}
}
const edgeSort=e=>e.slice().sort((a,b)=>(a.from+"|"+a.to).localeCompare(b.from+"|"+b.to));
ck("complete58edges",cl.edges.length===58&&eq(edgeSort(cl.edges),edgeSort(foundEdges)));
ck("qualification_counts",qual.qualified_imports.length===42&&qual.pending_imports.length===0&&eq(qual.current_authority,I.authority));
for(const[k,p]of Object.entries(I.parents))ck("parent.whole."+k,eq(pin(p.raw),p.pin));
const wp=JSON.parse(I.parents.width_peer.raw),wa=JSON.parse(I.parents.width_API.raw),wn=nodes.get("P196.OriginalMotifDecimalWidth");
ck("width.closed_peer",wp.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&eq(wp.subject.source,wn.source)&&eq(wp.subject.API,I.parents.width_API.pin)&&wp.findings.length===0);
ck("width.API_subject",eq(wa.source,wn.source)||eq(wa.subject.source,wn.source));
for(const family of ["CONTRACTS","SDK"]){const d=I.docs[family],owners=new Map(d.whole_sources.map(w=>[w.module,w]));ck(family+".counts",d.contracts.length===(family==="SDK"?71:29)&&owners.size===(family==="SDK"?13:10));
 for(const w of owners.values()){ck(family+".whole."+w.module,eq(pin(w.full_source_utf8),w.source));if(family==="SDK")ck("SDK.official."+w.module,w.official_url.includes("leanprover/lean4/")&&w.official_url.includes("v4.19.0/"));else ck("project.owner_scope."+w.module,eq(w.qualification,nodes.get(w.module).qualification));}
 for(const r of d.contracts){const w=owners.get(r.module),s=w.full_source_utf8,id=r.qualified_name;ck(family+".body."+id,s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);ck(family+".header."+id,r.full_declaration.startsWith(r.full_header)&&eq(pin(r.full_header),r.header_identity));ck(family+".declaration_identity."+id,eq(pin(r.full_declaration),r.declaration_identity));ck(family+".source."+id,eq(r.source,w.source));ck(family+".byte."+id,r.source_start_byte===B(s.slice(0,r.source_start_utf16))&&r.source_end_byte===B(s.slice(0,r.source_end_utf16)));if(family==="CONTRACTS"){ck("project.scope."+id,eq(r.current_qualification,nodes.get(r.module).qualification));ck("project.public_or_defining_dependency."+id,(!r.private&&["PUBLIC_IMPORTED","PUBLIC","public"].includes(r.visibility))||(r.private&&id==="P196.OriginalMotifScalarCoreProjection.coreCenter"&&!/\bcoreCenter\b/.test(H.maskLean(I.source.raw))));}}
}
for(const b of I.docs.SDK.generated_declaration_bindings){const r=I.docs.SDK.contracts[b.contract_index];ck("SDK.generated."+b.name,!!r&&r.qualified_name===b.owner&&eq(r.source,b.source)&&r.full_header===b.owner_header);}
const sdkNames=new Set([...I.docs.SDK.contracts.map(r=>r.qualified_name),...I.docs.SDK.generated_declaration_bindings.map(r=>r.name)]);
for(const t of new Set(H.maskLean(I.source.raw).match(/\b(?:Nat|Int|List|Option)\.[A-Za-z_][A-Za-z0-9_']*/g)||[]))ck("SDK.explicit_token."+t,sdkNames.has(t));
for(const r of I.docs.SDK.default_import_route.whole_route_sources)ck("SDK.route."+r.module,eq(pin(r.full_source_utf8),r.source));
const reuse=I.docs.REUSE;
ck("five_literal_adapters",reuse.adapters.length===5&&reuse.donors.length===2);
for(const d of reuse.donors){ck("donor.whole."+d.module,eq(pin(d.full_source_utf8),d.source));ck("donor.import_flag."+d.module,d.in_import_cone===nodes.has(d.module));}
for(const a of reuse.adapters){const d=reuse.donors.find(d=>d.module===a.donor_module),l=own.find(x=>x.name===a.name);ck("adapter.literal."+a.name,l.full_header===a.full_header&&l.full_declaration===a.full_declaration&&d.full_source_utf8.slice(a.donor_start_utf16,a.donor_end_utf16)===a.full_declaration);ck("adapter.identity."+a.name,eq(a.donor_source,d.source)&&eq(a.identity,pin(a.full_declaration)));}
function verifyRegions(name,before,after,regions){let s=before;for(const r of regions){ck(name+".unique_before."+r.before.slice(0,24),s.split(r.before).length===2);s=s.replace(r.before,r.after);}ck(name+".forward",s===after);let t=after;for(const r of [...regions].reverse()){ck(name+".unique_after."+r.after.slice(0,24),t.split(r.after).length===2);t=t.replace(r.after,r.before);}ck(name+".reverse",t===before);}
for(const[k,w]of Object.entries(I.inverses))ck("inverse.whole."+k,eq(pin(w.raw),w.pin));
const seq=JSON.parse(I.inverses.sequencing.raw),can=JSON.parse(I.inverses.canonical.raw),sdk=JSON.parse(I.inverses.sdk.raw);
const simple=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
for(const side of ["before","after"]){ck("sequence."+side,eq(pin(seq[side].full_source_utf8),simple(seq[side])));ck("canonical.source."+side,eq(pin(can[side].source.full_source_utf8),simple(can[side].source)));ck("canonical.driver."+side,eq(pin(can[side].driver.full_driver_utf8),simple(can[side].driver)));ck("sdk."+side,eq(pin(sdk[side].raw),sdk[side].pin));}
verifyRegions("sequence",seq.before.full_source_utf8,seq.after.full_source_utf8,seq.regions);
verifyRegions("canonical.source",can.before.source.full_source_utf8,can.after.source.full_source_utf8,can.source_regions);
verifyRegions("canonical.driver",can.before.driver.full_driver_utf8,can.after.driver.full_driver_utf8,can.driver_regions);
verifyRegions("sdk",sdk.before.raw,sdk.after.raw,sdk.regions);
ck("history.chain",seq.after.full_source_utf8===can.before.source.full_source_utf8&&can.after.source.full_source_utf8===sdk.before.raw&&sdk.after.raw===I.previous.source.raw&&can.after.driver.full_driver_utf8===I.driver.raw);
const work=I.docs.WORK;
ck("work.current",eq(work.source,I.source.pin)&&eq(work.driver,I.driver.pin)&&work.full_source_utf8===I.source.raw&&work.full_driver_utf8===I.driver.raw&&eq(work.public_headers,pubs.map(d=>d.full_header)));
ck("source_only",work.status==="SOURCE_ONLY_UNCOMPILED"&&Object.values(work.execution).every(x=>x===0));
ck("no_holes_or_native",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(I.source.raw)));
const p=pubs[0].full_header,f=pubs[1].full_header;
ck("packing.original_edge",p.includes("(e : MotifEdge (scalarCore f) g)")&&p.includes("(hh : h ≤ 1)")&&p.includes("∀ k : Nat"));
ck("packing.fixed_caps",p.includes("let x := T + (q-10*b)*10^L")&&p.includes("let y := if h = 0 then 10*(R+b)+d else R+b"));
ck("canonical.actual_overflow",f.includes("let h := e.overflow")&&f.includes("let W := decimalLength n")&&f.includes("W = 2*S+ell"));
ck("canonical.quotients",f.includes("n%H = x ∧ n/10^(W-S) = y"));
ck("canonical.strong_range",f.includes("0 < y ∧ 10^(S-1) ≤ y ∧ y < H"));
ck("all_k_and_scalar_scope",f.includes("∀ k : Nat")&&f.includes("(hq : q = 6 ∨ q = 12)")&&f.includes("(hm : f.motif = [q])"));
ck("no_extra_return_ancestry_hypothesis",pubs.every(d=>!/\b(MotifDynamics|BaseSafeMotifCertificate|orbit196|Safe|LegalScalarBoundary)\b/.test(d.full_header)));
ck("canonical_lower_bound_proof",own.find(d=>d.name==="canonical_cap_bounds").full_declaration.includes("apply (Nat.le_div_iff_mul_le hden).mpr"));
ck("public_geometric_reuse",own.find(d=>d.name==="core_nine_value").full_declaration.includes("frame_value_quadratic (scalarCore f) k"));
ck("public_current_width_reuse",own.find(d=>d.name==="scalar_core_fixed_caps").full_declaration.includes("motif_edge_value_decimalLength e k"));

for(const[k,w]of Object.entries(I.measured).filter(([k])=>k!=="official_ite_true_owner"))ck("measured.whole."+k,eq(pin(w.raw),w.pin));
for(const k of ["source","driver","API","peer"])ck("previous.whole."+k,eq(pin(I.previous[k].raw),I.previous[k].pin));
const oldAPI=JSON.parse(I.previous.API.raw),oldOwn=parsed(I.previous.source.raw),oldTypes=oldAPI.public_types;
ck("previous.subject",eq(oldAPI.subject.source,I.previous.source.pin)&&eq(oldAPI.subject.driver,I.previous.driver.pin));
ck("driver.literal_to_rejected_predecessor",I.driver.raw===I.previous.driver.raw);
ck("all18_headers_literal",eq(oldOwn.map(x=>x.full_header),own.map(x=>x.full_header)));
ck("all18_names_visibility_literal",eq(oldOwn.map(x=>({name:x.name,private:x.private})),own.map(x=>({name:x.name,private:x.private}))));
const changed=own.filter((d,i)=>d.full_declaration!==oldOwn[i].full_declaration).map(d=>d.name);
ck("exact_five_changed_bodies",eq(changed,["cast_ten_pow","core_nine_value","packed_tail","scalar_core_cap_packing","bounded_coefficient_value"]));
ck("13_other_declarations_literal",own.filter((d,i)=>d.full_declaration===oldOwn[i].full_declaration).length===13);
ck("all_definitions_literal",oldAPI.declarations.declarations.filter(d=>d.kind==="def").every(d=>own.find(n=>n.name===d.name).full_declaration===d.full_declaration));
for(let i=0;i<types.length;i++){const a=types[i],b=oldTypes[i];for(const k of ["complete_source_header","complete_source_type","complete_imported_type","complete_imported_example","type_identity","example_identity","axiom_audit","driver_start_utf16","driver_end_utf16"])ck("previous.type_literal."+i+"."+k,eq(a[k],b[k]));}
const repair=JSON.parse(I.inverses.measured.raw);
ck("repair.before",eq(pin(repair.before.raw),repair.before.pin)&&repair.before.raw===I.previous.source.raw);
ck("repair.after",eq(pin(repair.after.raw),repair.after.pin)&&repair.after.raw===I.source.raw);
ck("repair.driver",eq(pin(repair.driver_unchanged.raw),repair.driver_unchanged.pin)&&repair.driver_unchanged.raw===I.driver.raw);
ck("repair.exact_five_regions",repair.edits.length===5);
verifyRegions("measured.source",repair.before.raw,repair.after.raw,repair.edits);
for(const r of repair.edits){ck("repair.before_offset."+r.label,repair.before.raw.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);ck("repair.after_offset."+r.label,repair.after.raw.slice(r.after_start_utf16,r.after_start_utf16+r.after.length)===r.after);}
const receipt=JSON.parse(I.measured.receipt.raw),peer=JSON.parse(I.measured.body_peer.raw),sourceWork=JSON.parse(I.measured.source_packet.raw);
ck("actual.rejected_source",eq(receipt.source,I.previous.source.pin)&&receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.adoptable_object===false);
ck("actual.single_source_entry",receipt.new_guard_source_compiler_invocations===1&&receipt.original_invocations===1&&receipt.dependency_cache_compiler_invocations===0);
ck("actual.exact_stdout",receipt.stdout.bytes===I.measured.stdout.pin.bytes&&receipt.stdout.sha256===I.measured.stdout.pin.sha256);
for(const line of [66,121,176,182,222,238])ck("actual.error_line."+line,I.measured.stdout.raw.includes(".lean:"+line+":"));
ck("actual.no_old_native_credit",!providers.some(p=>eq(p.source,I.previous.source.pin)));
ck("current.fresh_source_differs",I.source.pin.git_blob!==I.previous.source.pin.git_blob);
ck("current.root_body_source_driver",eq(peer.source,I.source.pin)&&eq(peer.driver,I.driver.pin));
ck("current.root_body_inverse",eq(peer.inverse,I.inverses.measured.pin)&&eq(peer.actual_stdout,I.measured.stdout.pin));
ck("current.root_body_closed",peer.findings.length===0&&peer.comparisons===50&&peer.source_compiler_invocations===0);
ck("source_work.current",eq(sourceWork.source,I.source.pin)&&eq(sourceWork.driver,I.driver.pin)&&sourceWork.full_source_utf8===I.source.raw&&sourceWork.full_driver_utf8===I.driver.raw);
ck("source_work.original_rejection",eq(sourceWork.original.source,I.previous.source.pin)&&eq(sourceWork.original.stdout,I.measured.stdout.pin)&&eq(sourceWork.original.receipt,I.measured.receipt.pin));
ck("source_work.no_execution",Object.values(sourceWork.execution).every(x=>x===0));
ck("width.current_qualified_API_peer",eq(wn.source_API,I.parents.width_API.pin)&&eq(wn.source_peer,I.parents.width_peer.pin)&&wn.status==="QUALIFIED_ACTUAL221");
ck("qualified_width.actual_row",wn.qualification.provider_index===218&&eq(providers[218].source,wn.source)&&eq(providers[218].object,wn.object));
ck("all_prior70_SDK_contracts_literal",eq(I.docs.SDK.contracts.slice(0,70),oldAPI.standard_library_contracts.contracts));
const it=I.docs.SDK.contracts[70],io=I.docs.SDK.whole_sources.find(w=>w.module==="Init.SimpLemmas");
ck("SDK.single_added_contract",it.qualified_name==="ite_true"&&it.full_declaration==="theorem ite_true (a b : α) : (if True then a else b) = a := rfl");
ck("SDK.whole_official_ite_true_owner",eq(io.source,I.measured.official_ite_true_owner)&&eq(pin(io.full_source_utf8),io.source)&&io.official_url==="https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Init/SimpLemmas.lean");
ck("SDK.existing_Init_route_to_SimpLemmas",I.docs.SDK.default_import_route.whole_route_sources.find(w=>w.module==="Init").full_source_utf8.includes("import Init.SimpLemmas"));
const stripQ=r=>{const t={...r};delete t.current_qualification;return t;};
ck("project29_literal_contracts",eq(I.docs.CONTRACTS.contracts.map(stripQ),oldAPI.used_defining_contracts.contracts.map(stripQ)));
for(const d of reuse.donors){const p=providers[d.qualification.provider_index];ck("donor.current221."+d.module,eq(d.qualification.authority,I.authority.providers)&&eq(p.source,d.source)&&eq(p.object,d.qualification.object));}
ck("external_donor_not_imported",!nodes.has("P196.OriginalMotifScalarCoreUniformCuts")&&reuse.donors.find(d=>d.module==="P196.OriginalMotifScalarCoreUniformCuts").in_import_cone===false);
ck("measured_history_truthful",I.docs.ADDITION.all_history_unentered===false&&I.docs.ADDITION.measured_rejection.status==="REJECTED"&&eq(I.docs.ADDITION.measured_rejection.source,I.previous.source.pin)&&eq(I.docs.ADDITION.current_source_only.source,I.source.pin));
ck("normalization.shared_scaled_ones",own.find(d=>d.name==="packed_tail").full_declaration.includes("have hs : 9*(A*ones n)+A = A*10^n"));
ck("normalization.shared_three_products",own.find(d=>d.name==="packed_tail").full_declaration.includes("(10*q)*(A*10^n)+90*((A*10^n)*R)"));
ck("normalization.true_condition",own.find(d=>d.name==="scalar_core_cap_packing").full_declaration.includes("ite_true"));
return{schema:"P196_SCALAR_CORE_FIXED_CAPS_NATIVE45_REPAIR_CHECKS_V1",subject:I.subject,comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),execution:{Lean:0,native:0,finite_grid:0,original_endpoint:0}};
}
