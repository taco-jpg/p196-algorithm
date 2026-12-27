async function verifyLateFirstCycle(I,G,R,parserSource){
 const V=eval(parserSource),checks=V.checks,check=V.check;
 const packet=I.packet,api=I.api,d=I.dependencies,s=I.source;
 const eq=(label,a,b)=>check(label,R.eq(a,b),{actual:a,expected:b});
 const pin=(label,t,p)=>eq(label,G.textPin(t),R.pin(p));
 const body=p=>{const t=I.bodies[p.git_blob];if(typeof t!=="string")throw Error("missing complete body "+p.git_blob);return t;};
 pin("current source exact",s,{git_blob:"377a035b5f1f7fa97e574e5b6c6fa3950cb7f9e6",sha256:"18cb58f25f6755fc1a7f354fc58dca848c88cc6dfcf14f04062409ff8fab4dea",bytes:8160});
 for(const x of I.inventory.payloads)pin("complete author payload "+x.role,body(x.pin),x.pin);
 eq("full author payload count",I.inventory.payloads.length,26);
 eq("full author payload byte count",I.inventory.payloads.reduce((n,x)=>n+x.pin.bytes,0),1095525);
 eq("unique full author payloads",new Set(I.inventory.payloads.map(x=>x.pin.git_blob)).size,26);
 eq("inventory packet",I.inventory.packet,I.packet_pin);
 eq("custody current source",I.custody.source,api.source);
 eq("custody current packet",I.custody.packet,I.packet_pin);
 eq("custody current API",I.custody.api,packet.targets[0].api);
 eq("custody current dependencies",I.custody.dependencies,packet.targets[0].dependencies);
 eq("custody author",I.custody.author,I.author_pin);
 eq("custody whole",I.custody.whole,I.whole_pin);
 eq("custody inventory",I.custody.full_inventory,I.inventory_pin);
 eq("custody complete count",I.custody.payload_count,26);
 eq("custody complete bytes",I.custody.payload_bytes,1095525);
 const invByRole=Object.fromEntries(I.inventory.payloads.map(x=>[x.role,x.pin]));
 for(const x of packet.ordinary_payloads)eq("packet/inventory full role "+x.role,x.pin,invByRole[x.role]);
 eq("inventory only packet/author/whole supplement",Object.keys(invByRole).filter(x=>!packet.ordinary_payloads.some(y=>y.role===x)).sort(),["author","packet","whole"]);
 eq("candidate inventory identity",I.inventory.candidate,I.candidate);
 eq("tree inventory identity",I.inventory.tree,I.tree);
 eq("custody candidate",I.custody.candidate,I.candidate);
 eq("custody tree",I.custody.tree,I.tree);
 eq("custody parent",I.custody.sole_parent,packet.sole_parent);
 const decls=V.declarations(s);
 eq("all six own declarations",decls.length,6);
 eq("complete own declaration API",decls,api.declarations);
 eq("four private scalar helpers",decls.filter(x=>x.private).map(x=>x.name),["even_late_bound","even_twelve_fiber","odd_five_fourteen_fiber","backward_late_pair"]);
 const pubs=decls.filter(x=>!x.private),ns="NeutralNineCap.EightBulkLateFirstCycleProfile";
 eq("two public endpoints",pubs.length,2);
 eq("public types",pubs.map(x=>({name:ns+"."+x.name,header:x.header,header_pin:x.header_pin})),api.public_types);
 eq("public endpoint packet",api.public_types.map(x=>x.name),packet.targets[0].endpoints);
 eq("public endpoint dependency target",api.public_types.map(x=>x.name),d.target.endpoints);
 eq("printed endpoint names",[...s.matchAll(/^#print axioms (\w+)$/gm)].map(x=>ns+"."+x[1]),api.public_types.map(x=>x.name));
 eq("sole direct import",[...V.mask(s).matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"]);
 eq("API import",api.imports,["P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"]);
 eq("exact options",[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]);
 eq("API options",api.options,[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]));
 check("no prohibited proof token even in raw current source",!(/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(s)),{source:api.source});
 eq("six declared own private aliases",[...s.matchAll(/^macro "([^"]+)"/gm)].map(x=>x[1]),api.private_aliases.map(x=>x.name));
 eq("private alias count",api.private_aliases.length,6);
 eq("inherited private alias count",api.inherited_private_aliases.length,7);
 const supplierByName=Object.fromEntries(api.complete_supplier_declarations.map(x=>[x.qualified_name,x]));
 for(const x of api.supplier_source_files)pin("complete supplier source "+x.role,body(x.pin),x.pin);
 eq("supplier source file count",api.supplier_source_files.length,11);
 eq("complete supplier declaration count",api.complete_supplier_declarations.length,31);
 for(const x of api.complete_supplier_declarations){
   const text=body(x.source);
   const parsed=V.declarations(text).find(y=>y.name===x.name&&y.start_utf16===x.start_utf16);
   check("supplier declaration independently located "+x.qualified_name,!!parsed,{source:x.source,start_utf16:x.start_utf16});
   const base=Object.fromEntries(Object.keys(parsed).map(k=>[k,x[k]]));
   eq("supplier full declaration "+x.qualified_name,base,parsed);
   eq("supplier type slice "+x.qualified_name,text.slice(x.start_utf16,x.type_end_utf16),x.header);
   eq("supplier full body slice "+x.qualified_name,text.slice(x.start_utf16,x.end_utf16),x.definition);
   pin("supplier header digest "+x.qualified_name,x.header,x.header_pin);
   pin("supplier definition digest "+x.qualified_name,x.definition,x.definition_pin);
 }
 for(const [i,x] of [...api.private_aliases,...api.inherited_private_aliases].entries()){
   const t=i<6?s:body(x.source);
   eq("alias exact span "+x.name,t.slice(x.start_utf16,x.end_utf16),x.definition);
   pin("alias full digest "+x.name,x.definition,x.definition_pin);
   const refs=[...x.definition.matchAll(/`([A-Za-z0-9_.]+)/g)].map(m=>m[1]);
   eq("alias has exact module and declaration "+x.name,refs.length,2);
   eq("alias exact qualified supplier "+x.name,refs[1],x.supplier.qualified_name);
   const expectedModule=x.supplier.role==="residue_one_source"?"P196.NeutralNineCap.EightBulkFifteenPrefixExclusion":x.supplier.role==="prefix"?"P196.NeutralNineCap.EightBulkPrefixReturn":x.supplier.role==="rotation"?"P196.NeutralNineCap.EightBulkRotation":"P196.NeutralNineCap.EightBulkLocalColumns";
   eq("alias exact private module "+x.name,refs[0],expectedModule);
   eq("alias full supplier API "+x.name,x.supplier,supplierByName[refs[1]]);
   check("alias private supplier "+x.name,x.supplier.private===true,{name:refs[1]});
 }
 const original=I.original,cropName="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
 eq("original authority full622",Object.keys(original).length,622);
 pin("original authority complete text",I.original_text,d.original622_authority);
 eq("selected original record count",Object.keys(d.original622_records).length,100);
 eq("original declared count",d.original_count,100);
 const previous=JSON.parse(body(d.previous_closed_record_authority));
 for(const [m,r]of Object.entries(d.original622_records)){
   eq("full original record "+m,r,original[m]);
   eq("prior full record authority "+m,r,previous.original622_records[m]);
   eq("logical original imports "+m,d.logical_modules[m].imports,r.imports);
   eq("logical original accepted classification "+m,d.logical_modules[m].kind,"ACCEPTED_ORIGINAL622");
 }
 eq("accepted Crop entire record",d.accepted_crop.complete_record,I.crop_records.records[cropName]);
 eq("accepted Crop root source",I.crop_acceptance.source,d.accepted_crop.source);
 eq("accepted Crop root object metadata",I.crop_acceptance.object,d.accepted_crop.object);
 eq("accepted Crop actual source digest",d.accepted_crop.complete_record.source_sha256,d.accepted_crop.source.sha256);
 eq("accepted Crop actual object digest",d.accepted_crop.complete_record.object_sha256,d.accepted_crop.object.sha256);
 eq("accepted Crop passed target",d.accepted_crop.complete_record.provenance.target_receipt_sha256,I.crop_acceptance.target.sha256);
 eq("accepted Crop original native master",d.accepted_crop.complete_record.provenance.master_sha256,I.crop_acceptance.master.sha256);
 eq("accepted Crop root proof status",I.crop_acceptance.status,"LEAN_VERIFIED_FIVE_CONDITIONAL_CROP_CLOCK_ENDPOINTS");
 check("accepted Crop all strict/replay/audit passed",I.crop_acceptance.proof_actions.length===3&&I.crop_acceptance.proof_actions.every(x=>x.pass),{proof_actions:I.crop_acceptance.proof_actions});
 const cropEndpoint=api.complete_supplier_declarations.find(x=>x.name==="returning_first_cap_before_crop_profile");
 eq("accepted Crop exact used public header",I.crop_acceptance.statements.find(x=>x.name===cropEndpoint.qualified_name).statement.trimEnd(),cropEndpoint.header);
 check("historical Crop source label explicitly qualified",typeof d.accepted_crop.record_label_qualification==="string"&&d.accepted_crop.record_label_qualification.includes("historical"),{qualification:d.accepted_crop.record_label_qualification});
 eq("accepted dependency count",d.accepted_dependency_count,101);
 eq("three exact pending providers",d.pending_suppliers.map(x=>x.source.git_blob),["235c75075a0ffda0203f8535fe0691defca9f816","5a7010f54a3f1fe30b33eaaef573c41abc0e3def","461e00ce12255545fa380ebc5efca87cc0079e65"]);
 eq("pending provider count",d.pending_provider_count,3);
 for(const p of d.pending_suppliers){
   pin("pending full source "+p.module,body(p.source),p.source);
   eq("pending actual imports "+p.module,[...V.mask(body(p.source)).matchAll(/^import (\S+)$/gm)].map(x=>x[1]),p.imports);
   eq("pending has no native acceptance "+p.module,p.native_acceptance,null);
   eq("logical pending exact "+p.module,d.logical_modules[p.module],{imports:p.imports,source:p.source,kind:p.kind,native_acceptance:null});
 }
 const visited=new Set(),order=[],active=new Set(),toolchain=new Set();
 function visit(m){if(["Std","Lean.PrivateName"].includes(m)){toolchain.add(m);return;}if(visited.has(m))return;if(active.has(m))throw Error("import cycle "+m);active.add(m);const r=d.logical_modules[m];if(!r)throw Error("missing import "+m);for(const x of r.imports)visit(x);active.delete(m);visited.add(m);order.push(m);}
 visit(d.target.module);
 eq("exact full logical transitive closure",order,d.logical_order);
 eq("logical union keys",Array.from(visited).sort(),Object.keys(d.logical_modules).sort());
 eq("logical105",visited.size,105);
 eq("original topological order",order.filter(x=>d.original622_records[x]),d.original622_order);
 eq("unshadowed toolchain imports",Array.from(toolchain).sort(),d.toolchain_imports);
 for(const f of api.supplier_source_files){
   const records=Object.entries(d.original622_records).filter(([,r])=>r.source_sha256===f.pin.sha256);
   const pending=d.pending_suppliers.filter(p=>p.source.git_blob===f.pin.git_blob);
   const accepted=f.pin.git_blob===d.accepted_crop.source.git_blob;
   check("supplier belongs to exact accepted/pending closure "+f.role,records.length+pending.length+(accepted?1:0)===1,{original_modules:records.map(x=>x[0]),pending_modules:pending.map(x=>x.module),accepted_crop:accepted});
 }
 eq("reused461 genuine source",I.late_review.source,d.pending_suppliers[2].source);
 eq("reused461 genuine source status",I.late_review.status,"PASS_SOURCE_ONLY_UNCOMPILED");
 eq("reused461 genuine count",I.late_review.check_count,1301);
 eq("reused461 genuine custody root",I.late_custody.root,packet.late_source_review);
 eq("reused461 genuine custody source",I.late_custody.source,d.pending_suppliers[2].source);
 eq("runtime input remains null",d.runtime_input_map,null);
 eq("no accepted object union",d.accepted_object_union_created,false);
 eq("compile plan remains null",d.compile_plan,null);
 for(const o of [packet,api,I.author,I.custody]){eq("source-only acceptance boundary "+o.schema,o.native_acceptance,null);eq("source-only runtime boundary "+o.schema,o.runtime_input_map,null);}
 eq("first endpoint exact phases and scans",api.scope.first_endpoint,{phase16:[5,14],phase17:12,phase18:5,phase19:12,phase20:5,phase21:12,phase22:5,reverse_next_bits:{"17":1,"19":1,"21":1}});
 eq("second endpoint exact correlated coordinates",api.scope.second_endpoint,{phase15_current_index:9,phase15_reverse_next_index:10,correlated_pairs:[[12,1],[17,0]]});
 eq("crop15 exact index attachment",api.scope.crop15,{raw:9,target:8,offset:1});
 eq("crop22 exact literal attachment",api.scope.crop22,{raw:8,target:7,offset:1,target_literal:12});
 eq("width3 remains explicit",api.scope.width_at_least,3);
 for(const p of pubs){
   check("same positive return and width in "+p.name,p.header.includes("(hk : 0<k)")&&p.header.includes("(h : EightBulkMass.ReturningRightCaps (304*k) R)")&&p.header.includes("(hw : 3≤(R 0).length)"),{header_pin:p.header_pin});
   check("one actual trace in "+p.name,p.definition.includes("existingLateCycleActualTrace k R hk h hw")&&p.definition.includes("let A := fun u j => cell (fullRow k R u) j")&&p.definition.includes("let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j"),{definition_pin:p.definition_pin});
 }
 const profile=pubs[0].definition,crop=pubs[1].definition;
 for(const u of [20,18,16])check("actual pair"+u+" at shared trace",profile.includes("backward_late_pair (A "+u+" 8) (A "+(u+1)+" 8) (A "+(u+2)+" 8) (H "+u+" 9) (H "+(u+1)+" 9)"),{u,source:api.source});
 check("crop22 uses same high recurrence",profile.includes("rw [tr.high 22 8 (by decide) (by decide)] at crop"),{source:api.source});
 check("odd port rewrites same high recurrence",profile.includes("rw [← tr.high u 8 (by decide) (by decide)]")&&profile.includes("exact tr.odd_ports u hu"),{source:api.source});
 check("crop15 same accepted witness",crop.includes("returning_first_cap_before_crop_profile k R hk h (by omega)")&&crop.includes("have first15 : A 15 8=7 := crop.1")&&crop.includes("have port15 : H 15 9=1 := crop.2.1"),{source:api.source});
 check("crop15 same next bit and crop",crop.includes("tr.high 15 9")&&crop.includes("(A 15 9+H 15 10)/10=1")&&crop.includes("existingLateCycleCrop15 A L H tr first15")&&crop.includes("odd_five_fourteen_fiber (A 15 9) (H 15 10) (A 16 8)"),{source:api.source});
 eq("no interval premise",api.scope.interval_premise,false);
 eq("no margin premise",api.scope.margin_premise,false);
 eq("no Carry premise",api.scope.Carry_premise,false);
 eq("no realizability claim",api.scope.realizability_claim,false);
 return {schema:"e8-late-first-cycle-independent-source-api-dependency-checks-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:api.source,check_count:checks.length,checks,own_declarations:decls,complete_supplier_count:31,original_records_checked:100,accepted_records_checked:101,logical_modules:105,original_acquisitions:0,binary_reads:0,compiler_invocations:0,ref_writes:0};
}