(function independentInterface(input,pinText){
 const checks=[];function test(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error(id);}
 const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x),eq=(x,y)=>stable(x)===stable(y);
 const docs=Object.fromEntries(input.documents.map(x=>[x.role,x])),byHash=Object.fromEntries(input.documents.map(x=>[x.pin.git_blob,x.text])),obj=r=>JSON.parse(docs[r].text),text=docs.source.text;
 const api=obj("api"),dep=obj("dependencies"),req=obj("required102"),accept=obj("heads_admission"),target=obj("heads_target"),contract=obj("contract"),packet=obj("packet");
 for(const d of input.documents){const p=pinText(d.text);for(const k of ["git_blob","sha256","bytes"])test("full-input/"+d.role+"/"+k,p[k]===d.pin[k]);}
 function noComments(s){let out="",i=0,depth=0,str=false;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(str){out+=s[i];if(s[i]==="\\"&&i+1<s.length){out+=s[++i];i++;}else{if(s[i]==='"')str=false;i++;}}else if(s.slice(i,i+2)==="/-"){depth=1;out+="  ";i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else{if(s[i]==='"')str=true;out+=s[i++];}}test("balanced-lexical-scope/"+s.length,!depth&&!str);return out;}
 const mask=noComments(text),heads=[...mask.matchAll(/^(private\s+)?(abbrev|def|theorem)\s+([^\s(:]+)/gm)];
 test("91-independent-declaration-starts",heads.length===91&&api.own_declarations.length===91);
 test("sole-import",eq([...mask.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]));
 test("single-namespace",eq([...mask.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]),["NeutralNineCap.EightBulkPhaseEightCropThirtySevenExclusion"]));
 test("single-end",eq([...mask.matchAll(/^end\s+(\S+)/gm)].map(x=>x[1]),["NeutralNineCap.EightBulkPhaseEightCropThirtySevenExclusion"]));
 test("no-proof-hole-or-executable-metaprogram",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|partial|opaque)\b/.test(mask));
 test("exact-source-options",eq([...mask.matchAll(/^set_option[^\n]*/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
 for(let i=0;i<heads.length;i++){const h=heads[i],a=api.own_declarations[i],next=i+1<heads.length?heads[i+1].index:mask.indexOf("#print",h.index);let end=next;while(/\s/.test(mask[end-1]))end--;
  test("own-location/"+a.name,a.name===h[3]&&a.kind===h[2]&&a.private===!!h[1]&&a.start_utf16===h.index&&a.end_utf16===end);
  test("own-whole-body/"+a.name,text.slice(a.start_utf16,a.end_utf16)===a.text&&eq(pinText(a.text),a.complete_body_computed_pin));
  test("own-header/"+a.name,a.header_start_utf16===a.start_utf16&&a.header_end_utf16>a.start_utf16&&a.header_end_utf16<=a.end_utf16&&text.slice(a.header_start_utf16,a.header_end_utf16)===a.header&&eq(pinText(a.header),a.complete_header_computed_pin));
 }
 const endpoints=[["returning_phase_eight_fourteen_four_nine_ten_impossible",[14,4,9,10]],["returning_phase_eight_three_thirteen_nine_fourteen_impossible",[3,13,9,14]]];
 test("only-two-public-theorems",heads.filter(h=>h[2]==="theorem"&&!h[1]).length===2);
 for(const[name,seed]of endpoints){const a=api.public_definitions.find(d=>d.name.endsWith("."+name));
  const expected="theorem "+name+"\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n"+seed.map((v,j)=>"    (h"+j+" : cell (fullRow k R 8) "+(8+j)+"="+v+")").join("\n")+" : False";
  test("public-exact-type/"+name,!!a&&a.type===expected&&text.slice(a.start_utf16,a.type_end_utf16)===expected);
  test("public-whole-definition/"+name,text.slice(a.start_utf16,a.end_utf16)===a.definition&&eq(pinText(a.definition),a.definition_pin)&&eq(pinText(a.type),a.type_pin));
  const c=contract.public_endpoints.find(e=>e.name===a.name);test("contract-type/"+name,!!c&&c.type===expected&&eq(c.type_pin,a.type_pin));
  test("complete-product-attachment/"+name,a.definition.endsWith("exact Or."+(seed[0]===14?"inl":"inr")+" (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))"));
 }
 test("print-list",eq([...mask.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpoints.map(x=>x[0])));
 test("source-api-packet-binding",eq(pinText(text),api.source)&&eq(api.source,dep.source)&&eq(api.source,packet.source)&&eq(api.source,contract.source)&&eq(pinText(docs.api.text),dep.api));
 test("uncompiled-no-runtime-input",api.compile_executed===false&&api.actual_input_map===null&&dep.new_source_compiled===false&&dep.new_source_object===null&&dep.synthetic_runtime_union===false&&dep.minimal_runtime_prerequisite.compatible_successor_map===null&&packet.source_object===null);
 test("pending-imports-empty",api.pending_provider_imports.length===0&&dep.pending_provider_imports.length===0&&!dep.pending_complement_theorem_used&&!dep.pending_composition_theorem_used);
 test("15-complete-supplier-files",api.complete_supplier_files.length===15);
 for(const f of api.complete_supplier_files){const s=byHash[f.pin.git_blob];test("supplier-full/"+f.module,typeof s==="string"&&eq(pinText(s),f.pin));
  test("supplier-imports/"+f.module,eq([...noComments(s).matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),f.imports));
  test("supplier-accepted-source/"+f.module,dep.logical_provider_records[f.module]?.source_sha256===f.pin.sha256);
 }
 test("58-complete-supplier-regions",api.supplier_declarations.length===58);
 for(const d of api.supplier_declarations){const s=byHash[d.source.git_blob],k=d.module+"."+d.name;
  test("supplier-span/"+k,typeof s==="string"&&s.slice(d.start_utf16,d.end_utf16)===d.text&&eq(pinText(d.text),d.complete_body_computed_pin));
  test("supplier-header/"+k,d.header_start_utf16===d.start_utf16&&d.header_end_utf16<=d.end_utf16&&s.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&eq(pinText(d.header),d.complete_header_computed_pin));
  test("supplier-independent-anchor/"+k,/^(?:private\s+)?(?:def|theorem|lemma|abbrev|macro|structure|inductive)\b/.test(d.text)&&d.text.slice(0,d.text.indexOf("\n")<0?d.text.length:d.text.indexOf("\n")).includes(d.name));
 }
 test("seven-private-aliases",api.private_aliases.length===7);
 for(const a of api.private_aliases){const provider=api.complete_supplier_files.find(f=>f.module===a.target_module),s=byHash[a.defining_source.git_blob],t=provider&&byHash[provider.pin.git_blob],short=a.target_name.split(".").pop();
  test("alias-definition/"+a.name,s.slice(a.defining_span.start_utf16,a.defining_span.end_utf16)===a.full_definition&&eq(pinText(a.full_definition),a.computed_pin));
  test("alias-exact-resolution/"+a.name,a.target_private_name_scheme==="Lean.mkPrivateNameCore"&&a.full_definition.includes("`"+a.target_module)&&a.full_definition.includes("`"+a.target_name)&&new RegExp("^private (?:theorem|def|abbrev) "+short+"\\b","m").test(t));
 }
 test("47-physical-source-copies",api.source_level_reuse.length===47);
 const old=docs.reuse_source.text;
 for(const r of api.source_level_reuse){const before=old.slice(r.old_span.start_utf16,r.old_span.end_utf16),after=text.slice(r.new_span.start_utf16,r.new_span.end_utf16);
  test("reused-complete-region/"+r.name,before===after&&eq(pinText(after),r.complete_body_computed_pin));
  test("reuse-is-not-proof-import/"+r.name,r.source==="737bec64b81e040acc18dd5e0596dcc27d89a120"&&r.source_status==="SOURCE_ONLY_UNCOMPILED"&&r.theorem_import===false&&r.byte_identical===true);
 }
 test("accepted-heads-root",accept.status==="ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE"&&eq(dep.additional_accepted_native_provider.root_admission,pinText(docs.heads_admission.text)));
 test("accepted-heads-source-object",accept.source.git_blob==="abe7ef02df68ac3becf4b86f21830c40ab33d631"&&accept.object.git_blob==="acd741bd37ca3266bf951a88fc89844bd0ca6251");
 test("original-target-retained",eq(dep.additional_accepted_native_provider.complete_target_record,target)&&eq(dep.additional_accepted_native_provider.target_receipt,pinText(docs.heads_target.text)));
 test("accepted-heads-original-gates",target.status==="passed"&&["build","replay","endpoint_audit"].every(k=>target[k].status==="passed"&&target[k].exit_code===0&&!target[k].wall_timeout)&&target.object_unchanged&&target.strict_object_and_replayed_object_identical);
 test("accepted-heads-axiom-scope",Object.keys(target.axioms).length===3&&Object.values(target.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)))&&target.source_sha256===accept.source.sha256&&target.object_sha256===accept.object.sha256);
 test("102-actual-records-preserved",req.record_count===102&&eq(req.records,dep.base_actual_input.complete_records)&&eq(req.topological_order,dep.base_actual_input.preserved_order));
 for(const[name,rec]of Object.entries(req.records))test("accepted-record/"+name,eq(rec,dep.logical_provider_records[name]));
 const head=dep.logical_provider_records[api.imports[0]];
 test("separate-heads-record",head.source_sha256===accept.source.sha256&&head.object_sha256===accept.object.sha256&&eq(head.endpoints,target.endpoints)&&head.provenance.actual_runtime_record===null&&head.provenance.actual_successor_runtime_map===null);
 const visited=new Set(),active=new Set(),order=[],external=new Set();
 function visit(m){if(!dep.logical_provider_records[m]){external.add(m);return;}if(visited.has(m))return;test("acyclic/"+m,!active.has(m));active.add(m);for(const n of dep.logical_provider_records[m].imports)visit(n);active.delete(m);visited.add(m);order.push(m);}
 visit(api.imports[0]);
 test("complete-logical-closure",Object.keys(dep.logical_provider_records).length===103&&order.length===103&&eq(order,dep.logical_topological_order)&&eq(order.concat(api.module),dep.full_source_closure_order)&&dep.full_source_closure_count===104);
 for(const[m,rec]of Object.entries(dep.logical_provider_records))for(const n of rec.imports)if(dep.logical_provider_records[n])test("dependency-edge/"+n+"->"+m,order.indexOf(n)<order.indexOf(m));
 test("external-imports-exact",eq([...external].sort(),[...dep.external_imports].sort()));
 test("actual-seam-map-unmodified",eq(req.actual_map,dep.base_actual_input.map));
 return {schema:"p196.e8.crop37.independent-interface-checks.v1",status:"PASS_SOURCE_API_ACCEPTED_DEPENDENCIES_UNCOMPILED",check_count:checks.length,failed:0,checks,logical_prerequisites:103,runtime_map:null,source:api.source,compiler_executed:false,accepted_proof_replayed:false};
})
