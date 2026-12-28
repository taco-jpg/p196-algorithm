function verifyLeading716(texts,meta,H,G){
 const checks=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ck=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,...(detail===null?{}:{detail})});if(!ok)throw Error("FAIL "+id);};
 const pin=t=>G.textPin(t),old=texts.old,cur=texts.source,delta=JSON.parse(texts.delta),api=JSON.parse(texts.priorAPI),deps=JSON.parse(texts.priorDeps),req=JSON.parse(texts.required),map=JSON.parse(texts.map),admission=JSON.parse(texts.admission),prior=JSON.parse(texts.prior),binding=meta.binding;
 for(const[k,t]of Object.entries(texts))ck("full ordinary identity "+k,same(pin(t),meta.pins[k]),meta.pins[k]);
 ck("source exact requested pin",pin(cur).git_blob==="33ef4d12451c2064fc0b31e7c9c15c88109afb9d");
 ck("baseline exact failed source",pin(old).git_blob==="76b791928420da65d0c71833a24d3f37854634e5");
 ck("exact four declared repairs",delta.edits.length===4&&same(delta.edits.map(x=>x.key),["structure_constructor","finite_decidability_unfold","incoming_quotient_lower_bound","outgoing_quotient_lower_bound"]));
 const occurrence=(t,s)=>t.split(s).length-1;
 let forward=old;
 const regions=[];
 for(const e of delta.edits){
  ck("unique forward region "+e.key,occurrence(forward,e.old)===1);
  const at=forward.indexOf(e.old);
  forward=forward.replace(e.old,e.replacement);
  regions.push({key:e.key,before:e.old,after:e.replacement,before_pin:pin(e.old),after_pin:pin(e.replacement),sequential_start_utf16:at});
 }
 ck("complete forward source",forward===cur);
 let reverse=cur;
 for(const e of [...delta.edits].reverse()){ck("unique reverse region "+e.key,occurrence(reverse,e.replacement)===1);reverse=reverse.replace(e.replacement,e.old);}
 ck("complete reverse source",reverse===old);
 ck("delta before identity",same(delta.source_before,pin(old)));ck("delta after identity",same(delta.source_after,pin(cur)));
 ck("delta compiler-log identity",same(delta.complete_strict_compiler_log,pin(texts.log)));
 const commands=t=>[...t.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:macro|structure|theorem|def|lemma|abbrev|inductive|instance)\b.*$/gm)].map(m=>({text:m[0],start:m.index}));
 const lineSet=(t,re)=>[...t.matchAll(re)].map(m=>m[0]);
 ck("all 21 command lines unchanged",commands(old).length===21&&same(commands(old).map(x=>x.text),commands(cur).map(x=>x.text)));
 ck("imports unchanged",same(lineSet(old,/^import .+$/gm),lineSet(cur,/^import .+$/gm)));
 ck("sole CropClock direct import",same(lineSet(cur,/^import .+$/gm),["import P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]));
 ck("all options unchanged",same(lineSet(old,/^set_option .+$/gm),lineSet(cur,/^set_option .+$/gm)));
 ck("fixed options exact",same(lineSet(cur,/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
 ck("namespace and opens unchanged",same(lineSet(old,/^(?:namespace|end |open ).*$/gm),lineSet(cur,/^(?:namespace|end |open ).*$/gm)));
 const expectedNames=["returning_phase_eight_seven_sixteen_second_profile","returning_phase_eight_seven_sixteen_second_cover"];
 ck("two ordered axiom selectors",same(lineSet(cur,/^#print axioms .+$/gm),expectedNames.map(n=>"#print axioms "+n)));
 ck("no placeholders or new computation escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b/.test(cur));
 ck("both unavailable tactics removed",occurrence(old,"by_contra")===2&&!cur.includes("by_contra"));
 const headerOf=(def,kind,name)=>{
  let stop;
  if(kind==="macro"||def.startsWith("macro "))stop=def.indexOf("=>");
  else if(kind==="structure"||/^(?:private )?structure /.test(def))stop=def.indexOf(" where");
  else if(["odd_even_high_certificate","even_eight_preimage_certificate"].includes(name)){const m=/\s:=\s*by\b/.exec(def);stop=m?m.index:-1;}
  else stop=def.indexOf(":=");
  if(stop<0&&name==="exitCarry")stop=def.indexOf("\n  |");
  if(stop<0)throw Error("No exact declaration delimiter "+name);
  return def.slice(0,stop).trimEnd();
 };
 const normalize=(d,source,definition)=>{
  const start=source.indexOf(definition);ck("unique complete declaration "+d.name+" "+pin(source).git_blob.slice(0,8),start>=0&&occurrence(source,definition)===1);
  const header=headerOf(definition,d.kind,d.name);
  return {...d,start_utf16:start,end_utf16:start+definition.length,type_end_utf16:start+header.length,header,definition,header_pin:pin(header),definition_pin:pin(definition)};
 };
 const currentDecl=[],oldDecl=[],headerQualifications=[],changed=[];
 for(const d of api.declarations){
  ck("historical complete own slice "+d.name,old.slice(d.start_utf16,d.end_utf16)===d.definition);
  ck("historical own full pin "+d.name,same(pin(d.definition),d.definition_pin));
  const before=normalize(d,old,d.definition);oldDecl.push(before);
  let after=d.definition;
  for(const e of delta.edits)if(after.includes(e.old))after=after.replace(e.old,e.replacement);
  const now=normalize(d,cur,after);currentDecl.push(now);
  ck("complete actual header unchanged "+d.name,before.header===now.header);
  ck("current exact header boundary "+d.name,cur.slice(now.start_utf16,now.type_end_utf16)===now.header);
  ck("current exact declaration boundary "+d.name,cur.slice(now.start_utf16,now.end_utf16)===now.definition);
  if(d.header!==before.header||d.type_end_utf16!==before.type_end_utf16)headerQualifications.push({scope:"historical_own_API_only",name:d.name,old_header:d.header,complete_header:before.header,old_type_end_utf16:d.type_end_utf16,complete_type_end_utf16:before.type_end_utf16,source_bytes_changed:false});
  if(before.definition!==now.definition)changed.push(d.name);
  if(expectedNames.includes(d.name))ck("entire public declaration unchanged "+d.name,before.definition===now.definition);
 }
 ck("exact three changed proof bodies",same(changed,["actual_two_cell_trace","odd_even_high_certificate","actual_second_pair_step"]));
 ck("18 complete declarations unchanged",currentDecl.length-changed.length===18);
 ck("two let-bound historical header qualifications",headerQualifications.filter(x=>x.old_header!==x.complete_header).length===2);
 ck("complete first finite header retains both lets",currentDecl.find(d=>d.name==="odd_even_high_certificate").header.includes("let z :=")&&currentDecl.find(d=>d.name==="odd_even_high_certificate").header.endsWith("PairStep x.val t.val z"));
 ck("complete second finite header retains both lets",currentDecl.find(d=>d.name==="even_eight_preimage_certificate").header.includes("let x :=")&&currentDecl.find(d=>d.name==="even_eight_preimage_certificate").header.endsWith("(a=7 ∧ b.val=9 ∧ t.val=1 ∧ x=17)"));
 const supplierByModule={};
 for(const s of api.supplier_sources){
  const t=texts[s.key];ck("complete accepted supplier "+s.module,same(pin(t),s.source));
  ck("supplier source matches complete accepted record "+s.module,req.records[s.module]?.source_sha256===pin(t).sha256);
  supplierByModule[s.module]=t;
 }
 const supplierSpans=[];
 for(const d of api.consumed_supplier_spans){
  const t=supplierByModule[d.module];
  ck("historical complete supplier slice "+d.module+"."+d.name,t.slice(d.start_utf16,d.end_utf16)===d.definition);
  ck("historical supplier full pin "+d.module+"."+d.name,same(pin(d.definition),d.definition_pin));
  const now=normalize(d,t,d.definition);
  ck("current exact supplier header "+d.module+"."+d.name,t.slice(now.start_utf16,now.type_end_utf16)===now.header);
  if(d.header!==now.header||d.type_end_utf16!==now.type_end_utf16)headerQualifications.push({scope:"historical_supplier_API_only",module:d.module,name:d.name,old_header:d.header,complete_header:now.header,old_type_end_utf16:d.type_end_utf16,complete_type_end_utf16:now.type_end_utf16,source_bytes_changed:false});
  supplierSpans.push(now);
 }
 ck("all 48 complete supplier declarations bound",supplierSpans.length===48);
 for(const a of api.exact_private_aliases){
  const own=currentDecl.find(d=>d.name===a.alias),leaf=a.declaration.split(".").at(-1),supplier=supplierSpans.find(d=>d.module===a.module&&d.name===leaf);
  ck("exact private macro "+a.alias,own?.definition===a.macro_text&&same(pin(a.macro_text),a.macro_pin));
  ck("private macro supplier exists "+a.alias,!!supplier&&supplier.private===true);
 }
 ck("eight fixed private aliases",api.exact_private_aliases.length===8);
 ck("inherited edge alias exact",supplierSpans.find(d=>d.name==="existingLocalColumnEdge").definition.includes("`NeutralNineCap.EightBulkPrefixReturn.periodic_edge"));
 const cropAcceptance=JSON.parse(texts.cropAcceptance);
 ck("accepted Crop source identity",same(cropAcceptance.source,pin(texts.crop_source)));
 ck("accepted Crop object hash matches actual record",cropAcceptance.object.sha256===req.records["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"].object_sha256);
 ck("accepted Crop actual strict replay audit",cropAcceptance.proof_actions.length===3&&cropAcceptance.proof_actions.every(x=>x.pass===true)&&same(cropAcceptance.axioms,["propext","Classical.choice","Quot.sound"]));
 for(const n of ["returning_first_cap_before_crop_profile","returning_phase_eight_first_cap_range"]){const a=cropAcceptance.statements.find(x=>x.name.endsWith("."+n));const sp=supplierSpans.find(x=>x.name===n);ck("consumed accepted Crop exact statement "+n,a?.statement.trimEnd()===sp.header);}
 for(const p of prior.public_types){ck("prior genuine full public type exact "+p.name,currentDecl.find(x=>p.name.endsWith("."+x.name))?.header===p.statement);}
 ck("accepted map exact count",Object.keys(map).length===623);
 ck("required exact count",Object.keys(req.records).length===101&&req.count===101);
 ck("prior exact record set",same(Object.keys(req.records).sort(),Object.keys(deps.records).sort()));
 ck("original100 plus Crop",req.original_record_count===100&&req.accepted_crop_count===1);
 ck("no pending imported providers",api.pending_provider_count===0&&deps.pending_provider_count===0&&req.pending_external_source_dependencies.length===0);
 const order=[],seen=new Set(),active=new Set(),toolchain=new Set();
 function dfs(m){if(!m.startsWith("P196.")){toolchain.add(m);return;}ck("dependency present "+m,!!req.records[m]);if(seen.has(m))return;ck("dependency acyclic "+m,!active.has(m));active.add(m);for(const x of req.records[m].imports)dfs(x);active.delete(m);seen.add(m);order.push(m);}
 dfs("P196.NeutralNineCap.EightBulkLeftBoundaryCropClock");
 ck("complete dependency walk count",order.length===101);ck("original exact DFS order",same(order,deps.required_order));
 for(const m of order){
  const r=req.records[m];
  ck("complete admitted record exact "+m,same(r,map[m]));
  ck("complete prior record exact "+m,same(r,deps.records[m]));
  ck("source path exact "+m,r.source==="sources/"+m.replaceAll(".","/")+".lean");
  ck("object path exact "+m,r.object==="lib/"+m.replaceAll(".","/")+".olean");
  ck("source object digests retained "+m,/^[0-9a-f]{64}$/.test(r.source_sha256)&&/^[0-9a-f]{64}$/.test(r.object_sha256));
  for(const d of r.imports.filter(x=>x.startsWith("P196.")))ck("dependency before consumer "+m+" <- "+d,order.indexOf(d)<order.indexOf(m));
 }
 const trace=currentDecl.find(d=>d.name==="TwoCellTrace").definition;
 const fields=[...trace.matchAll(/^  (\w+) :/gm)].map(m=>m[1]);
 ck("exact seven structure fields",same(fields,["bounds","high_bits","low","high","step","left_low","even_bulk"]));
 const actual=currentDecl.find(d=>d.name==="actual_two_cell_trace").definition;
 ck("constructor seven positional goals",actual.includes("refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩"));
 ck("constructor seven ordered proof bullets",[...actual.matchAll(/^  ·/gm)].length===7);
 ck("same positive return and width two",actual.includes("(hk : 0<k)")&&actual.includes("ReturningRightCaps (304*k) R")&&actual.includes("(hw : 2≤(R 0).length)"));
 ck("same actual reverse inlet",actual.includes("(fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j)"));
 ck("low and high strict source bound contract",supplierSpans.filter(d=>["low_succ","high_succ"].includes(d.name)).every(d=>d.header.includes("(hj : j<Q.length)")));
 ck("interior rule source target bounds retained",supplierSpans.find(d=>d.name==="right_cap_interior_step").header.includes("(hsource : j<Q.length)")&&actual.includes("(by rw [crop,Nat.sub_zero,length]; omega)"));
 ck("phase8 through14 zero crop exact split",actual.includes("u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14")&&actual.includes("(rightFrameAt u).targetLeft.length=0"));
 const pair=currentDecl.find(d=>d.name==="actual_second_pair_step").definition;
 ck("typed normalized current scan",pair.includes("have inScan : H u 9=(A u 9+H u 10)/10 :="));
 ck("typed normalized successor scan",pair.includes("have outScan : H (u+2) 9=(A (u+2) 9+H (u+2) 10)/10 :="));
 ck("actual entering bits retained",pair.includes("(enter : H u 9=1) (nextEnter : H (u+2) 9=1)"));
 ck("direct incoming quotient proof exact",pair.includes("have inLarge : 10≤A u 9+H u 10 := by omega"));
 ck("direct outgoing quotient proof exact",pair.includes("have outLarge : 10≤A (u+2) 9+H (u+2) 10 := by omega"));
 ck("same correlated scans in scalar call",pair.includes("(A u 9) (H u 10) (H (u+1) 10) (H (u+2) 10)")&&pair.includes("inLarge outLarge eqOdd eqEven"));
 const cert=currentDecl.find(d=>d.name==="odd_even_high_certificate").definition;
 ck("finite predicate unfolded before ordinary decide",cert.endsWith("  unfold PairStep\n  decide"));
 ck("PairStep complete body unchanged",oldDecl.find(d=>d.name==="PairStep").definition===currentDecl.find(d=>d.name==="PairStep").definition);
 const profile=currentDecl.find(d=>d.name===expectedNames[0]).definition;
 for(const s of ["crop.2.2.2.2.2","crop.2.2.2.1","crop.2.1","actual_second_pair_step A L H tr 9","actual_second_pair_step A L H tr 11","actual_second_pair_step A L H tr 13"])ck("actual Crop/pair attachment "+s,profile.includes(s));
 const errors=[...texts.log.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(m=>({line:Number(m[1]),column:Number(m[2]),message:m[3]}));
 ck("all seven actual diagnostic events retained",errors.length===7&&same(errors.map(x=>[x.line,x.column]),[[90,64],[90,9],[85,71],[170,2],[230,5],[229,36],[189,45]]));
 ck("original rejected axiom outputs preserved",occurrence(texts.log,"sorryAx")===2);
 ck("saved log same normalized scans",texts.log.includes("inScan : H u 9 = (A u 9 + H u 10) / 10")&&texts.log.includes("outScan : H (u + 2) 9 = (A (u + 2) 9 + H (u + 2) 10) / 10"));
 ck("original failure non-timeout",delta.strict_failure.exit_code===1&&delta.strict_failure.wall_timeout===false&&delta.strict_failure.stage==="strict-build-0");
 ck("prior source review source-only retained",texts.prior.includes("UNCOMPILED"));
 ck("actual source01 authority preserved",texts.admission.includes("76b791928420da65d0c71833a24d3f37854634e5"));
 ck("ROOT155 exact parent",binding.parent.sha==="fcd283d24b6d146fc3a0a49aadd02ab2ddbf67e9"&&binding.parent.tree.sha==="988aee3229a27eb1ad8de7a25ef77a72f2d2b2cc");
 ck("ROOT155 exact source leaf",binding.leaf.sha===pin(cur).git_blob&&binding.leaf.mode==="100644"&&binding.leaf.type==="blob");
 for(const n of binding.complete_path_nodes)ck("complete canonical ROOT155 path "+n.path,!n.truncated&&G.treeHash(n.tree)===n.sha);
 const currentAPI={schema:"p196.e8-leading716-source02-genuine-complete-api.v1",status:"SOURCE_REPAIR_PASS_UNCOMPILED",module:api.module,source:pin(cur),historical_source:pin(old),source_imports:lineSet(cur,/^import .+$/gm),options:lineSet(cur,/^set_option .+$/gm),declarations:currentDecl,own_declaration_count:currentDecl.length,public_types:currentDecl.filter(d=>expectedNames.includes(d.name)).map(d=>({name:d.name,header:d.header,header_pin:d.header_pin,definition_pin:d.definition_pin})),public_endpoint_count:2,supplier_sources:api.supplier_sources,consumed_supplier_spans:supplierSpans,consumed_supplier_span_count:supplierSpans.length,exact_private_aliases:api.exact_private_aliases,inherited_private_aliases:api.inherited_private_aliases,accepted_prerequisite_count:101,pending_provider_count:0,historical_API_header_qualifications:headerQualifications,proof_status:"UNCOMPILED_NO_NATIVE_ACCEPTANCE"};
 const comparison={schema:"p196.e8-leading716-source02-genuine-exact-comparison.v1",source_before:pin(old),source_after:pin(cur),complete_forward_inverse:true,complete_reverse_inverse:true,regions,actual_unchanged_headers:currentDecl.length,unchanged_full_declarations:18,changed_proof_declarations:changed,public_complete_declarations_unchanged:2,diagnostic_events:errors,diagnostic_mapping:[{events:[0,1,2],repair:"structure_constructor",observed:true},{events:[3],repair:"finite_decidability_unfold",observed:true},{events:[4,5,6],repair:"incoming_quotient_lower_bound",observed:true},{events:[],repair:"outgoing_quotient_lower_bound",observed:false,classification:"SAME_UNAVAILABLE_TACTIC_PATTERN_REMOVED_PREVENTATIVELY"}],historical_API_header_qualifications:headerQualifications,scope:"No imports, assumptions, options, structure fields, PairStep predicate, public types or public proof bodies changed."};
 const currentDependencies={schema:"p196.e8-leading716-source02-genuine-complete101.v1",status:"EXACT_ADMITTED_CROP623_RECORDS_SOURCE_ONLY",target:api.module,target_source:pin(cur),direct_imports:["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"],accepted_dependency_count:101,pending_provider_count:0,records:req.records,dependency_before_consumer_order:order,original100_count:100,accepted_crop_count:1,admitted_input:deps.admitted_input,source01_admission:pin(texts.admission),accepted_crop:deps.accepted_crop,required_records_authority:pin(texts.required),historical_source_dependency_descriptor:pin(texts.priorDeps),historical_classifications_retained:true,accepted_object_union_created:false,source02_emitted_commit:null,source02_emitted_tree:null,source02_emitted_plan:null,source02_emitted_bundle:null,source02_native_acceptance:null,toolchain_imports:[...toolchain].sort(),compiler_calls:0,original_acquisitions:0};
 return {status:"PASS_SOURCE_REPAIR_UNCOMPILED",pass_count:checks.length,fail_count:0,checks,currentAPI,comparison,currentDependencies};
}
