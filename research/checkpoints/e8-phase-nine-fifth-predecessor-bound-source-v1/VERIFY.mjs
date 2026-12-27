/** Static source/identity and bounded arithmetic verification only. No compiler, runtime, network, original or opaque-object access. Call verify(evidence, textPin) with the exact ordinary Git payloads named by VERIFY_INPUTS.json and a Git/SHA256/UTF8 textPin implementation. */
export function verify(e,pin) {
  const checks=[], check=(name,ok,detail={})=>{if(!ok)throw Error(name);checks.push({check:name,result:"PASS",detail});};
  const stable=x=>JSON.stringify(sort(x));function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
  const eq=(a,b)=>stable(a)===stable(b);
  const source=e.source, api=e.api, dep=e.dependencies, record=dep.complete_accepted_records;
  check("source.exact",{...pin(source)}.git_blob==="278e6096e853373c1afbc07cc7cd40e5b6e25e38",pin(source));
  check("source.api_identity",eq(pin(source),api.source));
  check("source.dependencies_identity",eq(pin(source),dep.source));
  const imports=[...source.matchAll(/^import (\S+)/gm)].map(m=>m[1]);
  check("source.import_only_accepted_Carry",eq(imports,["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"]));
  for(const [key,value] of Object.entries({autoImplicit:"false","Elab.async":"false",maxHeartbeats:"4000000",maxRecDepth:"1000"}))
    check("source.option."+key,source.includes("set_option "+key+" "+value));
  check("source.raw_gate",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source));
  const ds=[...source.matchAll(/^(private )?(theorem|def|macro|structure) (?:"([^"]+)"|([A-Za-z0-9_]+))/gm)];
  check("source.eight_declarations",ds.length===8&&api.own_declarations.length===8);
  check("source.six_private_two_public",ds.filter(m=>m[1]).length===6&&api.public_types.length===2);
  for(const d of api.own_declarations){
    check("own.full_span."+d.name,source.slice(d.start_utf16,d.end_utf16)===d.text,{start_utf16:d.start_utf16,end_utf16:d.end_utf16});
    check("own.pin."+d.name,eq(pin(d.text),d.pin));
    check("own.header."+d.name,d.text.slice(0,d.text.indexOf(":=")+2)===d.header);
  }
  for(const d of api.public_types){
    const short=d.name.split(".").at(-1), own=api.own_declarations.find(x=>x.name===short);
    check("public.exact_type."+short,!!own&&!own.private&&own.header===d.header&&eq(pin(d.header),d.pin));
    check("public.same_return_scope."+short,d.header.includes("(hk : 0<k)")&&d.header.includes("ReturningRightCaps (304*k) R")&&d.header.includes("(hw : 5≤(R 0).length)")&&["4=6","3=10","2=10","1=6"].every(s=>d.header.includes("capCell k R 9 "+s)));
    check("public.print."+short,source.includes("#print axioms "+short));
  }
  check("source.two_prints",[...source.matchAll(/^#print axioms /gm)].length===2);
  check("source.minimum_width_is_conditional",api.public_types[0].header.includes("((R 0).length=5 →")&&api.public_types[0].header.includes("capCell k R 9 5=1 ∧ fifthLastLowAtNine k R=1"));
  check("source.final_upper_bound",api.public_types[1].header.endsWith("capCell k R 9 5≤10 :="));
  check("suppliers.thirteen_full_sources",api.complete_supplier_source_files.length===13);
  for(const s of api.complete_supplier_source_files){
    const t=e.suppliers[s.role];check("supplier.full_identity."+s.role,typeof t==="string"&&eq(pin(t),s.pin));
    check("supplier.exact_accepted_record."+s.role,record[s.module]?.source_sha256===s.pin.sha256);
    check("supplier.exact_imports."+s.role,eq([...t.matchAll(/^import (\S+)/gm)].map(m=>m[1]),s.imports)&&eq(s.imports,record[s.module].imports));
  }
  check("suppliers.fifty_three_complete_spans",api.complete_consumed_supplier_spans.length===53);
  for(const d of api.complete_consumed_supplier_spans){
    const t=e.suppliers[d.role];
    check("supplier.full_span."+d.role+"."+d.name,t.slice(d.start_utf16,d.end_utf16)===d.text);
    check("supplier.span_pin."+d.role+"."+d.name,eq(pin(d.text),d.pin));
    check("supplier.header_prefix."+d.role+"."+d.name,d.text.startsWith(d.header));
  }
  const aliases=api.complete_consumed_supplier_spans.filter(s=>s.kind==="macro");
  check("aliases.fourteen_inherited",aliases.length===14&&api.inherited_private_alias_count===14&&api.new_private_alias_count===0);
  for(const a of aliases){
    const names=[...a.text.matchAll(/`([A-Za-z0-9_.]+)/g)].map(m=>m[1]);check("alias.two_exact_qualified_names."+a.name,names.length===2,names);
    const target=api.complete_consumed_supplier_spans.find(s=>s.kind!=="macro"&&s.module===names[0]&&s.name===names[1].split(".").at(-1));
    check("alias.private_target."+a.name,!!target&&target.private);
    check("alias.used_exactly_in_source."+a.name,source.includes(a.name));
  }
  check("input.complete624_count",Object.keys(e.map).length===624);
  check("dependencies.complete104_count",Object.keys(record).length===104&&dep.accepted_record_count===104);
  check("dependencies.same_prior_required104",eq(record,e.required.records));
  for(const [module,r]of Object.entries(record)){
    check("dependency.exact_entire_record."+module,eq(r,e.map[module]));
    check("dependency.source_object_paths."+module,r.source==="sources/"+module.replaceAll(".","/")+".lean"&&r.object==="lib/"+module.replaceAll(".","/")+".olean");
    check("dependency.sha_shapes."+module,/^[a-f0-9]{64}$/.test(r.source_sha256)&&/^[a-f0-9]{64}$/.test(r.object_sha256));
  }
  const visited=new Set(),active=new Set(),external=new Set(),order=[];
  function dfs(m){if(visited.has(m))return;if(!record[m]){external.add(m);return;}if(active.has(m))throw Error("cycle "+m);active.add(m);record[m].imports.forEach(dfs);active.delete(m);visited.add(m);order.push(m);}
  imports.forEach(dfs);
  check("dependencies.exact_transitive104",visited.size===104&&eq([...visited].sort(),Object.keys(record).sort()));
  check("dependencies.topological_order",eq(order,dep.topological_accepted_order));
  check("dependencies.only_toolchain_external",eq([...external].sort(),["Lean.PrivateName","Std"]));
  check("dependencies.no_pending_or_map_union",dep.pending_provider_count===0&&dep.pending_provider_modules.length===0&&!dep.input_map_union&&!dep.canonical_new_map_created&&!dep.new_native_acceptance&&dep.compatible_input_exists);
  check("dependencies.Sixth_context_only",!dep.separate_context_only.imported&&!dep.separate_context_only.required_by_new_source&&!visited.has("P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"));
  for(const key of ["map","receipt","plan","reused_required_document"])check("input.complete_pin."+key,eq(pin(e.input_text[key]),dep.accepted_input[key]));
  const carry="P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement";
  check("input.failed_master_retained",e.plan.transport_artifact.master_status==="failed");
  check("input.only_Carry_added",eq(e.plan.transport_artifact.accepted_target_order,[carry])&&e.plan.transport_artifact.accepted_pair_count===624&&e.plan.transport_artifact.baseline_pair_count===623);
  check("input.Carry_source_object_exact",e.plan.transport_artifact.accepted_targets[carry].source_sha256===record[carry].source_sha256&&e.plan.transport_artifact.accepted_targets[carry].object_sha256===record[carry].object_sha256);
  for(const [key,p]of Object.entries({InputAdmission:dep.accepted_input.root,TailAcceptance:dep.supplier_acceptances.Tail,CarryAcceptance:dep.supplier_acceptances.Carry,SixthAcceptance:dep.separate_context_only.accepted_Sixth}))
    check("acceptance.full_text_identity."+key,eq(pin(e.acceptances[key]),p));
  let forward=e.draft;
  check("inverse.original_draft_pin",eq(pin(forward),e.inverse.baseline));
  e.inverse.regions.forEach((r,i)=>{check("inverse.forward_region."+i,forward.slice(r.start_utf16,r.start_utf16+r.old.length)===r.old);forward=forward.slice(0,r.start_utf16)+r.new+forward.slice(r.start_utf16+r.old.length);});
  check("inverse.full_forward_exact",forward===source);
  for(let i=e.inverse.regions.length-1;i>=0;i--){const r=e.inverse.regions[i];check("inverse.reverse_region."+i,forward.slice(r.start_utf16,r.start_utf16+r.new.length)===r.new);forward=forward.slice(0,r.start_utf16)+r.old+forward.slice(r.start_utf16+r.new.length);}
  check("inverse.full_reverse_exact",forward===e.draft);
  const terminal=[],last=[],ten=[],six=[],images=[],floor=n=>Math.floor(n/10);
  for(let d=0;d<=18;d++)for(let l=0;l<=1;l++)if(floor(d+l)+d%10===1){terminal.push({d,l});check("scalar.terminal."+d+"."+l,d===1||d===10);}
  for(const d of [1,10])for(let p=0;p<=18;p++)for(let e0=0;e0<=1;e0++){let l=floor(p+e0),h=floor(d);if((d+l)%10+(p+h)%10===6){last.push({d,p,e:e0});check("scalar.terminal_predecessor."+d+"."+p+"."+e0,p===5||p===14);}}
  for(const x of[5,14])for(let p=0;p<=18;p++)for(let e0=0;e0<=1;e0++)for(let r=0;r<=1;r++){let l=floor(p+e0),h=floor(x+r),out=(x+l)%10+(p+h)%10;if(out===10){ten.push({x,p,e:e0,r});check("scalar.ten_predecessor."+x+"."+p+"."+e0+"."+r,p===5||p===14);}if(out===6){six.push({x,p,e:e0,r});check("scalar.six_predecessor."+x+"."+p+"."+e0+"."+r,p===1||p===10);}}
  for(const z of[1,10])for(let p=0;p<=18;p++)for(let e0=0;e0<=1;e0++)for(let r=0;r<=1;r++){const l=floor(p+e0),h=floor(z+r),y=(z+l)%10+(p+h)%10;images.push({z,p,e:e0,r,y});check("scalar.fifth_upper."+z+"."+p+"."+e0+"."+r,y<=11);if(y===11)check("scalar.eleven_unique_fiber."+p+"."+e0+"."+r,z===1&&p===9&&e0===1);if(p===0)check("scalar.width_five_zero_predecessor."+z+"."+e0+"."+r,y===1);}
  check("scalar.fiber_counts",terminal.length===4&&last.length===8&&ten.length===16&&six.length===16&&images.length===152,{terminal:terminal.length,last:last.length,ten:ten.length,six:six.length,images:images.length});
  const requiredSnippets=[
    ["Rotation","def phase (t : Nat) : Nat := t%304"],
    ["Rotation","def shift (t : Nat) : Nat := (10*phase t/76)%8"],
    ["Rotation","(if phase t%2=0 then eightEven else eightOdd).rotateLeft (shift t)"],
    ["Rotation","(if phase t%2=0 then [1,0,1,0,0,0,1,1] else [0,1,0,1,1,1,0,0]).getD (shift t) 0"],
    ["Frontier","def eightEven : List Nat := [0,16,5,8,3,11,14,9]"],
    ["Frontier","def eightOdd : List Nat := [10,7,12,13,11,5,7,4]"],
    ["Literal","def f8 : Frame := ⟨1,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩"],
    ["Adapter","theorem frame8_eq : tableFrame 8 = f8 := rfl"],
    ["TraceExit","def exitCarry : List Nat → Nat → Nat\n  | [], c => c\n  | a::A,c => exitCarry A ((a+c)/10)"]
  ];requiredSnippets.forEach(([r,t],i)=>check("literal.exact_source."+i,e.suppliers[r].includes(t)));
  const word=u=>{const phase=u%304,shift=Math.floor(10*phase/76)%8,a=phase%2===0?[0,16,5,8,3,11,14,9]:[10,7,12,13,11,5,7,4];return a.slice(shift).concat(a.slice(0,shift));};
  const low=u=>{const p=u%304,s=Math.floor(10*p/76)%8;return(p%2===0?[1,0,1,0,0,0,1,1]:[0,1,0,1,1,1,0,0])[s];};
  const exit=(a,l)=>a.reduce((c,x)=>floor(x+c),l);
  check("width5.word8",eq(word(8),[16,5,8,3,11,14,9,0]),word(8));
  check("width5.word9",eq(word(9),[7,12,13,11,5,7,4,10]),word(9));
  check("width5.bulk_predecessor_zero",word(8)[7]===0);
  check("width5.lowIn8_zero",low(8)===0);
  check("width5.lowIn9_one",low(9)===1);
  check("width5.actual_fifth_low_one",exit(word(9),low(9))===1);
  const carries=[low(9)];for(const x of word(9))carries.push(floor(x+carries.at(-1)));check("width5.forward_scan_exact",eq(carries,[1,0,1,1,1,0,0,0,1]),carries);
  for(const w of[5,6,7,25,10000])for(let i=0;i<=4;i++){const j=3+w;check("index.corroboration."+w+"."+i,j+i===8+(w-(5-i))&&j+i<8+w&&j-1>=7&&j-1<8+w,{scope:"bounded corroboration only; Lean proof handles arbitrary width"});}
  check("source.actual_endpoint_scan",source.includes("rw [←hlen 8,List.drop_length]")&&source.includes("rw [←hlen 8,List.take_length]"));
  check("source.terminal_same_row",source.includes("have ht := even_edge_last_output 8 (periodicRow (304*k) R 8) (Q 9)")&&source.includes("1=L 8 5+A 8 4%10"));
  check("source.actual_predecessor_no_free_port",source.includes("let p := cell (Q 8) (j-1)")&&source.includes("let e := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)"));
  check("source.no_Sixth_dependency_or_new_alias",!source.includes("import P196.NeutralNineCap.EightBulkPhaseNineSixthProfile")&&!/^macro /m.test(source));
  return {schema:"p196.e8.phase-nine-fifth-predecessor-bound-static-checks.v1",status:"PASS_STATIC_AND_BOUNDED_ARITHMETIC_ONLY_UNCOMPILED",source:pin(source),check_count:checks.length,checks,scalar_fiber_counts:{terminal:terminal.length,last:last.length,ten:ten.length,six:six.length,images:images.length},compiled:false,native_result:null,actions:{compiler_calls:0,proof_replay_calls:0,original_archive_calls:0,original_log_calls:0,opaque_body_reads:0,ref_writes:0}};
}
