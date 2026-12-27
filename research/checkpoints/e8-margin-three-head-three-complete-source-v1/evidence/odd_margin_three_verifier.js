(function(input,G,P,H){
const out=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const check=(name,ok,detail)=>{out.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);};
const {files,api,dependencies:d,derivation:v}=input;
for(const [role,f]of Object.entries(files))check("complete ordinary text "+role,eq(G.textPin(f.text),f.pin),f.pin);
function span(x,f,label){
 check(label+" exact header",f.text.slice(x.start_utf16,x.type_end_utf16)===x.header&&x.type_end_utf16===x.start_utf16+x.header.length&&eq(G.textPin(x.header),x.header_pin),x.header_pin);
 check(label+" exact declaration",f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);
}
const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"];
for(const [i,t]of api.targets.entries()){
 const f=files[t.role],ds=P.declarations(f.text);
 check("target source "+t.module,eq(f.pin,t.source),t.source);
 check("complete own declarations "+t.module,eq(ds,t.declarations)&&ds.length===[14,13,5][i],ds.map(x=>x.name));
 ds.forEach(x=>span(x,f,t.module+"."+x.name));
 check("exact direct imports "+t.module,eq([...f.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports)&&eq(t.imports,d.logical_modules[t.module].imports),t.imports);
 check("strict unchanged options "+t.module,eq([...f.text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),options)&&eq(t.options,options),options);
 check("one namespace/end "+t.module,eq([...f.text.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[t.namespace])&&eq([...f.text.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[t.namespace]),t.namespace);
 const pubs=ds.filter(x=>!x.private).map(x=>({name:t.namespace+"."+x.name,header:x.header,header_pin:x.header_pin}));
 check("complete public types "+t.module,eq(pubs,t.public_types)&&pubs.length===[1,1,2][i],pubs.map(x=>x.name));
 const prints=[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>t.namespace+"."+m[1]);
 check("exact public print order "+t.module,eq(prints,t.printed_endpoints)&&eq(prints,pubs.map(x=>x.name)),prints);
 check("prints inside matching namespace "+t.module,f.text.lastIndexOf("#print axioms")<f.text.lastIndexOf("end "+t.namespace),t.namespace);
 check("no proof bypass "+t.module,!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(f.text).replace(/^#print axioms .*$/gm,"")),"SOURCE ONLY");
 for(const x of pubs)check("same positive304 return "+x.name,x.header.includes("(hk : 0<k)")&&x.header.includes("ReturningRightCaps (304*k) R"),x.header_pin);
}
check("three sources four endpoints thirtytwo declarations",api.module_count===3&&api.endpoint_count===4&&api.own_declaration_count===32,[3,4,32]);
for(const x of api.complete_supplier_declarations){check("supplier full source "+x.qualified_name,eq(files[x.role].pin,x.source),x.source);span(x,files[x.role],"supplier "+x.qualified_name);}
for(const x of [...api.private_aliases,...api.inherited_private_aliases]){
 const f=files[x.role],tick=String.fromCharCode(96);
 check("exact macro "+x.name+" "+(x.consumer_role??x.role),eq(f.pin,x.source)&&f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);
 check("macro actual private target "+x.name,x.supplier.private&&x.definition.includes(tick+x.supplier.qualified_name)&&x.definition.includes(tick+"P196."+x.supplier.qualified_name.slice(0,x.supplier.qualified_name.lastIndexOf("."))),x.supplier.qualified_name);
 span(x.supplier,files[x.supplier.role],"macro supplier "+x.name);
}
check("full supplier and macro counts",api.complete_supplier_count===48&&api.complete_supplier_declarations.length===48&&api.private_aliases.length===2&&api.inherited_private_aliases.length===9,[48,2,9]);
const before=files.late_prefix_initial.text,after=files.late_prefix_source.text;
const oldTuple="⟨a140,a141,a142,a143lo,a143hi⟩",newTuple="⟨a140,a141,_a142,_a143lo,_a143hi⟩";
check("six binder alpha rename forward",before.split(oldTuple).length-1===2&&before.split(oldTuple).join(newTuple)===after,files.late_prefix_alpha_inverse.pin);
check("six binder alpha rename reverse",after.split(newTuple).length-1===2&&after.split(newTuple).join(oldTuple)===before,files.late_prefix_initial.pin);
const old=JSON.parse(files.previous_dependencies.text);
for(const [name,r]of Object.entries(d.original622_records)){
 check("full original dictionary "+name,eq(r,old.original622_records[name]),G.textPin(JSON.stringify(r)+"\n"));
 check("exact original imports "+name,eq(r.imports,d.logical_modules[name].imports),r.imports);
}
check("102 exact original modules",d.original622_count===102&&Object.keys(d.original622_records).length===102&&eq(Object.keys(d.original622_records).sort(),Object.keys(old.original622_records).sort()),102);
for(const name of ["separate_native9","separate_crop","separate_core","separate_profile","separate_phase8"])check("separate accepted history "+name,eq(d[name],old[name]),G.textPin(JSON.stringify(d[name])+"\n"));
for(const x of d.complete_source_files){
 check("complete logical source "+x.module,eq(files[x.role].pin,x.source)&&eq(d.logical_modules[x.module].source,x.source),x.source);
 check("actual logical imports "+x.module,eq([...files[x.role].text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),d.logical_modules[x.module].imports),d.logical_modules[x.module].imports);
}
const targetSet=new Set(d.cohort_order),counts={};
for(const t of d.targets){
 const active=new Set(),seen=new Set(),order=[];
 function visit(n){if(!n.startsWith("P196."))return;if(seen.has(n))return;if(active.has(n))throw Error("cycle");const node=d.logical_modules[n];if(!node)throw Error("missing "+n);active.add(n);node.imports.forEach(visit);active.delete(n);seen.add(n);order.push(n);}visit(t.module);
 check("computed complete transitive order "+t.module,eq(order,t.logical_order)&&order.length===t.logical_count,order);
 const orig=order.filter(n=>d.original622_records[n]).length,sep=order.filter(n=>!d.original622_records[n]&&d.logical_modules[n].kind.startsWith("ACCEPTED")).length;
 const pend=order.filter(n=>!d.original622_records[n]&&!d.logical_modules[n].kind.startsWith("ACCEPTED")&&!targetSet.has(n)).length;
 check("exact prerequisite partition "+t.module,orig===t.original622_count&&sep===t.separate_accepted_count&&pend===t.external_pending_count,[orig,sep,pend,t.same_cohort_predecessors.length+1]);
 counts[t.role]=[orig,sep,pend,t.logical_count];
}
check("exact narrow foundation scopes",eq(counts.late_prefix_source,[100,1,5,107])&&eq(counts.odd_prefix_source,[100,1,5,108]),counts);
check("complete interval logical closure",eq(counts.source,[102,7,34,146])&&d.logical_module_count===146&&d.pending_provider_count===34&&d.accepted_dependency_count===109&&d.new_target_count===3&&Object.keys(d.logical_modules).length===146,counts.source);
check("entire repaired FourEdge selected",d.logical_modules["P196.NeutralNineCap.EightBulkFourEdgeLocalCycles"].source.git_blob==="ec013e25c4148406d558cfd2a8174f6b9e2a68ca"&&eq(d.logical_modules["P196.NeutralNineCap.EightBulkFourEdgeLocalCycles"].source,files.fouredge_repair.pin)&&files.fouredge.pin.git_blob==="1e8784cb0aa4bfcb8d484001798d5f6abe31a494",d.selected_fouredge_repair);
check("LEFT actual failure kept explicit",d.explicit_unresolved_source_prerequisite.status==="OBSERVED_NIL_CASE_STRICT_FAILURE_SEPARATE_REPAIR_IN_PROGRESS"&&eq(d.explicit_unresolved_source_prerequisite.source,files.left.pin),d.explicit_unresolved_source_prerequisite);
const src=files.source.text,foundation=files.late_prefix_source.text,early=files.odd_prefix_source.text;
check("same row trace foundations",[foundation,early].every(s=>s.includes("existingThreeFourLateActualTrace k R hk h hw")),"width4 actual source trace");
check("late actual profile invocation",foundation.includes("returning_phase_fifteen_second_cap_correlated_profile\n    k R hk h (by omega)"),files.late_profile.pin);
check("early exact accepted Crop invocations",early.includes("returning_first_cap_before_crop_profile k R hk h (by omega)")&&early.includes("returning_phase_eight_first_cap_range k R hk h (by omega)"),files.crop.pin);
check("preceding eighteen extends same interval",src.includes("hrun j bound")&&src.includes("k R hk h (n+1) (by omega) (by omega) longer"),files.margin_two_exclusion.pin);
check("actual profile same r3 argument",src.includes("k R hk h 3 n hn hanchor hrun")&&src.includes("profile.1 0 (by omega)")&&src.includes("lift 0 (by omega)"),"d and entry from SAME profile");
check("actual seam and LEFT ports retained",src.includes("returning_phase_six_zero_first_cap k R hk h")&&src.includes("returning_phase_two_six_left_ports k R hk h 6"),"no assigned input ports");
check("actual local edge bounds retained",src.includes("right_cap_interior_step 6 j")&&src.includes("(hj0 : 9≤j) (hj1 : j≤11)")&&src.includes("(hj : j<8+(R 0).length)"),"current-cell inequality, successor scan unconflated");
check("actual synchronized residue",src.includes("H 6 11=L 6 12 ∧ A 6 11=d+9*L 6 12")&&src.includes("A 6 11=d+9*H 6 11"),"same actual low/high scan");
check("actual first unit output bound",src.includes("returning_phase_six_second_cap_lower_bound k R hk h")&&src.includes("second_from_unit_output (A 6 9) (H 6 10)"),"v>=3, actual bit");
check("exact final prefix list",eq(v.odd_prefixes,[[3,2,10,18],[3,2,16,18],[3,4,12,18],[3,6,14,18],[3,8,16,18]]),v.odd_prefixes);
check("odd-only exclusion",api.targets[2].public_types[1].header.includes("(hodd : n%2=1)")&&api.targets[2].public_types[1].header.includes("(ha : cell (fullRow k R 8) 8=3)"),api.targets[2].public_types[1].header_pin);
function row(u,source,tail){
 const low=[u%2];for(let i=0;i<4;i++)low.push(Math.floor((source[i]+low[i])/10));
 const high=[0,0,0,0,tail];for(let i=3;i>=0;i--)high[i]=Math.floor((source[i]+high[i+1])/10);
 return source.map((a,i)=>(a+low[i])%10+(u%2?(a+high[i+1])%10:((i?source[i-1]:0)+high[i])%10));
}
let lateN=0,earlyN=0;
for(const [kind,plans]of [["late",v.late_chains],["early",v.early_chains]])for(const [key,p]of Object.entries(plans)){
 for(let i=0;i+1<p.length;i++){
  const u=p[i][0],source=p[i][1],target=p[i+1][1];
  for(let last=source[3];last<=source[4];last++)for(let bit=0;bit<=1;bit++){
   const result=row(u,[...source.slice(0,3),last],bit),ok=result.slice(0,3).every((x,j)=>x===target[j])&&target[3]<=result[3]&&result[3]<=target[4];
   check("fixed row scalar "+kind+" "+key+" "+u+" "+last+" "+bit,ok,{source:[...source.slice(0,3),last],tail_bit:bit,result,target});kind==="late"?lateN++:earlyN++;
  }
 }
}
let relationN=0,unitN=0;
for(let v0=3;v0<=18;v0++)for(let t=0;t<=1;t++)if(1===v0%10+Math.floor((v0+t)/10)){check("unit-output scalar "+v0+" "+t,v0===10,{v:v0,t});unitN++;}
for(let z=0;z<=18;z++)for(let t=0;t<=1;t++)for(let d0=1;d0<=8;d0++){
 const x=(z+1)%10+Math.floor((z+t)/10),m=(d0+9*t+Math.floor((z+1)/10))%10+(z+t)%10;
 if(m<=8){check("residue identity scalar "+z+" "+t+" "+d0,x>=1&&m+1===d0+x,{z,t,d:d0,x,m});relationN++;}
}
check("bounded fixed-row inspection sizes",lateN===56&&earlyN===20,[lateN,earlyN]);
check("no native or admitted union",api.native_acceptance===null&&api.runtime_input_map===null&&d.runtime_input_admission===null&&d.runtime_input_map===null&&d.accepted_object_union_created===false&&d.compile_plan===null,"UNCOMPILED");
check("no prohibited author action",Object.values(d.actions).every(x=>x===false),d.actions);
return{schema:"e8-margin-three-head-three-static-checks-v1",status:"PASS_STATIC_API_DEPENDENCY_AND_BOUNDED_SCALAR_INSPECTION_ONLY_UNCOMPILED",sources:api.targets.map(x=>x.source),pass_count:out.length,fail_count:0,bounded_sanity:{late_fixed_rows:lateN,early_fixed_rows:earlyN,unit_fibers:unitN,relation_fibers:relationN,qualification:"Not a Lean proof or returning-row construction."},checks:out};
})
