function validateDepthRepair(input,H,U){
 const checks=[];function need(n,v){if(!v)throw new Error(n);checks.push(n);}
 const {oldSource:old,source:s,edits,lookup,currentInventory,oldInventory,coreApi,sourceApis}=input;
 need("original source preserved",H(old)==="60584009b1a9c74978e7f81c279864f4b0c73ad3d4b10c993a1274b0426b91cb");
 need("eight narrow source operations",edits.length===8);
 function invert(base,result,changes,label){
  let f=base;
  for(let i=0;i<changes.length;i++){
   const e=changes[i],ps=[];for(let p=f.indexOf(e.old);p>=0;p=f.indexOf(e.old,p+e.old.length))ps.push(p);
   need(label+" exact offsets "+i,JSON.stringify(ps)===JSON.stringify(e.positions)&&ps.length===e.count);
   need(label+" before length "+i,f.length===e.before_length);
   f=f.split(e.old).join(e.new);
   need(label+" after length "+i,f.length===e.after_length);
  }
  need(label+" complete forward",f===result);let r=result;
  for(let i=changes.length-1;i>=0;i--){const e=changes[i];for(let j=e.positions.length-1;j>=0;j--){const p=e.positions[j]+j*(e.new.length-e.old.length);need(label+" inverse offset "+i+":"+j,r.slice(p,p+e.new.length)===e.new);r=r.slice(0,p)+e.old+r.slice(p+e.new.length);}need(label+" inverse length "+i,r.length===e.before_length);}
  need(label+" complete inverse",r===base);
 }
 invert(old,s,edits,"native source");
 invert(lookup.accepted_pattern.snippet,lookup.result.snippet,lookup.edits,"accepted lookup pattern");
 const names=["native_path_iff","bounded_native_path","depth_is_path","depth_zero_iff","depth_lt_product","depth_native_predecessor","depth_witness","concrete_profile_depth_witness"];
 function theorem(t,n){const a=t.indexOf("theorem "+n+" ");need("declared theorem "+n,a>=0);const k=t.indexOf(":= by",a),z=t.indexOf("\n\n",k);need("theorem boundaries "+n,k>=0&&z>=0);return{type:t.slice(a,k),block:t.slice(a,z)};}
 const endpointTypes=[];
 for(const n of names){const a=theorem(old,n),b=theorem(s,n);need("public type exact "+n,a.type===b.type);if(n!=="bounded_native_path")need("public proof exact "+n,a.block===b.block);endpointTypes.push({name:n,type_sha256:H(a.type),type_bytes:U(a.type).length,type_unchanged:true,proof_changed:n==="bounded_native_path"});}
 const printed=t=>[...t.matchAll(/^#print axioms ([A-Za-z_]+)$/gm)].map(m=>m[1]);
 need("ordered eight axiom endpoints unchanged",JSON.stringify(printed(old))===JSON.stringify(names)&&JSON.stringify(printed(s))===JSON.stringify(names));
 const imports=s.split("\n").filter(l=>l.startsWith("import "));
 need("one existing P196 import plus SDK Lean",JSON.stringify(imports)===JSON.stringify(["import Lean","import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness"]));
 need("missing generic imports absent",!s.includes("PaperFiniteArithmetic")&&!s.includes("P196.Agent9.Ensemble")&&!s.includes("Agent9FiniteProducts"));
 need("no axiom placeholder or native_decide",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(s));
 need("same actual native predecessor relation",s.includes("NativePredecessor M (fun i a b => previous = (i, (a, b)))"));
 need("same explicit empty path equation",s.includes("| c, [] => c = initialCell M"));
 need("same explicit predecessor path equation",s.includes("| c, previous :: vs => BackStep M c previous ∧ NativePath M previous vs"));
 need("old generic Chain equations exactly match specialization",sourceApis.finite.includes("| s,[],t => s=t")&&sourceApis.finite.includes("| s,v::vs,t => R s v ∧ Chain R v vs t"));
 need("existing accepted private declaration raw exact",sourceApis.core.includes(lookup.accepted_constant.declaration));
 need("accepted private source hash",H(sourceApis.core)===lookup.accepted_constant.source_sha256);
 need("accepted construction pattern raw exact",sourceApis.construction.includes(lookup.accepted_pattern.snippet));
 need("accepted construction source hash",H(sourceApis.construction)===lookup.accepted_pattern.source_sha256);
 need("lookup embedded exact",s.includes(lookup.result.snippet));
 const fixed=oldInventory.modules.filter(r=>typeof r.object_sha256==="string"),cm=new Map(currentInventory.modules.map(r=>[r.module,r])),pins=new Map();
 need("exact 79 accepted original pairs",fixed.length===79);
 for(const r of fixed){const a=cm.get(r.module);need("source/object unchanged "+r.module,!!a&&a.source_sha256===r.source_sha256&&a.object_sha256===r.object_sha256);pins.set(r.module,a);}
 const reached=new Set(),todo=["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness"];
 while(todo.length){const m=todo.pop();if(reached.has(m))continue;need("dependency exists "+m,pins.has(m));reached.add(m);todo.push(...pins.get(m).direct_p196_imports);}
 need("complete actual 79 transitive dependencies",reached.size===79&&[...pins.keys()].every(m=>reached.has(m)));
 const core=pins.get(lookup.accepted_constant.module),construction=pins.get(lookup.accepted_pattern.module);
 need("private cardinality accepted object exact",core.object_sha256===lookup.accepted_constant.object_sha256);
 need("lookup pattern accepted object exact",construction.object_sha256===lookup.accepted_pattern.object_sha256);
 const required=["List.length_flatMap","List.length_map","List.length_ofFn","List.map_const'","List.sum_replicate_nat","List.length_range","List.Pairwise.imp"];
 for(const n of required)need("pinned core API "+n,coreApi.release==="v4.19.0"&&coreApi.declarations.some(r=>r.qualified_name===n)&&s.includes(n));
 need("only native minimum path specialization",s.includes("private theorem minimum_path_pairwise")&&s.includes("nativeDepthAcceptedCardinality (c :: vs) (vertices N) hnodup covered"));
 need("full finite bound unchanged",theorem(s,"bounded_native_path").type.includes("vs.length < 45 * N * N"));
 need("same-DFA concrete least-witness composition unchanged",theorem(old,"concrete_profile_depth_witness").block===theorem(s,"concrete_profile_depth_witness").block);
 return{schema:"p196-depth-dependency-repair-source-validation-v1",status:"PASS_SOURCE_METADATA_COMPARISONS_PENDING_LEAN",source_sha256:H(s),source_bytes:U(s).length,original_source_sha256:H(old),check_count:checks.length,checks,source_edit_operations:8,private_lookup_edit_operations:3,endpoint_types:endpointTypes,public_endpoint_count:8,unchanged_public_proofs:7,accepted_imports:79,complete_closure:80,accepted_source_object_pairs_unchanged:true,unavailable_generic_imports_removed_from_new_source:true,original_missing_carrier_history_preserved:true,private_constant_lookup_elaborated:false,compiler_calls:0,checker_calls:0,old_import_builds:0,old_import_replays:0,native_queries:0,controls:0};
}