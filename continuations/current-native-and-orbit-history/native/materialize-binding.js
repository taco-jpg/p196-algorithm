"use strict";
/* Pure fixed binding derivation. No filesystem, native process, tools or authority. */
return function materialize(H,oldRaw,sourceRaw){
 const OLD={bytes:13501130,git_blob:"741fefc214d940e85ecf3bd9eea53390009b47c9",sha256:"5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"};
 const SOURCE={bytes:2133709,git_blob:"20fd6112ccc22dc8e3d0f90e7a6dd5fa9e3f20f7",sha256:"b4d59e0ea77a146aee0d63053f83f1505ce2cd2e10586a98510b088ff04a9485"};
 const EXPECT={bytes:13501131,git_blob:"6e048b8aa084b48eaf490abda69982cece189365",sha256:"3ad700f62bf18fb59012544f819422d0fd376d67c5d2542f801d0c21e110f99c"};
 const same=(a,b)=>["bytes","git_blob","sha256"].every(k=>a[k]===b[k]);
 const need=(x,n)=>{if(!x)throw Error(n);};
 function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>canonical(k)+":"+canonical(v[k])).join(",")+"}";}
 need(same(H.pin(oldRaw),OLD),"Complete741f preimage");need(same(H.pin(sourceRaw),SOURCE),"Exact current producer SOURCE");
 const source=JSON.parse(sourceRaw),rows=Object.fromEntries(source.records.map(r=>[r.role,r]));
 const manifest=JSON.parse(rows["source-manifest.json"].body),donor=JSON.parse(rows["donor.json"].body);
 need(same(source.expected_binding_derivation.new_binding_identity,EXPECT),"Exact reviewed expected identity");
 for(const r of manifest.files){const body=rows["controls/"+r.path];need(body&&same(H.pin(body.body),r),"Complete current control "+r.path);}
 const old=JSON.parse(oldRaw),current={...old,control_files:Object.fromEntries(manifest.files.map(r=>[r.path,{bytes:r.bytes,sha256:r.sha256}])),compiler_policy_execution:{...old.compiler_policy_execution,donor}};
 const changed=Object.keys(old).filter(k=>old[k]!==current[k]);need(JSON.stringify(changed.slice().sort())===JSON.stringify(["compiler_policy_execution","control_files"]),"Only two top-level fields");
 need(old.source===current.source&&old.runtime_contract===current.runtime_contract&&old.native_command===current.native_command&&old.cache_epoch===current.cache_epoch,"All mathematical/native/runtime source values literal");
 const complete_utf8=canonical(current)+"\n",identity=H.pin(complete_utf8);need(same(identity,EXPECT),"Exact whole expected afterimage");
 return {complete_utf8,identity,proof:{schema:"p196.current-chained-progress.exact-binding-materialization.v1",status:"EXACT_WHOLE_BYTES_DERIVED_SOURCE_ONLY",source:SOURCE,before:OLD,after:identity,changed_fields:changed.slice().sort(),all_other_parsed_values_identical:true,source_equal:true,runtime_equal:true,native_command_equal:true,cache_epoch_equal:true,old_binding_fields:Object.keys(old).sort(),new_binding_fields:Object.keys(current).sort(),actual_Python:null,actual_authority:null,actual_controller:null,actual_run:null,actual_native:null}};
};