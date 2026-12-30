"use strict";
module.exports = function verify(input,H){
 "use strict";
 const details=[],check=(name,ok,extra)=>{details.push({name,ok:!!ok,...(extra?{detail:extra}:{})});if(!ok)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const E=JSON.parse(input.delta),I=JSON.parse(input.published_inputs),files=input.files,pins=Object.fromEntries(E.before_after.map(x=>[x.path,x])),prior={};
 check("exact owner-requested prior proposal",E.parent==="e20ac0b63c2e960f661cd580cf82b4321551ce70");
 check("six code frames and29 JSON operations",E.code_frames.length===6&&E.json_operations.length===29);
 for(const [path,body]of Object.entries(files))check("whole current file "+path,eq(H(body),pins[path].after));
 for(const path of ["owner_scope_hook.py","owner_standard_entry.py"]){
   let body=files[path];
   for(const frame of E.code_frames.filter(x=>x.path===path).reverse()){
     check("reverse code frame "+frame.id,body.slice(frame.offset,frame.offset+frame.after.length)===frame.after);
     body=body.slice(0,frame.offset)+frame.before+body.slice(frame.offset+frame.after.length);
   }
   check("complete original code reconstructed "+path,eq(H(body),pins[path].before));
   prior[path]=body;
 }
 for(const path of Object.keys(files).filter(x=>x.endsWith(".json"))){
   const value=JSON.parse(files[path]);
   for(const op of E.json_operations.filter(x=>x.file===path).reverse()){
     let cursor=value;for(const key of op.path.slice(0,-1))cursor=cursor[key];const key=op.path.at(-1);
     check("reverse exact JSON operation "+path+":"+op.path.join("."),Object.hasOwn(cursor,key)===op.after_present&&(!op.after_present||eq(cursor[key],op.after)));
     if(op.before_present)cursor[key]=op.before;else delete cursor[key];
   }
   const body=JSON.stringify(value,null,2)+"\n";
   check("complete original JSON reconstructed "+path,eq(H(body),pins[path].before));
   prior[path]=body;
 }
 const oldC=JSON.parse(prior["STAGE_CONTRACT.json"]),C=JSON.parse(files["STAGE_CONTRACT.json"]);
 check("eight execution core identities remain literal",Object.keys(C.owner_functions).length===8&&eq(C.owner_functions,oldC.owner_functions)&&eq(C.owner_functions,E.unchanged_execution_core_pins));
 for(const field of ["subjects","limits","providers","roles","raw_bytes","runtime","manifest","transport_plan","accepted_projection","original_custody","fixed_hold","authority_status","imported_audit_status","unselected_imported_audit","physical_inputs","bridge","source_core_subset"])check("literal preserved contract field "+field,eq(C[field],oldC[field]));
 check("unchanged exact76d target",C.subjects.length===1&&C.subjects[0].source.git_blob==="76d098ee7b2d8245808a08a78ef8654b41077eb1");
 check("two original ordered reports",C.subjects[0].audits.length===2&&eq(C.subjects[0].audits,oldC.subjects[0].audits));
 check("1200 seconds 6GiB andj1 unchanged",eq(C.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 const unchanged=E.before_after.filter(x=>x.literal_unchanged);
 check("all nine unchanged prepared bodies observed",unchanged.length===9&&unchanged.every(x=>files[x.path]!==undefined&&eq(H(files[x.path]),x.before)&&eq(x.before,x.after)));
 check("five accepted object pairs unchanged",JSON.parse(files["ACCEPTED5.json"]).length===5&&files["ACCEPTED5.json"]===prior["ACCEPTED5.json"]);
 check("owner bindings remain all null",Object.values(JSON.parse(files["OWNER_BINDINGS.json"])).every(x=>x===null));
 const drafts=Object.keys(files).filter(x=>x.startsWith("unissued/"));
 check("six authority drafts remain unissued",drafts.length===6&&drafts.every(x=>["UNISSUED","NOT_AUTHORIZED"].includes(JSON.parse(files[x]).status)));
 check("actual1038 adopted registry bound",C.current_observation.current_registry.git_blob==="d4c7c5e5783e0c3dc1caf54c022c9b1bf4ca773c"&&C.current_observation.original59.counts.accepted_after===1038);
 check("actual710 adopted consumption bound",C.current_observation.current_consumption.git_blob==="9d4cc8ddd800ae90bf05ffdd97ea54669a30c38e"&&C.current_observation.original59.counts.consumed_after_global===710);
 check("exact original59 source disposition split",eq(C.current_observation.original59.counts,{selected:74,pass:16,rejected:9,timeout:0,uninvoked:49,consumed:25,unknown:0,clean_audits:85,accepted_before:1022,accepted_after:1038,consumed_before:683,consumed_after_native:708,consumed_after_global:710,new_object_bytes:21772992}));
 check("actual owner request retained",C.current_observation.owner_direct_reply.comment_id===8231838594&&C.current_observation.owner_direct_reply.issued_new_scope===false);
 check("separate admission and clearance not inferred",C.current_observation.separate5_admission===false&&C.current_observation.current_clearance===false);
 check("new minimum only actual original59",eq(C.minimum_complete_original_for_new_scope,{number:59,run_id:52832473395,job_id:163545394901,source_count:74}));
 check("historic source hold retained",C.fixed_hold.M257R1==="UNKNOWN_NO_REENTRY"&&C.fixed_hold.retired_root95_route==="FORBIDDEN");
 check("no imported audit selection",C.imported_audit_status==="NOT_SELECTED_UNINVOKED");
 check("published metadata says no issued authority",I.authority_issued===false&&I.source_scope_unchanged===true);
 check("no new native Python provider or live-ref action claimed",E.native_invocations===0&&E.python_invocations===0&&E.provider_replays===0&&E.raw_payload_reads===0&&E.live_ref_mutations===0);
 return{schema:"ROOT95_NATIVE59_BOUNDED_DELTA_REVIEW_V1",status:"PASS_BOUNDED_SOURCE_DELTA_NATIVE_PENDING",subject:"6c9eecb8dc12fb9d14a1be836111a0bda050ee24",scope:"Exact six code-frame and29 JSON-operation inverse; entire prior prepared file identities; unchanged target, five pairs, eight core pins, limits and ordered reports. No original59 metadata intake replay or Python execution.",passed:details.filter(x=>x.ok).length,failed:0,whole_current_files:Object.keys(files).length,details,independence:"New independent delta checks. Existing prior source/provider/control reviews are reused, not recertified.",native_invocations:0,python_invocations:0,accepted_provider_replays:0,selection_issued:false,findings:[],claim:"The exact requested binding delta preserves the previously prepared execution scope; native run readiness and source theorem correctness are outside this bounded review."};
};
