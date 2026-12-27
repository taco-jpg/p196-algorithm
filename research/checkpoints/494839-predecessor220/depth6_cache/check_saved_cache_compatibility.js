function checkProfileCacheCompatibility(b) {
  "use strict";
  const checks=[];
  const ck=(pass,label,detail=null)=>{checks.push({label,pass:pass===true,detail});if(pass!==true)throw Error(label);};
  const eq=(a,c)=>JSON.stringify(a)===JSON.stringify(c);
  const oldDepth=s=>13-Math.floor((s-21)/4),newDepth=s=>14-Math.floor((s-21)/4);
  ck(b.profile.profile.length===17,"PROFILE_PHASE_COUNT");
  let reachable=0;
  for(const layer of b.profile.profile){
    ck(layer.phase>=53&&layer.phase<=69,"PROFILE_PHASE",{phase:layer.phase});
    for(const n of layer.reachable){
      ck(n.prefix.length===oldDepth(layer.phase),"PROFILE_FULL_PREFIX_DEPTH",{id:n.id,phase:layer.phase});
      ck(n.prefix.length!==newDepth(layer.phase),"PROFILE_NOT_DEPTH6_KEY",{id:n.id,phase:layer.phase});
      reachable++;
    }
    const m=new RegExp("def reachable"+layer.phase+" : List \\(List Nat\\) :=\\s*(\\[[^\\n]*\\])").exec(b.profileData);
    ck(!!m&&eq(JSON.parse(m[1]),layer.reachable.map(n=>n.prefix)),"PROFILE_DATA_EXACT_ROWS",{phase:layer.phase});
  }
  ck(reachable===167,"PROFILE167_ROWS");
  ck(b.oldBoundary.scope.source_phase===53&&b.oldBoundary.scope.target_phase===69&&
    eq(b.oldBoundary.scope.observed_depths,Array.from({length:17},(_,i)=>oldDepth(i+53))),"ORIGINAL162_SCOPE_DEPTHS");
  ck(b.oldProgram.includes("const depth=s=>13-div(s-21,4);")&&
    b.oldProgram.includes('node.prefix.length===depth(s)')&&
    b.oldProgram.includes('dst.length===depth(s+1)'),"ORIGINAL162_ENFORCED_FULL_PREFIX_DEPTH");
  ck(b.sample.phase===53&&b.sample.source_prefix.length===5&&
    b.sample.key==="53|12,10,7,6,0|0"&&
    typeof b.sample.partial_edge.value==="boolean"&&typeof b.sample.target_guard.value==="boolean","COMPLETE_OLD_CACHE_SAMPLE");
  ck(b.cacheRecovery.rematerialization.counts.cache_records===7454&&
    b.cacheRecovery.rematerialization.counts.failed===0&&
    b.cacheRecovery.rematerialization.physical_predicate_calls===0,"RETAINED_PRIOR_CACHE_RECOVERY_SCOPE");
  ck(b.old97.scope.source_phase===53&&b.old97.scope.terminal_phase===69&&
    b.old97.nodes.length===1706&&b.old97.physical_records.length===3410,"ORIGINAL97_SCOPE");
  for(const n of b.old97.nodes)ck(n.prefix.length===oldDepth(n.phase),"ORIGINAL97_NODE_DEPTH",{id:n.id,phase:n.phase});
  for(const r of b.old97.physical_records){
    ck(53<=r.phase&&r.phase<=68&&r.source_prefix.length===oldDepth(r.phase)&&
      r.key===r.phase+"|"+r.source_prefix.join(",")+"|"+r.eta,"ORIGINAL97_PHYSICAL_KEY_DEPTH",{id:r.id});
    ck(r.source_prefix.length!==newDepth(r.phase),"ORIGINAL97_NOT_DEPTH6_KEY",{id:r.id});
  }
  const schedule=[];
  for(let s=53;s<=73;s++){
    const row={phase:s,old_depth:s<=69?oldDepth(s):null,new_depth:newDepth(s),old_source_record:s<69};
    ck(row.new_depth>=1&&(s>69||row.new_depth===row.old_depth+1),"DEPTH_SCHEDULE_SEPARATION",row);
    schedule.push(row);
  }
  ck(b.local80.records.length===76&&b.local80.at56.length===2&&b.local80.at57.length===2,"LOCAL80_FIXED_SCOPE");
  for(const r of b.local80.records)ck(r.q54.length===6&&r.q55.length===6&&r.q56.length===6&&
    !("partial_edge" in r)&&!("target_guard" in r)&&!("key" in r),"LOCAL80_RAW_ONLY_SCHEMA",{x:r.x,c54:r.c54,c55:r.c55});
  ck(b.localFinite.includes("(partialRaw s q c.val).drop (advance s)")&&
    !b.localFinite.includes("partialEdgeB")&&!b.localFinite.includes("headGuard"),"LOCAL80_FINITE_RAW_ONLY_INTERFACE");
  ck(b.profileActual.includes("(hw5 : 5 ≤ width)")&&b.profileActual.includes("(hw6 : 6 ≤ width)")&&
    b.profileActual.includes("caps_profile54_58_excluded"),"WIDTH6_BELONGS_TO_OBSTRUCTION");
  return {schema:"p196-depth6-prior-cache-compatibility-v1",status:"AUDITED_SCOPES_HAVE_ZERO_COMPATIBLE_COMPLETE_PHYSICAL_RECORDS",
    checks,counts:{checks:checks.length,failed:0,profile_rows:reachable,prior162_cache_records:7454,
      original97_physical_records:3410,local_obstruction_records:80,compatible_complete_physical_records:0},
    schedule,qualification:{
      scope:"Supplied Live118 profile, its traced original162 physical cache, original97 physical records, and separate local80 raw-step evidence only.",
      old162:"The whole old162 raw/cache was not rematerialized in this audit. Exact original program/boundary, full profile167, one complete cache sample, and retained complete recovery receipt are bound.",
      no_global_absence:"This does not assert absence of other unlocated six-cell datasets in the repository.",
      local80:"Raw-step results do not supply the complete physical-edge/target-head fields required by this cache contract.",
      exact_key:"Phase, entire source prefix, and inlet must all match. Prefix truncation, padding, phase shift, ancestry or feasibility reuse is prohibited.",
      decision:"Freeze an empty compatible cache for the new depth6 packet within this audited boundary."},
    invocation_counts:{query:0,physical_predicate:0,guard:0,native:0}};
}
