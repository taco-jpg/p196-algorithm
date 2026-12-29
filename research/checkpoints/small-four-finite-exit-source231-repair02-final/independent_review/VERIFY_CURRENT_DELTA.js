function inspect231Repair02(files,H){
 const out=[],check=(name,v,detail)=>out.push({name,pass:!!v,...(detail?{detail}: {})});
 const old=files["reference/REJECTED_231_REPAIR01.lean.txt"],cur=files["draft/OneEightLow111SmallFourFiniteExit.lean.txt"];
 const delta=JSON.parse(files["DRAFT_EXACT_PROOF_DELTA.json"]),pres=JSON.parse(files["DRAFT_DECLARATION_PRESERVATION.json"]);
 const eq=(a,b)=>H.canon(a)===H.canon(b);
 check("exact rejected baseline identity",eq(H.fingerprint(old),delta.before));
 check("exact current provisional source identity",eq(H.fingerprint(cur),delta.current));
 check("five current delta groups only",delta.groups.length===5);
 let forward=old,inverse=cur;
 for(const g of delta.groups){check("forward occurrence "+g.id,forward.split(g.before).length-1===g.occurrences);forward=forward.split(g.before).join(g.after);}
 check("whole current source forward equality",forward===cur);
 for(const g of [...delta.groups].reverse()){check("inverse occurrence "+g.id,inverse.split(g.after).length-1===g.occurrences);inverse=inverse.split(g.after).join(g.before);}
 check("whole rejected preimage inverse equality",inverse===old);
 const parse=s=>{
  const m=[...s.matchAll(/^(private )?(theorem|def|abbrev)\s+([A-Za-z0-9_']+)/gm)];
  return m.map((x,i)=>{const end=m[i+1]?.index??s.indexOf("\n#check",x.index);const full=s.slice(x.index,end<0?s.length:end);const pos=full.indexOf(":=");if(pos<0)throw Error("missing declaration assignment "+x[3]);return {name:x[3],kind:x[2],private:!!x[1],header:full.slice(0,pos),body:full.slice(pos),full};});
 };
 const before=parse(old),after=parse(cur),map=new Map(after.map(x=>[x.name,x]));
 check("original declaration count33",before.length===33);
 check("current declaration count36",after.length===36);
 check("no duplicate declaration names",map.size===after.length);
 const changed=["small_pair_raw_step","same_small_low110_four_finite_high_exit"];
 for(const b of before){const a=map.get(b.name);check("existing header "+b.name,!!a&&a.header===b.header);if(!changed.includes(b.name))check("unchanged complete body "+b.name,!!a&&a.body===b.body);}
 const newNames=["small_pair_repair_nine_bases","small_pair_repair_high_base","small_pair_repair_route_b_one"];
 check("only three new private helpers",eq(after.filter(a=>!before.some(b=>a.name===b.name)).map(a=>a.name),newNames)&&newNames.every(n=>map.get(n).private));
 check("original public surface exact",eq(before.filter(x=>!x.private).map(x=>[x.kind,x.name,x.header]),after.filter(x=>!x.private).map(x=>[x.kind,x.name,x.header])));
 check("only two existing proof bodies changed",eq(before.filter(b=>map.get(b.name).body!==b.body).map(b=>b.name),changed));
 const old15=before.filter(b=>b.name.startsWith("small_four_repair_"));
 check("all earlier fifteen isolated helpers exact",old15.length===15&&old15.every(b=>map.get(b.name).full===b.full));
 check("author preservation names exact",eq(pres.checks.map(x=>x.name),before.map(x=>x.name)));
 const audit=files["reference/OneEightLow111SmallFourFiniteExitAudit.lean.txt"];
 check("full audit exact frozen65c identity",H.fingerprint(audit).git_blob_sha1==="65c19c0485990942bab6c94a4d57dda036647a63"&&eq(H.fingerprint(audit),delta.full_audit));
 const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\b/.test(l));
 check("all six source commands exact",commands(cur).length===6&&eq(commands(cur),commands(old)));
 check("all six full audit commands retained",commands(audit).length===6);
 check("three public literal declaration names retained",eq([...audit.matchAll(/^theorem (literal_[A-Za-z0-9_]+)/gm)].map(x=>x[1]),before.filter(x=>x.kind==="theorem"&&!x.private).map(x=>"literal_"+x.name)));
 const helperText=newNames.map(n=>map.get(n).full).join("\n");
 check("new helpers contain no proof escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(helperText));
 check("new helper arguments are Nat only",!/(?:Admissible|Matched|carry|nextColumns|Exists\.choose|SmallPair)/.test(helperText));
 check("complement helper uses explicit cancellation",map.get(newNames[0]).body.includes("Nat.add_left_cancel (total.trans complement.symm)"));
 check("nine equality uses same selected emission",map.get("small_pair_raw_step").body.includes("have baseNextNine : base+nextBase=9 := emission.symm.trans nine"));
 check("same selected edge witness retained",map.get("small_pair_raw_step").body.includes("⟨base,nextBase,bases,baseNextNine,matched,nextMatched⟩"));
 check("scalar high-base call uses current measured bound",map.get("small_pair_raw_step").body.includes("small_pair_repair_high_base base small (U j) smallChoices bases large nextBound"));
 check("outer route call uses existing exact local scalars",map.get("same_small_low110_four_finite_high_exit").body.includes("small_pair_repair_route_b_one (U i) (Q i) a b c bBit cBit qRoute balance"));
 check("whole outer parent preserved",map.get("same_small_low110_four_finite_high_exit").body.includes("refine ⟨previous,?_⟩"));
 check("same selected finite return supplier retained",map.get("same_small_low110_four_finite_high_exit").body.includes("exact ⟨small,route,finite⟩"));
 check("source settings unchanged",cur.slice(0,cur.indexOf("private theorem row_bit"))===old.slice(0,old.indexOf("private theorem row_bit")));
 const hook=JSON.parse(files["failure/ACTUAL_FAILURE_HOOK.json"]);
 check("original hook identity",H.fingerprint(files["failure/ACTUAL_FAILURE_HOOK.json"]).git_blob_sha1==="235e6e6d776e65db5e490b7fe4ec4850b4a7589d");
 check("hook is explicitly truncated",hook.excerpt_truncated===true&&hook.source_log_bytes_read===16384&&hook.source_log_bytes_total===17513);
 check("known measured error sites retained",[283,297,295,308,662].every(n=>hook.log_excerpt.includes(".lean:"+n+":")));
 check("raw whole-log coverage remains absent",delta.remaining_full_log_not_yet_reviewed===true);
 return {schema:"p196-independent-preliminary-231repair02-comparisons-v1",status:out.every(x=>x.pass)?"PRELIMINARY_CURRENT_DELTA_CHECKS_PASS_FULL_RAW_LOG_PENDING":"PRELIMINARY_CURRENT_FINDING",comparisons:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,records:out,declarations:{before:before.map(x=>({name:x.name,header:x.header})),new_helpers:newNames.map(n=>map.get(n))},source_final_approval:false,native_execution:false};
}
