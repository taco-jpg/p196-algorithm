function reviewEarlierOne(I,H) {
 const checks=[],ck=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
 const flat=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const texts=new Map(I.source_texts.map(r=>[r.pin.git_blob,r]));
 for(const r of I.source_texts)ck("source.pin."+r.module,same(H.pin(r.text),flat(r.pin)));
 const A=I.author_api,own=A.own[0],source=I.author_source.text;
 ck("one.own.declaration",A.own.length===1&&own.name==="caps_earlier_one22_excluded");
 ck("source.one.theorem",(source.match(/^theorem /gm)||[]).length===1);
 ck("source.one.print",(source.match(/^#print axioms caps_earlier_one22_excluded$/gm)||[]).length===1);
 for(const r of [...A.own,...A.called]){
  const s=texts.get(r.source.git_blob),key=r.role+"."+r.qualified_name;
  ck(key+".source",!!s);ck(key+".source.pin",same(H.pin(s.text),flat(r.source)));
  ck(key+".char.interval",s.text.slice(r.char_start,r.char_end)===r.full);
  const a=H.utf8(s.text).slice(r.byte_start,r.byte_end),b=H.utf8(r.full);
  ck(key+".byte.interval",a.length===b.length&&a.every((x,i)=>x===b[i]));
  ck(key+".reconstruct",r.type+r.separator+r.body===r.full);
  for(const f of ["full","type","body"])ck(key+"."+f+".pin",same(H.pin(r[f]),flat(r[f+"_pin"])));
  ck(key+".offset.prefix",H.utf8(s.text.slice(0,r.char_start)).length===r.byte_start);
 }
 const get=n=>A.called.find(r=>r.name===n);
 const schedule=[[22,13,13,0],[23,13,13,0],[24,13,12,1],[25,12,12,0],[26,12,12,0],[27,12,12,0],[28,12,11,1],[29,11,11,0],[30,11,11,0],[31,11,11,0],[32,11,10,1],[33,10,10,0],[34,10,10,0],[35,10,10,0]];
 ck("generic.all.inlets",get("forestStepClaim").full.includes("∀ c : Fin 2,"));
 ck("generic.full.edge",get("forestStepClaim").full.includes("partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true →"));
 ck("generic.target.guard",get("forestStepClaim").full.includes("guard ((partialRaw s q c.val).drop (advance s)) = true →"));
 ck("generic.actual.same.base",get("caps_forest_forward_mem").type.includes("(b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)"));
 ck("generic.scope52",get("caps_forest_forward_mem").type.includes("(s : Nat) (hs : s ≤ 52)"));
 ck("generic.exact.depth",get("caps_forest_forward_mem").type.includes("take (k-advance s)"));
 ck("advance.source.exact",get("advance").full==="def advance (t : Nat) : Nat := if t % 4 = 0 then 1 else 0");
 for(const [s,k,nk,adv] of schedule){
  const step=get("oneStep"+s),t=s+1;
  ck("step.type."+s,step.type.trim()===("theorem oneStep"+s+" :\n    forestStepClaim "+s+" oneAt"+s+" oneTree"+t+" (oneGuard "+t+")"));
  ck("step.actual.call."+s,source.includes("exact caps_forest_forward_mem width rows hc b hb\n      "+s+" (by decide) "+k+" (by decide) (by omega)\n      oneAt"+s+" oneTree"+t+" (oneGuard "+t+") at"+s+" hg"+t+" oneStep"+s));
  ck("step.actual.guard."+s,source.includes("have hg"+t+" : oneGuard "+t+" ((rows.getD (b+"+t+") []).take "+nk+")=true :=\n    guards "+t+" (by decide) (by decide)"));
  ck("step.same.row.target."+s,source.includes("have at"+t+" : (rows.getD (b+"+t+") []).take "+nk+"∈oneAt"+t+" := by"));
  ck("step.natural.depth."+s,k-adv===nk&&adv===(s%4===0?1:0));
  ck("step.literal.scope."+s,s<=52&&k>0&&k<=15);
  ck("step.guard.depth."+s,nk===15-Math.floor((t-21)/4)-2&&t>=23&&t<=53);
 }

 for(let s=22;s<=36;s++){
  ck("row.members.definition."+s,get("oneAt"+s).full.includes("forestMembers oneTree"+s));
  ck("row.tree.exists."+s,get("oneTree"+s).type==="def oneTree"+s+" : Forest");
 }
 ck("first.entry",source.includes("have at22 : (rows.getD (b+22) []).take 13∈oneAt22 := hentry"));
 ck("same.guards.arguments",source.includes("have guards := Terminal22Selected16ShorterProviders.caps_shorter_guards\n    width rows hc b hb hw15 h27 h36"));
 ck("same.suffix.arguments",source.includes("exact Terminal22Selected16ResidualPhase36Reuse.caps_earlier_one36_excluded\n    width rows hc b hb hw15 h27 h36 at36"));
 ck("no.extra.premise",!/(CaseFacts|code|ProviderCertificate|witness)/.test(own.type));
 ck("no.source.escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /gm.test(source));
 ck("suffix.public.preserved",I.authored_narrow_suffix.text.includes(get("caps_earlier_one36_excluded").full));
 const missing=schedule.map(([s])=>"P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+s).filter(m=>!I.narrow_suffix_nodes.includes(m));
 ck("historical.integration.missing14",missing.length===14);
 const fresh=I.successor.text,added=missing.map(m=>"import "+m+"\n").join("");
 ck("successor.exact.inverse",fresh.replace(added,"")===source);
 ck("successor.import.addition854",H.pin(fresh).bytes-H.pin(source).bytes===854);
 ck("successor.full.namespace.body",fresh.slice(fresh.indexOf("namespace "))===source.slice(source.indexOf("namespace ")));
 ck("successor.theorem.full",fresh.includes(own.full));
 ck("successor.no.escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom /gm.test(fresh));
 ck("successor.full.pin",same(H.pin(I.successor.text),flat(I.successor.pin)));
 ck("narrow.suffix.full.pin",same(H.pin(I.authored_narrow_suffix.text),flat(I.authored_narrow_suffix.pin)));
 const canonical=JSON.parse(JSON.stringify(A));
 canonical.source=flat(I.successor.pin);
 canonical.status="INDEPENDENT_SOURCE_MATH_API_REVIEW_CLOSED_NATIVE_PENDING";
 for(const r of [...canonical.own,...canonical.called]){
  let replacement=null;
  if(r.source.git_blob===I.author_source.pin.git_blob)replacement=I.successor;
  if(r.name==="caps_earlier_one36_excluded")replacement=I.authored_narrow_suffix;
  if(replacement){
   const pos=replacement.text.indexOf(r.full);ck("canonical.interval."+r.qualified_name,pos>=0&&replacement.text.indexOf(r.full,pos+1)===-1);
   r.source=flat(replacement.pin);r.char_start=pos;r.char_end=pos+r.full.length;
   r.byte_start=H.utf8(replacement.text.slice(0,pos)).length;r.byte_end=r.byte_start+H.utf8(r.full).length;
  }
 }
 for(const r of canonical.source_identities){
  if(r.pin.git_blob===I.author_source.pin.git_blob)r.pin=flat(I.successor.pin);
  if(r.module==="P196.W20ScalarT240.Terminal22Selected16ResidualPhase36Reuse")r.pin=flat(I.authored_narrow_suffix.pin);
 }
 for(let i=0;i<A.own.length;i++)for(const f of ["full","type","separator","body"])ck("canonical.own.exact."+f,canonical.own[i][f]===A.own[i][f]);
 for(let i=0;i<A.called.length;i++)for(const f of ["full","type","separator","body"])ck("canonical.called.exact."+i+"."+f,canonical.called[i][f]===A.called[i][f]);
 const graph=Object.fromEntries(I.source_texts.map(r=>[r.module,[...r.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1])]));
 graph["P196.W20ScalarT240.Terminal22Selected16EarlierOneExclusion"]=[...fresh.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 for(const [s]of schedule){
  const step="P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+s;
  ck("explicit.step.import."+s,graph["P196.W20ScalarT240.Terminal22Selected16EarlierOneExclusion"].includes(step));
  ck("step.source.tree."+s,graph[step].includes("P196.W20ScalarT240.Terminal22Preimage171EarlierTree"+s));
  ck("step.target.tree."+s,graph[step].includes("P196.W20ScalarT240.Terminal22Preimage171EarlierTree"+(s+1)));
 }
 const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
 const sameRecord=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const ca=[...canonical.own,...canonical.called],au=[...I.successor_api.own,...I.successor_api.called];
 for(let i=0;i<ca.length;i++)ck("current.author.api.record."+i,sameRecord(ca[i],au[i]));
 for(let i=0;i<canonical.source_identities.length;i++)ck("current.author.source.identity."+i,sameRecord(canonical.source_identities[i],I.successor_api.source_identities[i]));
 return{api:canonical,comparison:{schema:"p196-earlier-one22-independent-comparison-v1",status:"CLOSED_SOURCE_MATH_API_NATIVE_PENDING",
 checks,counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,full_api_source_map:I.source_texts.length,additional_current_source_texts:2,total_complete_source_texts:I.source_texts.length+2,own:1,called:50,correspondence:5,same_row_transports:14},
 schedule,integration_finding:{historical_source:I.author_source.pin,narrow_suffix:I.authored_narrow_suffix.pin,missing_direct_imports:missing,successor:I.successor.pin,repair:"14 exact explicit imports; full theorem/type/proof/print unchanged"},
 mathematical_scope:{entry_phase:22,entry_depth:13,join_phase:36,join_depth:10,width:15,bases:[0,80,160],same_caps_rows_guards_and_actual_inlets:true},qualifiers:I.qualifiers}};
}
