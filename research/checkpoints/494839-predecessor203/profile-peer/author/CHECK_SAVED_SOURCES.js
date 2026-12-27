function compareLive118ProfileSources(profile, literalDraft, generated, extract, H) {
  const checks=[],ck=(name,passed,details={})=>{checks.push({name,passed:!!passed,...details});if(!passed)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  ck("profile schema",profile.schema==="p196-root118-saved-dag-profile-v1");
  ck("profile identity",profile.context===485&&profile.root===118&&profile.source_node===118);
  ck("seventeen exact phases",eq(profile.profile.map(x=>x.phase),Array.from({length:17},(_,i)=>53+i)));
  const data=generated.files.find(x=>x.module.endsWith("ProfileData"));
  ck("Data present",!!data);
  ck("whole draft comment inverse",data.text.replace(generated.draftCommentInverse.after,generated.draftCommentInverse.before)===literalDraft);
  const own=generated.files.flatMap(f=>extract(f.text,f.module,f.path,H));
  const byName=new Map(own.map(d=>[d.name,d]));
  function literal(name) {
    const d=byName.get(name);ck("literal declaration "+name,!!d);
    const t=d.body.trim();ck("literal grammar "+name,/^[0-9,\s\[\]\(\)]+$/.test(t));
    return JSON.parse(t.replace(/\(/g,"[").replace(/\)/g,"]"));
  }
  let nr=0,nl=0,ne=0;const records=[];
  for(let j=0;j<profile.profile.length;j++){
    const p=profile.profile[j],s=p.phase;nr+=p.reachable.length;nl+=p.successful.length;
    ck("reachable literal "+s,eq(literal("reachable"+s),p.reachable.map(x=>x.prefix)));
    ck("live literal "+s,eq(literal("live"+s),p.successful.map(x=>x.prefix)));
    const ids=new Map(p.reachable.map(x=>[x.id,x.prefix]));
    for(const r of p.successful)ck("live source "+s+"/"+r.id,ids.has(r.id)&&eq(ids.get(r.id),r.prefix));
    for(const r of p.reachable)ck("saved depth "+s+"/"+r.id,r.prefix.length===13-Math.floor((s-21)/4));
    if(s<69){
      const next=new Map(profile.profile[j+1].reachable.map(x=>[x.id,x.prefix]));
      const triples=p.successful_edges.map(e=>{
        ck("edge source "+s+"/"+e.id,ids.has(e.source));
        ck("edge bit "+s+"/"+e.id,e.eta===0||e.eta===1);
        ck("edge destination "+s+"/"+e.id,next.has(e.target)&&eq(next.get(e.target),e.destination));
        return [ids.get(e.source),e.eta,e.destination];
      });
      ck("complete saved edge alternatives "+s,eq(literal("edges"+s),triples));ne+=triples.length;
      records.push({phase:s,reachable:p.reachable,live:p.successful,successful_edges:p.successful_edges,triples});
      for(const d of ["forward","backward"]){
        const r=byName.get(d+s);ck("finite declaration "+d+s,!!r);
        ck("explicit unfold and ordinary decide "+d+s,r.body===`by\n  unfold ${d}Claim\n  decide`);
      }
    }else records.push({phase:s,reachable:p.reachable,live:p.successful,successful_edges:p.successful_edges});
  }
  ck("167 reachable",nr===167&&profile.reachable_nodes===167);
  ck("28 live",nl===28&&profile.coreachable_nodes===28);
  ck("40 saved alternatives",ne===40&&profile.coreachable_edges===40);
  ck("root singleton",eq(literal("reachable53"),[[12,14,12,6,9]]));
  ck("terminal reachable equals live",eq(literal("reachable69"),literal("live69")));
  ck("terminal singleton",eq(literal("live69"),[[12]]));
  ck("seven sources",generated.files.length===7);ck("95 own declarations",own.length===95);
  const prints=generated.files.flatMap(f=>[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>({module:f.module,name:m[1]})));
  ck("41 prints",prints.length===41);
  for(const d of own){
    ck("full API reconstruction "+d.name,d.type+d.separator+d.body===d.full);
    ck("UTF8 span "+d.name,H.utf8(d.full).length===d.end_utf8-d.start_utf8);
  }
  const actual=generated.files.find(f=>f.module.endsWith("ProfileActual")).text;
  for(let s=53;s<=68;s++){
    ck("SAME actual forward "+s,actual.includes(`caps_forward width rows hc b hb ${s} (by decide) (by decide)`));
    ck("SAME actual backward "+s,actual.includes(`caps_backward width rows hc b hb ${s} (by decide) (by decide)`));
    ck("actual backward next premise "+s,actual.includes(`r${s} ${s===68?"l69":"back"+(s+1)+".1"} backward${s}`));
  }
  for(const [s,row]of[[54,[5,10,5,14,9]],[55,[7,6,6,10,4]],[56,[14,12,13,0,9]],[58,[16,14,9,1]]])
    ck("required actual singleton "+s,eq(literal("live"+s),[row]));
  for(const[s,c]of[[53,1],[54,0],[55,0],[56,1],[57,1]]){
    const es=literal("edges"+s);ck("inlet singleton "+s,es.length===1&&es[0][1]===c);
    ck("actual inlet edge "+s,actual.includes(`edge${s}_inlet _ _ _ back${s}.2`));
  }
  ck("no proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(generated.files.map(f=>f.text).join("\n")));
  return {schema:"p196-live118-profile-author-source-comparison-v1",status:"SOURCE_AND_SAVED_LITERAL_COMPARISON_ONLY_NATIVE_PENDING",checks,counts:{checks:checks.length,sources:7,own_declarations:own.length,prints:prints.length,reachable:nr,live:nl,edges:ne,forward_pairs:332,backward_pairs:332},saved_literal_records:records,operations:{transition_evaluations:0,guard_evaluations:0,query_invocations:0,native_invocations:0}};
}
