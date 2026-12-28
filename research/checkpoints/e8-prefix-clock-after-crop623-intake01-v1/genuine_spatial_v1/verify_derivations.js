function verifyPrefixDerivations(F,H,G){
 const checks=[]; const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function check(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail});}
 function pinEq(a,b){return a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;}
 const value=r=>F[r].value??JSON.parse(F[r].text),cache=new Map();
 const pin=s=>{if(!cache.has(s))cache.set(s,G.textPin(s));return cache.get(s);};
 const pincheck=(id,text,p)=>{const computed=pin(text);check(id,pinEq(computed,p),{expected:p,computed});};
 const count=(s,t)=>{let out=[],i=0;while(t&&((i=s.indexOf(t,i))!==-1)){out.push(i);i+=t.length;}return out;};
 const parseDefs=s=>{
  const m=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];
  return m.map((x,i)=>{let end=i+1<m.length?m[i+1].index:s.length;
   const guard=s.indexOf("\nif __name__",x.index);
   if(guard>=0&&guard<end)end=guard+1;
   return{name:x[1],start:x.index,end,text:s.slice(x.index,end).trimEnd()};
  });
 };
 const roles={assembler:["BASELINE_ASSEMBLER","CURRENT_RESULT_ASSEMBLER"],wrapper:["BASELINE_WRAPPER","CURRENT_WRAPPER"],workflow:["BASELINE_WORKFLOW","CURRENT_WORKFLOW"],outer:["BASELINE_OUTER","CURRENT_OUTER_PLAN"],result_plan:["BASELINE_RESULT_PLAN","CURRENT_RESULT_PLAN"]};
 const inverse=value("INVERSE"), api=value("API"), packet=value("SOURCE_PACKET");
 for(const [role,f]of Object.entries(F))pincheck("body."+role,f.text,f.pin);
 check("derivation.role-set",eq(inverse.derivations.map(d=>d.role).sort(),Object.keys(roles).sort()),Object.keys(roles));
 for(const d of inverse.derivations){
  const [br,cr]=roles[d.role]; const b=F[br].text,c=F[cr].text;
  pincheck("inverse."+d.role+".baseline",b,d.baseline);pincheck("inverse."+d.role+".current",c,d.current);
  if(d.kind==="JSON_ROOTS"){
   let v=JSON.parse(b);
   const actual=JSON.parse(c), keys=[...new Set([...Object.keys(v),...Object.keys(actual)])].filter(k=>!eq(v[k],actual[k])).sort();
   check("inverse."+d.role+".exact-changed-roots",eq(keys,d.groups.map(g=>g.key).sort()),{keys});
   for(const [i,g]of d.groups.entries()){
    check("inverse."+d.role+"."+i+".before",eq(v[g.key],g.old),{key:g.key});
    v[g.key]=g.new;
   }
   check("inverse."+d.role+".forward",eq(v,actual),{groups:d.groups.length});
   for(const g of [...d.groups].reverse()){check("inverse."+d.role+"."+g.key+".reverse-new",eq(v[g.key],g.new),{});v[g.key]=g.old;}
   check("inverse."+d.role+".reverse",eq(v,JSON.parse(b)),{});
  }else{
   let s=b;
   for(const [i,g]of d.groups.entries()){
    const prefix="inverse."+d.role+"."+i;
    pincheck(prefix+".before",s,g.before);
    const offsets=count(s,g.old);
    check(prefix+".old-occurrences",offsets.length===g.count&&eq(offsets,g.old_offsets),{count:offsets.length,offsets});
    const next=s.split(g.old).join(g.new);
    const mapped=offsets.map((x,j)=>x+j*(g.new.length-g.old.length));
    check(prefix+".new-positions",eq(mapped,g.new_offsets)&&g.new_offsets.every(x=>next.slice(x,x+g.new.length)===g.new),{offsets:mapped});
    pincheck(prefix+".after",next,g.after);s=next;
   }
   check("inverse."+d.role+".forward",s===c,{groups:d.groups.length,regions:d.groups.reduce((n,g)=>n+g.count,0)});
   for(const [i,g]of [...d.groups].reverse().entries()){
    check("inverse."+d.role+".reverse."+i,pinEq(pin(s),g.after),{label:g.label});
    for(const at of [...g.new_offsets].reverse()){
     if(s.slice(at,at+g.new.length)!==g.new)throw Error("Reverse region mismatch");
     s=s.slice(0,at)+g.old+s.slice(at+g.new.length);
    }
    check("inverse."+d.role+".reverse-before."+i,pinEq(pin(s),g.before),{label:g.label});
   }
   check("inverse."+d.role+".reverse",s===b,{});
  }
  const recorded=packet.derivation_counts.find(x=>x.role===d.role);
  check("inverse."+d.role+".packet-count",recorded.groups===d.groups.length&&(d.kind==="JSON_ROOTS"||recorded.regions===d.groups.reduce((n,g)=>n+g.count,0)),recorded);
 }
 for(const role of api.full_changed_and_unchanged_functions){
  const [br,cr]=roles[role.role],bp=parseDefs(F[br].text),cp=parseDefs(F[cr].text);
  check("functions."+role.role+".exhaustive",eq(bp.map(x=>x.name),role.spans.map(x=>x.name))&&eq(cp.map(x=>x.name),role.spans.map(x=>x.name))&&role.count===cp.length,{count:cp.length});
  const changed=[];
  for(const s of role.spans){
   for(const which of ["baseline","current"]){
    const text=F[which==="baseline"?br:cr].text,sp=s[which],parsed=(which==="baseline"?bp:cp).find(x=>x.name===s.name);
    check("functions."+role.role+"."+s.name+"."+which+".full-span",text.slice(sp.start,sp.end).trimEnd()===sp.text&&parsed.text===sp.text&&parsed.start===sp.start,{start:sp.start,end:sp.end,bytes:sp.bytes});
    pincheck("functions."+role.role+"."+s.name+"."+which+".pin",sp.text,sp);
   }
   const unchanged=s.baseline.text===s.current.text;
   check("functions."+role.role+"."+s.name+".equality-claim",unchanged===s.unchanged,{unchanged});
   if(!unchanged)changed.push(s.name);
  }
  check("functions."+role.role+".changed-set",eq(changed,role.changed)&&role.unchanged===role.count-changed.length,{changed,unchanged:role.count-changed.length});
 }
 for(const helper of api.full_unchanged_helper_functions){
  const file=Object.values(F).find(f=>f.pin.git_blob===helper.pin.git_blob);
  check("helper."+helper.role+".complete-body-present",!!file,{pin:helper.pin});
  if(!file)continue;
  pincheck("helper."+helper.role+".body-pin",file.text,helper.pin);
  const defs=parseDefs(file.text);
  check("helper."+helper.role+".exhaustive",eq(defs.map(x=>x.name),helper.complete_functions.map(x=>x.name)),{count:defs.length});
  for(const s of helper.complete_functions){
   const parsed=defs.find(x=>x.name===s.name);
   check("helper."+helper.role+"."+s.name+".full-span",file.text.slice(s.start,s.end).trimEnd()===s.text&&parsed.text===s.text&&parsed.start===s.start,{start:s.start,end:s.end});
   pincheck("helper."+helper.role+"."+s.name+".pin",s.text,s.pin);
  }
 }
 check("functions.inverse-API-exact",eq(inverse.full_functions,api.full_changed_and_unchanged_functions),{});
 return{schema:"p196.prefix-clock-crop624.independent-derivations.v1",check_count:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,checks};
}