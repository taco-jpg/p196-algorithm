export function review338(I,pin) {
  const checks=[];
  const need=(ok,label,details=null)=>{checks.push({label,passed:!!ok,details});};
  const source=I.source,audit=I.audit,P=I.plan,B=I.parentPlan;
  need(pin(source).blob==="807748c9cdc64e86c6e63e0382f8f2a2a609f3e9","complete selected source identity");
  need(pin(audit).blob==="93abf5f4da2de907522fa389ac6eab43b6ca8ddc","complete full2 audit identity");
  const endpoints=[
    ["actual_three_three_eight_impossible","[3,3,8]"],
    ["actual_six_six_sixteen_impossible","[6,6,16]"]
  ];
  const compact=s=>s.replace(/\s+/g,"");
  for(const[name,head]of endpoints){
    const expected="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3="+head+") : False";
    const i=source.indexOf("theorem "+name),e=source.indexOf(" := by",i);
    need(i>=0&&e>i&&compact(source.slice(i+("theorem "+name).length,e))===compact(expected),"complete public type "+name);
    need(audit.includes("BThreeThreeEightObstruction."+name+" t n d can head"),"audit applies same complete public type "+name);
    need(source.includes("#print axioms Direct196Overflow.BThreeThreeEightObstruction."+name),"source axiom endpoint "+name);
    need(audit.includes("#print axioms Direct196Overflow.BThreeThreeEightObstruction."+name),"audit axiom endpoint "+name);
  }
  need((source.match(/^theorem /gm)||[]).length===2,"exact two public theorem declarations");
  need((source.match(/^private theorem /gm)||[]).length===11,"eleven new private composition lemmas");
  need((source.match(/^def /gm)||[]).length===0,"no new public predicates");
  need((audit.match(/^example /gm)||[]).length===2,"full2 audit example count");
  need(!/\b(sorry|admit|native_decide|unsafe|partial)\b/.test(source),"no proof holes or opaque computation");
  need(!/^axiom\s/m.test(source),"no custom axioms");
  const imported=Array.from(source.matchAll(/^import (\S+)$/gm),m=>m[1]);
  need(JSON.stringify(imported)===JSON.stringify(P.target.imports),"actual candidate imports equal plan");
  need(P.accepted_provider_count===124&&P.pending_provider_count===2&&P.total_predecessors===126&&P.node_count===127,"exact124 accepted plus2 pending scope");
  need(Object.keys(P.accepted_providers).length===124,"accepted record count");
  need(Object.keys(P.pending_providers).length===2,"pending record count");
  for(const[n,r]of Object.entries(B.accepted_providers))need(JSON.stringify(P.accepted_providers[n])===JSON.stringify(r),"literal inherited accepted record "+n);
  for(const[n,r]of Object.entries(B.pending_providers))need(JSON.stringify(P.pending_providers[n])===JSON.stringify(r),"literal inherited pending record "+n);
  need(JSON.stringify(P.pending_providers[B.target.module])===JSON.stringify(B.target),"pending335 exact whole prior target row");
  need(P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0,"native/rebuild/replay zero");
  const graph=P.graph,order=P.topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i]));
  need(new Set(order).size===127&&order.length===127&&Object.keys(graph).length===127,"127 distinct topological nodes");
  const records={...P.accepted_providers,...P.pending_providers,[P.target.module]:P.target};
  for(const[n,deps]of Object.entries(graph)){
    need(JSON.stringify(deps)===JSON.stringify(records[n].imports),"record/import graph join "+n);
    for(const d of deps)need(d==="Lean"||d==="Std"||(pos[d]!==undefined&&pos[d]<pos[n]),"topological edge "+d+" -> "+n);
  }
  const reachable=new Set();
  function visit(n){if(n==="Lean"||n==="Std"||reachable.has(n))return;reachable.add(n);for(const d of graph[n]||[])visit(d);}
  visit(P.target.module);need(reachable.size===127,"minimal transitive closure has every127 node");
  for(const a of I.attribution.aliases){
    const donor=I.donorBodies[a.module];
    need(typeof donor==="string"&&pin(donor).blob===a.source_pin.blob,"exact private supplier source "+a.alias);
    need(donor.includes("private theorem "+a.declaration.split(".").pop()),"private supplier declaration exists "+a.alias);
    need(source.includes('macro "'+a.alias+'"')&&source.includes("`"+a.module+"\n")&&source.includes("`"+a.declaration+"))"),"official private alias binds exact module/declaration "+a.alias);
    need(a.copied_proof===false,"supplier proof reused by reference "+a.alias);
  }
  for(const m of source.matchAll(/inverse338((?: _)+) (cell\d)/g))need((m[1].match(/_/g)||[]).length===6,"inverse explicit arity at "+m.index);
  need(source.includes("obtain ⟨_far3,alternatives⟩ := nineOne338")&&source.includes("rcases alternatives with ⟨q2,_low3⟩ | ⟨q2,_low3⟩"),"both neutral-nine branches retained");
  need(source.includes("six_four_nine_or_fourteen_impossible (t-1) R 0")&&source.includes("six_four_nine_or_fourteen_impossible (t-1) R 1"),"both neutral-nine branch consumers use same r and R");
  need(source.includes("have room6 : 6≤n")&&source.includes("currentAd.2.2.2.2 2")&&source.includes("have roomR : 5≤R"),"329 odd-center bridge before growing predecessor");
  need(source.includes("have reflected := ad.2.2.2.1 1")&&source.includes("R-1-1=2"),"338 growing predecessor width-four reflection excluded");
  need(source.includes("obtain ⟨q2,_low3,_far3⟩ := eighteen338"),"18 cell uses existing exact helper");
  const ng=(y,lo,hi)=>{
    const r=[];
    for(let x=0;x<=18;x++)for(let far=0;far<2;far++)
      if(Math.floor((x+far)/10)===hi&&(x+lo)%10+(x+far)%10===y)
        r.push([x,Math.floor((x+lo)/10),far]);
    return r;
  };
  const local=[
    [3,0,0,[[1,0,1]]],[2,0,1,[[11,1,0]]],[3,0,1,[[11,1,1]]],
    [8,0,0,[[4,0,0]]],[16,0,0,[[8,0,0]]],[18,0,0,[[9,0,0]]],
    [9,0,0,[[4,0,1]]],[9,0,1,[[9,0,1],[14,1,1]]],
    [14,0,0,[[7,0,0]]],[17,0,1,[[18,1,1]]],
    [2,1,0,[[0,0,1]]],[4,1,0,[[1,0,1]]],
    [0,0,1,[[10,1,0]]],[0,0,0,[[0,0,0]]]
  ];
  for(const[y,l,h,want]of local)need(JSON.stringify(ng(y,l,h))===JSON.stringify(want),"closed NG arithmetic "+[y,l,h],{solutions:ng(y,l,h)});
  function ngRows(ys){
    let states=[{q:[],lo:[0],hi:[0]}];
    for(const y of ys)states=states.flatMap(s=>ng(y,s.lo[s.lo.length-1],s.hi[s.hi.length-1]).map(([x,l,h])=>({q:[...s.q,x],lo:[...s.lo,l],hi:[...s.hi,h]})));
    return states;
  }
  const chains=[
    [[6,6,16],[[3,3,8]]],[[12,0,8],[[6,0,4]]],[[12,0,17],[[6,0,8]]],
    [[12,9,17],[[6,4,18]]],[[6,4,18],[[3,2,9]]],
    [[12,9,9],[[6,4,9],[6,4,14]]],[[6,4,9],[[3,2,4]]],[[6,4,14],[[3,2,7]]],
    [[6,0,4],[[3,0,2]]],[[6,0,8],[[3,0,4]]],
    [[3,0,2],[[1,10,0]]],[[3,0,4],[[1,10,1]]]
  ];
  const chainRows=[];
  for(const[y,want]of chains){const rows=ngRows(y);chainRows.push({current:y,rows});need(JSON.stringify(rows.map(x=>x.q))===JSON.stringify(want),"closed full-prefix NG consistency "+y,{rows});}
  function gRows(h,s,t){
    const out=[],x0=h+9;
    for(let A=0;A<19;A++)for(let B=0;B<19;B++)for(let p=0;p<2;p++)for(let q=0;q<2;q++)for(let f=0;f<2;f++){
      const low2=Math.floor((A+1)/10);
      if(Math.floor((x0+p)/10)===1&&Math.floor((A+q)/10)===p&&Math.floor((B+f)/10)===q&&
        s===(A+1)%10+(x0+p)%10&&t===(B+low2)%10+(A+q)%10)
        out.push({q:[x0,A,B],far:[1,p,q,f],low:[0,1,low2,Math.floor((B+low2)/10)]});
    }return out;
  }
  const g338=gRows(3,3,8),g329=gRows(3,2,9);
  need(g338.length===6&&g338.every(r=>r.q[1]===9*r.far[1]&&r.q[2]===8+9*r.far[2]&&r.far[1]<=r.far[2]),"growing338 all six local port realizations",{rows:g338});
  need(g329.length===1&&JSON.stringify(g329[0])===JSON.stringify({q:[12,9,9],far:[1,0,0,0],low:[0,1,1,1]}),"growing329 exact SAME source and ports",{rows:g329});
  need(gRows(6,6,16).length===0,"growing6616 absent under exact local balance");
  for(let v=0;v<9;v++)need(gRows(3,2,v).length===0,"growing32 below9 absent: "+v);
  for(let b=0;b<2;b++){
    need(Math.floor((8+9*b)/2)===4+4*b,"1208/12017 third quotient "+b);
    need(Math.floor((4+4*b)/2)===2+2*b,"604/608 third quotient "+b);
    need(Math.floor((2+2*b-1)/2)===b,"302/304 third quotient "+b);
  }
  return {schema:"p196.338.author-source-static-review.v1",status:"SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_335",author:"/root/lean_environment/retained169_scope_check",independent_peer:false,checks,check_count:checks.length,failure_count:checks.filter(c=>!c.passed).length,chainRows,growing:{g338,g329},source:pin(source),audit:pin(audit),native_actions:0,qualification:"Static source/API/graph and closed finite arithmetic checks only. No Lean elaboration, kernel replay, native query or accepted proof execution occurred. Pending621/335 source authority remains pending until actual receipts are joined."};
}
