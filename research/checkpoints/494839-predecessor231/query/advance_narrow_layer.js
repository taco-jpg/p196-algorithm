function advanceNarrowJoinedLayer(input, prior, previous) {
 const start=Date.now(),limit=input.limits,stats={candidate_checks:0,edge_checks:0};
 const need=(p,m)=>{if(!p)throw Error(m);};
 need(input.base===0&&input.width===23&&prior.states.length===640&&prior.transitions.length===12160,"fixed narrow scope");
 const decode=n=>[...Array(8)].map((_,j)=>(n>>j)&1).concat([Math.floor(n/256)]);
 const encode=s=>s.slice(0,8).reduce((a,x,j)=>a+x*(2**j),0)+256*s[8];
 const outInitial=encode(input.outgoing.initial),ib=input.incoming,ob=input.outgoing;
 const shared=(sid,oid)=>{const a=prior.states[sid],b=decode(oid);return a[4]===b[0]&&a[5]===b[1];};
 const result={schema:"p196-narrow-width23-layer-v1",width:previous?previous.width+1:1,status:"PENDING",records:[],stats,full_cycle_claim:false,native_verified:false};
 const seen=new Set();
 function add(record){const key=record[0]*2560+record[1];if(seen.has(key))return;need(result.records.length<limit.max_states,"STATE_LIMIT");seen.add(key);result.records.push(record);}
 function guard(){need(Date.now()-start<=limit.wall_ms,"WALL_LIMIT");need(stats.candidate_checks<=limit.max_candidates,"CANDIDATE_LIMIT");}
 function branches(code,a,ha){
  const s=decode(code),b=(a+s[0])%10+(a+ha)%10,c=(b+s[2])%10+s[8],out=[];
  if(a>18||b>18||c>18||Math.floor((a+ha)/10)!==s[1])return out;
  for(let hb=0;hb<2;hb++)for(let hc=0;hc<2;hc++)for(let hd=0;hd<2;hd++){
   stats.candidate_checks++;const d=(c+s[4])%10+(c+hc)%10;
   if(d>18||Math.floor((b+hb)/10)!==s[3]||Math.floor((c+hc)/10)!==s[5]||Math.floor((d+hd)/10)!==s[7])continue;
   const n=[Math.floor((a+s[0])/10),ha,Math.floor((b+s[2])/10),hb,Math.floor((c+s[4])/10),hc,Math.floor((d+s[6])/10),hd,(b+hb)%10];
   if(n.slice(0,8).some(x=>x>1)||n[8]>9)continue;
   out.push({code:encode(n),letters:[b,c,d]});
  }return out;
 }
 function prefix(j,a,letters,nextCode){
  if(j<input.shared_prefix.length&&a!==input.shared_prefix[j])return false;
  const s=decode(nextCode),cut=j+1;
  if(Object.hasOwn(input.shared_high_cuts,String(cut))&&s[1]!==input.shared_high_cuts[String(cut)])return false;
  if(j===0)return letters[0]===4&&letters[1]===10&&letters[2]===1;
  if(j===1)return (letters[0]===6||letters[0]===15)&&letters[1]===10&&letters[2]===2;
  return true;
 }
 const terminal=code=>{const s=decode(code);return s.slice(0,8).every((x,j)=>x===ob.scalar_carries[Math.floor(j/2)])&&2*ob.scalar_digits[0]===ob.scalar_tails[1]&&ob.scalar_digits[1]+s[8]===ob.scalar_tails[2]&&2*ob.scalar_digits[2]===ob.scalar_tails[3];};
 try {
  if(previous===null){
   for(let fi=0;fi<prior.first_transitions.length;fi++){const e=prior.first_transitions[fi],s=prior.states[e[0]];
    if(e[2]!==input.prefixA[0]||e[3]!==input.prefixB[0]||e[4]!==-1)continue;
    need([s[0],s[2],s[4]].every((x,j)=>x===ib.low_inlets[j])&&[s[1],s[3],s[5]].every((x,j)=>x===ib.high_exits[j]),"first ports");
    need(shared(e[1],outInitial),"first no emission");add([e[1],outInitial,-1,fi]);
   }
  } else {
   need(previous.status==="COMPLETE_LAYER"&&previous.width>=1&&previous.width<23,"previous completed layer");
   const m=previous.width,j=m-1,adj=Array.from({length:640},()=>[]);
   for(let k=0;k<prior.transitions.length;k++)adj[prior.transitions[k][0]].push(k);
   const ending=prior.base_endings.find(x=>x.base===0),ends=new Map(ending.terminal_edges.map((x,index)=>[x.edge,{...x,index}]));
   outer:for(let p=0;p<previous.records.length;p++){
    if(p%32===0)guard();const [sid,oid]=previous.records[p];need(shared(sid,oid),"current shared cuts");
    for(const eid of adj[sid]){
     stats.edge_checks++;const e=prior.transitions[eid],n=prior.states[e[1]];
     if(m<input.prefixA.length&&e[2]!==input.prefixA[m])continue;
     if(m<input.prefixB.length&&e[3]!==input.prefixB[m])continue;
     if(j<input.shared_prefix.length&&e[4]!==input.shared_prefix[j])continue;
     if(m===22&&!ends.has(eid))continue;
     for(const o of branches(oid,e[4],n[5])){
      if(!shared(e[1],o.code)||!prefix(j,e[4],o.letters,o.code))continue;
      if(m===22){
       const en=ends.get(eid),cl=en.closure;
       for(const last of branches(o.code,cl.last_C,ob.scalar_carries[0])){
        const ns=decode(last.code);
        if(ns[0]!==ob.scalar_carries[0]||!terminal(last.code)||cl.last_C!==ob.scalar_tails[0]||last.letters.some((x,k)=>x!==ob.scalar_tails[k+1]))continue;
        result.records.push([e[1],o.code,p,eid,last.code,en.index]);result.status="WIDTH23_LOCAL_WITNESS_FOUND";break outer;
       }
      }else add([e[1],o.code,p,eid]);
     }
    }
   }
  }
  guard();if(result.status==="PENDING")result.status=result.records.length?"COMPLETE_LAYER":"EMPTY_AT_THIS_FIXED_WIDTH";
 }catch(e){result.status="PARTIAL_LIMIT_OR_ERROR";result.error=String(e);}
 result.stats.elapsed_ms=Date.now()-start;
 result.qualification="New restricted fixed-width search only; no all-width or full-cap exclusion.";
 return result;
}
