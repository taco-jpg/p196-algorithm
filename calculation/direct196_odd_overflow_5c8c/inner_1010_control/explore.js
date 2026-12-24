function exploreATail(maxStates=200000) {
  const key=s=>s.join(",");
  const initial=[];
  for(let hh=0;hh<=1;hh++)for(let fh=0;fh<=1;fh++)initial.push([0,14,0,hh,0,0,1,fh,1,0]);
  for(let fh=0;fh<=1;fh++)initial.push([9,14,1,1,0,0,1,fh,1,0]);
  const nodes=new Map(), queue=[];
  for(const s of initial){const k=key(s);nodes.set(k,{state:s,parent:null,depth:0});queue.push(k);}
  const edges=[];let oddEdge=null;
  for(let cur=0;cur<queue.length;cur++){
    const k=queue[cur],nd=nodes.get(k),[ph,pf,hl,hh,gl,gh,fl,fh,el,eh]=nd.state;
    for(let h=0;h<=18;h++)for(let hri=0;hri<=1;hri++){
      if(Math.floor((h+hri)/10)!==hh)continue;
      const g=(h+hl)%10+(ph+hh)%10;
      for(let gri=0;gri<=1;gri++){
        if(Math.floor((g+gri)/10)!==gh)continue;
        const f=(g+gl)%10+(g+gri)%10;
        for(let fri=0;fri<=1;fri++){
          if(Math.floor((f+fri)/10)!==fh)continue;
          const e=(f+fl)%10+(pf+fh)%10;
          for(let eri=0;eri<=1;eri++){
            if(Math.floor((e+eri)/10)!==eh)continue;
            const d=(e+el)%10+(e+eri)%10;
            if(d!==0&&d!==11)continue;
            const ns=[h,f,Math.floor((h+hl)/10),hri,Math.floor((g+gl)/10),gri,Math.floor((f+fl)/10),fri,Math.floor((e+el)/10),eri];
            const nk=key(ns),edge={from:k,to:nk,h,g,f,e,d,inner:[hri,gri,fri,eri]};
            edges.push(edge);
            if(f%2===1&&!oddEdge)oddEdge=edge;
            if(!nodes.has(nk)){
              if(nodes.size>=maxStates)throw Error("state budget exceeded");
              nodes.set(nk,{state:ns,parent:{from:k,edge},depth:nd.depth+1});queue.push(nk);
            }
          }
        }
      }
    }
  }
  const pathTo=k=>{const es=[];for(let n=nodes.get(k);n.parent;n=nodes.get(n.parent.from))es.push(n.parent.edge);return es.reverse();};
  return {schema:"p196.conditional_inward_carry_exploration.v1",status:"COMPUTATIONAL_MODEL_ONLY_NOT_LEAN_VERIFIED",state_order:["previousH","previousF","lowH","highH","lowG","highG","lowF","highF","lowE","highE"],initial,nodes:[...nodes.entries()].map(([k,v])=>({key:k,state:v.state,depth:v.depth})),edges,first_odd:oddEdge?{path:[...pathTo(oddEdge.from),oddEdge]}:null,limits:{maxStates},scope:"Only noncentral inward positions of the same H-growth/G-nongrowth/F-growth/E-nongrowth history; symmetric central closure and orbit realization are not assumed or proved."};
}

function analyseACentres(graph) {
  const by=new Map(graph.nodes.map(n=>[n.key,n.state]));
  const out=new Map();for(const e of graph.edges){if(!out.has(e.from))out.set(e.from,[]);out.get(e.from).push(e);}
  const binary=n=>n===0||n===11;
  function closeEvenH(s){
    const [ph,pf,hl,hh,gl,gh,fl,fh,el,eh]=s;
    if(hl!==hh)return null;
    const g=2*((ph+hl)%10);
    if(Math.floor((g+gl)/10)!==gh)return null;
    const f=2*((g+gl)%10);
    if(Math.floor((f+fl)/10)!==fh)return null;
    const e=(f+fl)%10+(pf+fh)%10,ec=Math.floor((e+el)/10);
    if(Math.floor((e+ec)/10)!==eh)return null;
    const d=(e+el)%10+(e+ec)%10;
    return binary(d)?{kind:"H_even",g,f,e,d}:null;
  }
  function closeOddH(s){
    const [ph,pf,hl,hh,gl,gh,fl,fh,el,eh]=s,result=[];
    for(let h=0;h<=18;h+=2){
      if(Math.floor((h+hl)/10)!==hh)continue;
      const g=(h+hl)%10+(ph+hh)%10,gc=Math.floor((g+gl)/10);
      if(Math.floor((g+gc)/10)!==gh)continue;
      const f=(g+gl)%10+(g+gc)%10,fc=Math.floor((f+fl)/10);
      if(Math.floor((f+fc)/10)!==fh)continue;
      const en=(f+fl)%10+(pf+fh)%10,em=2*((f+fc)%10),ec1=Math.floor((en+el)/10),ec2=Math.floor((em+ec1)/10);
      if(Math.floor((en+ec2)/10)!==eh)continue;
      const dn=(en+el)%10+(en+ec2)%10,dm=2*((em+ec1)%10);
      if(binary(dn)&&binary(dm))result.push({kind:"H_odd",h,g,f,e_near:en,e_middle:em,d_near:dn,d_middle:dm});
    }
    return result;
  }
  const initial=graph.initial.map(s=>({key:s.join(","),odd:false,parent:null,depth:0}));
  const seen=new Map(initial.map(n=>[n.key+"|0",n])),queue=[...seen.keys()];
  const closures=[];let firstOdd=null;
  for(let p=0;p<queue.length;p++){
    const sk=queue[p],n=seen.get(sk),s=by.get(n.key);
    const c=[closeEvenH(s),...closeOddH(s)].filter(Boolean);
    for(const z of c){
      const odd=n.odd||z.f%2===1;
      const rec={state:n.key,depth:n.depth,odd,closure:z};
      closures.push(rec);
      if(odd&&!firstOdd){
        const path=[];for(let a=n;a.parent;a=seen.get(a.parent.previous))path.push(a.parent.edge);
        firstOdd={...rec,initial:graph.initial.find(t=>t.join(",")===(path.length?path[path.length-1].from:n.key)),path:path.reverse()};
      }
    }
    for(const e of out.get(n.key)||[]){
      const odd=n.odd||e.f%2===1,nk=e.to+"|"+Number(odd);
      if(!seen.has(nk)){seen.set(nk,{key:e.to,odd,parent:{previous:sk,edge:e},depth:n.depth+1});queue.push(nk);}
    }
  }
  return {schema:"p196.conditional_inward_centre_analysis.v1",status:"COMPUTATIONAL_MODEL_ONLY_NOT_LEAN_VERIFIED",reachable_with_parity:seen.size,closures,first_odd:firstOdd,scope:"Symbolic paired-column middle constraints only; any returned control still requires explicit complete decimal realization and Lean proof."};
}

function findResidueCompatibleAControl(graph,centres,maxStates=200000) {
  const out=new Map();for(const e of graph.edges){if(!out.has(e.from))out.set(e.from,[]);out.get(e.from).push(e);}
  const closureMap=new Map();for(const c of centres.closures){if(!closureMap.has(c.state))closureMap.set(c.state,[]);const a=closureMap.get(c.state);if(!a.some(z=>JSON.stringify(z)===JSON.stringify(c.closure)))a.push(c.closure);}
  const mod=(a,n)=>((a%n)+n)%n;
  const stateKey=n=>[n.key,+n.odd,n.sum3,n.alt11,n.parity].join("|");
  const seen=new Map(),queue=[];
  for(let mParity=0;mParity<2;mParity++)for(const s of graph.initial){
    const n={key:s.join(","),odd:false,sum3:2,alt11:mod(mParity?23-s[0]:s[0],11),parity:1-mParity,parent:null,mParity,depth:0};
    const k=stateKey(n);if(!seen.has(k)){seen.set(k,n);queue.push(k);}
  }
  let found=null;
  for(let p=0;p<queue.length&&!found;p++){
    const id=queue[p],n=seen.get(id);
    for(const c of closureMap.get(n.key)||[]){
      if(!(n.odd||c.f%2===1))continue;
      const sum3=c.kind==="H_odd"?mod(n.sum3+c.h/2,3):n.sum3;
      const alt11=c.kind==="H_odd"?mod(n.alt11+(n.parity?-1:1)*c.h/2,11):null;
      if(sum3===0||(alt11!==null&&alt11!==0))continue;
      const path=[];let a=n;for(;a.parent;a=seen.get(a.parent.previous))path.push(a.parent.edge);
      found={mParity:a.mParity,initial:a.key.split(",").map(Number),path:path.reverse(),closure:c,sum3,H_mod11_if_odd:alt11,final_state:n.key,depth:n.depth};
      break;
    }
    for(const e of out.get(n.key)||[]){
      const z={key:e.to,odd:n.odd||e.f%2===1,sum3:mod(n.sum3+e.h,3),alt11:mod(n.alt11+(n.parity?-1:1)*e.h,11),parity:1-n.parity,parent:{previous:id,edge:e},depth:n.depth+1};
      const k=stateKey(z);if(!seen.has(k)){if(seen.size>=maxStates)throw Error("state budget exceeded");seen.set(k,z);queue.push(k);}
    }
  }
  return {status:"COMPUTATIONAL_MODEL_ONLY_NOT_LEAN_VERIFIED",visited:seen.size,found,scope:"Nonzero modulo3; additionally exact odd-length modulo11=0. For even H, any control still needs a decimal realization satisfying H modulo11=0."};
}
