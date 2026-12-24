#!/usr/bin/env node
const fs=require('node:fs'),crypto=require('node:crypto');const bytes=fs.readFileSync(process.argv[2]||'fourth-input.json');if(crypto.createHash('sha1').update(Buffer.from('blob '+bytes.length+'\0')).update(bytes).digest('hex')!=='25755077203c8f43e40788f411b347045a3c580e')throw Error('Input blob mismatch');
function buildFifthGraph(fourth) {
  const base=fourth.stages[8],assert=(p,m)=>{if(!p)throw Error(m);};
  const scalar=t=>[8,16,14,10,2,4][t%6],carry=t=>scalar(t)>=10?1:0;
  const code=(w,y,z,x)=>6859*x+361*z+19*y+w;
  const decode=a=>[a%19,Math.floor(a/19)%19,Math.floor(a/361)%19,Math.floor(a/6859)];
  const initial=base.map(ds=>ds.flatMap(a=>Array.from({length:19},(_,w)=>19*a+w)));
  const starts=initial.map(ds=>new Set(ds));
  const fourthEdges=fourth.finalEdges.map(es=>new Set(es.map(e=>e[0]+","+e[1])));
  const edges=Array.from({length:12},()=>[]);
  let inlet_cases=0,stationary_witness_cases=0,accepted_witnesses=0;
  for(let p=0;p<12;p++) {
    const c=carry(p),s=scalar(p),next=starts[(p+1)%12];
    for(const src of initial[p]){
      const [w,y,z,x]=decode(src);assert(code(w,y,z,x)===src,"code decode");
      const byTarget=new Map();
      const emit=(ww,yy,zz,xx,witness)=>{
        assert([ww,yy,zz,xx].every(a=>Number.isInteger(a)&&a>=0&&a<=18),"coefficient bounds");
        const dst=code(ww,yy,zz,xx);
        if(!next.has(dst))return;
        assert(fourthEdges[p].has(Math.floor(src/19)+","+Math.floor(dst/19)),"projection lost original edge");
        if(!byTarget.has(dst))byTarget.set(dst,[]);
        byTarget.get(dst).push(witness);accepted_witnesses++;
      };
      for(let b=0;b<=1;b++){
        inlet_cases++;
        const a=Math.floor((w+b)/10),l=Math.floor((y+a)/10),m=Math.floor((z+l)/10),
          h=Math.floor((x+c)/10),k=Math.floor((z+h)/10),j=Math.floor((y+k)/10),f=Math.floor((x+m)/10);
        if(p%2===1){
          if(f!==c)continue;
          emit((w+b)%10+(w+j)%10,(y+a)%10+(y+k)%10,(z+l)%10+(z+h)%10,(x+m)%10+(x+c)%10,{b});
        }else if(p%4===0){
          emit((y+a)%10+(w+j)%10,(z+l)%10+(y+k)%10,(x+m)%10+(z+h)%10,(s+f)%10+(x+c)%10,{b});
        }else{
          if((s+f)%10+(x+c)%10!==scalar((p+1)%240))continue;
          for(let v=0;v<=18;v++)for(let d=0;d<=1;d++){
            stationary_witness_cases++;
            if(b!==Math.floor((v+d)/10))continue;
            emit((w+b)%10+(v+Math.floor((w+j)/10))%10,(y+a)%10+(w+j)%10,(z+l)%10+(y+k)%10,(x+m)%10+(z+h)%10,{b,v,d});
          }
        }
      }
      for(const [dst,ws]of [...byTarget].sort((a,b)=>a[0]-b[0]))edges[p].push([src,dst,ws]);
    }
  }
  const inc=Array.from({length:12},()=>new Map()),out=Array.from({length:12},()=>new Map());
  for(let p=0;p<12;p++)for(const [a,b]of edges[p]){
    if(!out[p].has(a))out[p].set(a,new Set());out[p].get(a).add(b);
    const q=(p+1)%12;if(!inc[q].has(b))inc[q].set(b,new Set());inc[q].get(b).add(a);
  }
  const stages=[initial];
  while(true){
    const current=stages[stages.length-1],sets=current.map(ds=>new Set(ds));
    const nxt=current.map((ds,p)=>ds.filter(a=>[...(inc[p].get(a)||[])].some(b=>sets[(p+11)%12].has(b))&&[...(out[p].get(a)||[])].some(b=>sets[(p+1)%12].has(b))));
    if(nxt.every((ds,p)=>ds.length===current[p].length))break;
    stages.push(nxt);
    assert(stages.length<initial.flat().length+1,"finite monotone bound");
  }
  const final=stages[stages.length-1],fs=final.map(ds=>new Set(ds));
  const finalEdges=edges.map((es,p)=>es.filter(([a,b])=>fs[p].has(a)&&fs[(p+1)%12].has(b)));
  const projected=final.map(ds=>[...new Set(ds.map(a=>Math.floor(a/19)))].sort((a,b)=>a-b));
  const removed=base.map((ds,p)=>ds.filter(a=>!new Set(projected[p]).has(a)));
  return {schema:"p196-inner-fifth-projected-graph-v1",source_relation_commit:"42e71e8f7bbe04f85c542cb2f3347e318eb20e56",source_relation_blob:"fda388fb569c258a1417fb1f632032d888e646f2",fourth_input_blob:"25755077203c8f43e40788f411b347045a3c580e",classification:"COMPUTED_ONLY; Fourth finite and Fifth physical gates pending; no active cut",encoding:"code=6859*x+361*z+19*y+w",initial,edges,stages,finalEdges,roundCounts:stages.map(ss=>ss.map(ds=>ds.length)),totalCounts:stages.map(ss=>ss.reduce((n,ds)=>n+ds.length,0)),projectedFourth:projected,removedFourth:removed,counts:{inlet_cases,stationary_witness_cases,accepted_witnesses,initial_edges:edges.reduce((n,es)=>n+es.length,0),final_edges:finalEdges.reduce((n,es)=>n+es.length,0),projected_fourth:projected.reduce((n,ds)=>n+ds.length,0),removed_fourth:removed.reduce((n,ds)=>n+ds.length,0)}};
}
const fourth=JSON.parse(bytes.toString('utf8')),g=buildFifthGraph(fourth);
g.projectedPairs=g.projectedFourth.map(ds=>[...new Set(ds.map(a=>Math.floor(a/19)))].sort((a,b)=>a-b));const olds=fourth.stages[8].map(ds=>[...new Set(ds.map(a=>Math.floor(a/19)))].sort((a,b)=>a-b));g.removedPairs=olds.map((ds,p)=>ds.filter(a=>!g.projectedPairs[p].includes(a)));g.counts.projected_pairs=g.projectedPairs.reduce((n,ds)=>n+ds.length,0);g.counts.removed_pairs=g.removedPairs.reduce((n,ds)=>n+ds.length,0);
fs.writeFileSync(process.argv[3]||'fifth-graph.json',JSON.stringify(g)+'\n');console.log(JSON.stringify(g.counts));
