/* Computational test of one additional nongrowth incoming edge for the exact saved width32 control words. No Lean-accepted completeness claim. */
function incoming(half){
 let states=new Map([["0,0",{a:0,b:0,count:1n,path:[],ports:[[0,0]]}]]);
 const layers=[{i:0,states:[{a:0,b:0,count:"1"}]}];
 for(let i=0;i<half.length;i++){
  const next=new Map();
  for(const z of states.values())for(let x=i===0?1:0;x<=18;x++)for(let d=0;d<=1;d++){
   const c=Math.floor((x+z.a)/10);if(Math.floor((x+d)/10)!==z.b||(x+z.a)%10+(x+d)%10!==half[i])continue;
   const k=c+","+d;if(next.has(k))next.get(k).count+=z.count;else next.set(k,{a:c,b:d,count:z.count,path:[...z.path,x],ports:[...z.ports,[c,d]]});
  }states=next;layers.push({i:i+1,states:[...states.values()].map(z=>({a:z.a,b:z.b,count:String(z.count),path:z.path}))});if(states.size===0)break;
 }
 return{layers,complete:[...states.values()].filter(z=>z.a===z.b&&z.path.length===half.length).map(z=>({...z,count:String(z.count)}))};
}
const targets=[
  {
    "marker": 4,
    "half": [
      2,
      4,
      17,
      11,
      11,
      16,
      15,
      5,
      10,
      6,
      6,
      11,
      11,
      6,
      6,
      11
    ]
  },
  {
    "marker": 7,
    "half": [
      2,
      4,
      17,
      14,
      4,
      4,
      11,
      9,
      9,
      9,
      9,
      9,
      9,
      9,
      9,
      9
    ]
  },
  {
    "marker": 7,
    "half": [
      2,
      4,
      17,
      14,
      9,
      9,
      1,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0,
      0
    ]
  }
];
console.log(JSON.stringify(targets.map(t=>({...t,result:incoming(t.half)})),null,2));
