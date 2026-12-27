return function targetedCutEightJoin(I) {
 const rows=I.rows,checks=[];
 const ck=(name,passed,evidence=null)=>{checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 const {H}=new Function(I.utils+"return {H};")();
 for(const [key,v] of Object.entries(I.dependencies)){const p=H.textPin(v.raw);ck("Exact input "+key,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);}
 const bit=x=>Number.isInteger(x)&&x>=0&&x<=1;
 const coeff=x=>Number.isInteger(x)&&x>=0&&x<=18;
 const low=(p)=>p.reduce((c,x)=>Math.floor((x+c)/10),0);
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 ck("Exact 14 local rows",rows.join(",")==="M,K,J,C,B,F,A,E,D,U,R,Q,S,T");
 ck("Actual width lower bound makes columns8/9 interior",I.minimum_M_width>=10);
 const states=[],rawByM={},prefix8Checks=new Set();
 for(const M8 of [0,9])for(const ML8 of M8===0?[0,1]:[1])
 for(const MB9 of M8===0?[0,1]:[1])for(const CB9 of [0,1])for(const BB9 of [0,1]){
  const F8=10+2*CB9+BB9;if(F8>12)continue;
  for(let mask=0;mask<512;mask++){
   const bits=Array.from({length:9},(_,i)=>(mask>>i)&1);
   const [FB9,AB9,EB9,DB9,UB9,RB9,QB9,SB9,TB9]=bits;
   const D8=F8-3,U8=2*D8+DB9,R8=2*U8+UB9-19;
   if(!coeff(U8)||!coeff(R8)||R8<9)continue;
   const RB8=Math.floor((R8+RB9)/10);
   const Q7=15+RB8,Q8=2*R8+1+RB9-10*(1+RB8);
   if(!coeff(Q8))continue;
   const QB8=Math.floor((Q8+QB9)/10);
   const S8=(Q8+1)%10+Q7+QB8-10;
   const SB8=Math.floor((S8+SB9)/10),SL9=Math.floor((S8+1)/10);
   const T8=2*S8+1+SB9-10*(SL9+SB8),TB8=Math.floor((T8+TB9)/10);
   if(!coeff(S8)||!coeff(T8)||!guard(S8,1+SB9,TB9))continue;
   const Q8s=[M8,6,13,7,15+CB9,F8,F8-10,F8,F8-3,U8,R8,Q8,S8,T8];
   const L8=[ML8,1,0,1,0,0,1,0,0,1,1,1,1,0];
   const B8=[M8===0?0:1,0,1,0,1,1,0,1,0,1,RB8,QB8,SB8,TB8];
   const B9=[MB9,0,1,CB9,BB9,FB9,AB9,EB9,DB9,UB9,RB9,QB9,SB9,TB9];
   const L9=Q8s.map((x,r)=>Math.floor((x+L8[r])/10));
   if(!Q8s.every(coeff)||![...L8,...B8,...L9,...B9].every(bit))continue;
   if(!Q8s.every((x,r)=>Math.floor((x+B9[r])/10)===B8[r]))continue;
   const prev7=[6+9*ML8,9,9,9,9,9,9,6,9,18,17,Q7,10+RB8,1+2*RB8+SB8];
   const B7=[ML8,0,1,0,1,1,0,0,0,1,1,1,1,0];
   let good=true;
   for(let r=0;r<rows.length-1;r++){
    const out=(Q8s[r]+L8[r])%10;
    const next=I.grows[r]===1?
      out+prev7[r]+B8[r]-10*B7[r]:
      out+Q8s[r]+B9[r]-10*B8[r];
    if(next!==Q8s[r+1]){good=false;break;}
   }
   if(!good)continue;
   const pF=[18,16,13,5,17,6,9,9];
   const pA=[9,16,11,9,13,14,16,9];
   const pE=[10,6,9,2,4,9,12,6];
   const pD=[1,7,15,11,6,14,2,9];
   const pU=[2,15,11,3,14,8,5,18];
   const pR=[5,11,3,8,8,17,11,17];
   const pQ=[11,2,7,16,17,15,4,Q7];
   const pS=[2,4,9,14,15,14,10,10+RB8];
   const pT=[4,9,9,9,12,10,2,1+2*RB8+SB8];
   const prefixes=[pF,pA,pE,pD,pU,pR,pQ,pS,pT];
   for(let p=0;p<prefixes.length;p++){
    const r=p+5;if(low(prefixes[p])!==L8[r])throw Error("prefix low "+rows[r]);
    prefix8Checks.add(rows[r]);
   }
   const state={id:states.length,M8,ML8,CB9,BB9,Q8:Q8s,L8,B8,L9,B9};
   states.push(state);rawByM[M8]=(rawByM[M8]||0)+1;
  }
 }
 ck("Every fixed later low carry derived from its retained prefix",prefix8Checks.size===9);
 const survivors=[],rejected=[],jointCounts={},row9Values=rows.map(()=>new Set()),M9Groups={};
 let totalPaths=0;
 for(const state of states){
  const edges=rows.map(()=>new Map()),forward=rows.map(()=>new Set());
  for(let x=0;x<=18;x++)forward[0].add(x);
  for(let r=0;r<rows.length;r++){
   for(const x of forward[r]){
    const E=[];
    for(const z of [0,1]){
     if(Math.floor((x+z)/10)!==state.B9[r])continue;
     const ll=Math.floor((x+state.L9[r])/10);if(!bit(ll))continue;
     const out=(x+state.L9[r])%10;
     const y= r===rows.length-1?null:
       I.grows[r]===1?out+state.Q8[r]+state.B9[r]-10*state.B8[r]:
       out+x+z-10*state.B9[r];
     if(y!==null&&!coeff(y))continue;
     E.push({inner:z,next:y,low10:ll});
     if(y!==null)forward[r+1].add(y);
    }
    edges[r].set(x,E);
   }
  }
  const viable=rows.map(()=>new Set()),ways=rows.map(()=>new Map());
  for(let r=rows.length-1;r>=0;r--){
   for(const x of forward[r]){
    const E=edges[r].get(x)||[];
    let count=0;
    for(const e of E)if(r===rows.length-1||viable[r+1].has(e.next))
      count+=r===rows.length-1?1:ways[r+1].get(e.next);
    if(count){viable[r].add(x);ways[r].set(x,count);}
   }
  }
  if(!viable[0].size){rejected.push(state.id);continue;}
  const M9=[...viable[0]].sort((a,b)=>a-b);
  const pathCount=M9.reduce((n,x)=>n+ways[0].get(x),0);
  totalPaths+=pathCount;
  const vSets=rows.map(()=>new Set());vSets[0]=new Set(M9);
  const row9Choices=rows.map(()=>[]);
  for(let r=0;r<rows.length;r++){
   for(const x of [...vSets[r]].sort((a,b)=>a-b)){
    for(const e of edges[r].get(x)||[]){
     if(r!==rows.length-1&&!viable[r+1].has(e.next))continue;
     row9Choices[r].push([x,e.inner,e.low10]);
     row9Values[r].add(x);
     if(r!==rows.length-1)vSets[r+1].add(e.next);
    }
   }
  }
  const small={id:state.id,M8:state.M8,ML8:state.ML8,
    CB9:state.CB9,BB9:state.BB9,F8:state.Q8[5],
    B9:state.B9.slice(),RBack8:state.B8[10],
    U8:state.Q8[9],R8:state.Q8[10],Q8:state.Q8[11],S8:state.Q8[12],T8:state.Q8[13],
    M9,pathCount,row9Choices};
  survivors.push(small);
  const joint=[state.M8,state.CB9,state.BB9,state.Q8[5],state.B9[8],state.B9[9],
    state.B8[10],state.B9[10],state.B9[11],state.Q8[10],state.Q8[11],state.Q8[12]].join(",");
  jointCounts[joint]=(jointCounts[joint]||0)+1;
  const group=state.M8+"/"+state.Q8[5];
  if(!M9Groups[group])M9Groups[group]=new Set();
  for(const x of M9)M9Groups[group].add(x);
 }
 ck("Every locally necessary state either survives or is rejected",survivors.length+rejected.length===states.length);
 ck("All path counts are exact safe integers",Number.isSafeInteger(totalPaths));
 const projected=Object.entries(jointCounts).sort(([a],[b])=>a.localeCompare(b)).map(([key,multiplicity])=>({ports:key.split(",").map(Number),multiplicity}));
 const summary={
  local_column8_states:states.length,raw_by_M8:rawByM,
  adjacent_column9_survivors:survivors.length,rejected_states:rejected.length,
  complete_local_assignment_count:totalPaths,projected_ports:projected.length,
  M9_by_M8_F8:Object.fromEntries(Object.entries(M9Groups).map(([k,s])=>[k,[...s].sort((a,b)=>a-b)])),
  row9_values:Object.fromEntries(rows.map((r,i)=>[r,[...row9Values[i]].sort((a,b)=>a-b)]))
 };
 return {
  schema:"p196-cut-eight-targeted-older-forward-join-v1",
  status:"NECESSARY_TWO_COLUMN_DATA_ONLY_NOT_A_REALIZATION",
  scope:I.scope,rows,grows:I.grows,checks:checks.length,check_records:checks,summary,
  port_columns:["M8","backC9","backB9","F8","backD9","backU9","backR8","backR9","backQ9","R8","Q8","S8"],
  projected_ports:projected,states8:states,rejected_state_ids:rejected,surviving_states:survivors,
  actions:{host:false,native:false,old_graph:false,candidate_search:false,chosen_width:false}
 };
};
