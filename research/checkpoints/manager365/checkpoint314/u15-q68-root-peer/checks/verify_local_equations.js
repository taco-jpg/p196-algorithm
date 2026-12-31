function scalarQ6Review(){
 const bits=[0,1],range=n=>Array.from({length:n+1},(_,i)=>i),checks=[],models={sixth:[],seventh:[],thirteen:[],downstream:[]};
 const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const ng=(x,l,b,bi)=>{const lo=Math.floor((x+l)/10);if(x<0||x>18||Math.floor((x+bi)/10)!==b)return null;const y=2*x+l+bi-10*(lo+b);return y<0?null:{x,y,l,b,lo,bi};};
 const gc=(x,previous,l,outer,bi)=>{const lo=Math.floor((x+l)/10),b=Math.floor((x+bi)/10),y=x+previous+l+b-10*(lo+outer);return y<0?null:{x,previous,y,l,outer,lo,b,bi};};
 for(const [name,y,l,b,target]of[["eight",8,1,0,[3,0,1]],["three",3,1,0,[1,0,0]],["one",1,0,1,[10,1,1]]]){
  const rows=range(18).flatMap(x=>bits.map(bi=>ng(x,l,b,bi))).filter(z=>z&&z.y===y);
  add("constant-ng:"+name,rows.length>0&&rows.every(z=>JSON.stringify([z.x,z.lo,z.bi])===JSON.stringify(target)),rows);
 }
 for(const phase of[[7,0,0],[16,1,1]]){
  for(const a6 of range(18))for(const b7 of bits){
   const s=gc(a6,phase[0],phase[1],phase[2],b7);if(!s||s.y!==10)continue;
   models.sixth.push({...s,phase});
   for(const a7 of range(18))for(const b8 of bits){
    const t=gc(a7,a6,s.lo,s.b,b8);if(!t||t.b!==b7)continue;
    models.seventh.push({phase,a6,a7,r7:t.y,l7:s.lo,b6:s.b,b7,l8:t.lo,b8});
   }
  }
 }
 add("sixth-two-alternatives",models.sixth.length>0&&models.sixth.every(s=>(s.x===3&&s.lo===0&&s.b===0)||(s.x===12&&s.lo===1&&s.b===1)),{count:models.sixth.length});
 add("growing-upper",models.seventh.length>0&&models.seventh.every(z=>z.r7<=13),{count:models.seventh.length,max:Math.max(...models.seventh.map(z=>z.r7))});
 models.thirteen=models.seventh.filter(z=>z.phase[0]===16&&z.r7===13);
 add("growing-thirteen",models.thirteen.length>0&&models.thirteen.every(z=>z.a6===3&&z.a7===9&&z.l7===0&&z.b6===0&&z.l8===0&&z.b7===1&&z.b8===1),models.thirteen);
 const upstream=[];
 for(const r of range(13))for(const rb of bits){
  const R=ng(r,1,1,rb);if(!R)continue;
  for(const ub of bits){const U=ng(R.y,0,0,ub);if(!U)continue;
   for(const vb of bits){const V=ng(U.y,0,1,vb);if(V)upstream.push({r,u:R.y,v:U.y,q:V.y,rl:R.lo,rb,ul:U.lo,ub,vl:V.lo,vb});}
  }
 }
 add("upstream-seven-bounds",upstream.length>0&&upstream.every(z=>z.r>=11&&z.rl===1&&z.u>=4&&z.u<=8&&z.ul===0&&z.u+20===2*z.r+1+z.rb&&z.v===2*z.u+z.ub&&z.q+10*(z.vl+1)===2*z.v+z.vb),{count:upstream.length});
 for(const q of range(11))for(const qi of bits){
  const Q=gc(q,8,0,0,qi);if(!Q||Q.y>18)continue;
  for(const hi of bits){const H=ng(Q.y,0,1,hi);if(!H)continue;
   for(const pi of bits){const P=ng(H.y,0,1,pi);if(!P||!(P.y===9||P.y<=4))continue;
    const z={q,h:Q.y,p:H.y,g:P.y,ql:Q.lo,qb:Q.b,qi,hl:H.lo,hi,pl:P.lo,pi};models.downstream.push(z);
    const one=(q===1||q===10)&&z.h===9&&z.p===9&&z.g===9&&q===1+9*z.ql&&z.qb===z.ql&&z.hl===0&&hi===1&&z.pl===0&&pi===1;
    const six=q===6&&z.h===14&&z.p===9&&z.g===9&&z.ql===0&&z.qb===0&&z.hl===1&&hi===1&&z.pl===0&&pi===1;
    const seven=q===7&&z.h===15&&z.p===10+hi&&z.g===2*hi+pi&&z.g<=3&&z.ql===0&&z.qb===0&&z.hl===1&&z.pl===1;
    const eight=q===8&&z.h===16&&z.p===12&&z.g===4&&z.ql===0&&z.qb===0&&z.hl===1&&hi===0&&z.pl===1&&pi===0;
    const nine=q===9&&z.h===17&&z.p===14&&z.g===9&&z.ql===0&&z.qb===0&&qi===0&&z.hl===1&&hi===0&&z.pl===1&&pi===1;
    add("downstream-case:"+models.downstream.length,[one,six,seven,eight,nine].filter(Boolean).length===1,z);
   }
  }
 }
 const contradictionModels=[];
 for(const q of[12,13])for(const qi of bits){const Q=gc(q,8,0,0,qi);if(!Q)continue;for(const hi of bits){const H=ng(Q.y,0,1,hi);if(!H)continue;for(const pi of bits){if(Math.floor((H.y+pi)/10)===1)contradictionModels.push({q,qi,hi,pi,h:Q.y,p:H.y});}}}
 add("q12-13-p-reflected-one-impossible",contradictionModels.length===0,contradictionModels);
 return {schema:"p196.root.q68.independent-local-arithmetic.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,models,qualification:"Finite scalar checks of displayed local equations only; no Lean invocation, whole-word realization, actual196 occurrence, DFA claim or branch exclusion."};
}
