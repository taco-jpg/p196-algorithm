// Exploratory code; no native or Lean execution is performed by this module.
export const runSingleWindow = function(){
 const bit=[0,1], div=a=>Math.floor(a/10), mod=a=>a%10, flat=(a,l,r)=>mod(a+l)+mod(a+r),grow=(a,l,p,b)=>mod(a+l)+mod(p+b);
 const terminal=new Map();
 function terminalOptions(g4,g5){
  const key=g4+","+g5;if(terminal.has(key))return terminal.get(key);
  const out=[];
  for(const gB5 of bit)for(const eB5 of bit)for(const bB5 of bit){
   const gB4=div(g4+gB5),e4=grow(g4,1,10,gB4),eB4=div(e4+eB5);
   const b4=flat(e4,0,eB5),bB4=div(b4+bB5),d4=flat(b4,0,bB5),d3=4+2*eB4+bB4;
   if(gB4>1||eB4>1||bB4>1||d4>9||d3>9)continue;
   for(const gB6 of bit)if(div(g5+gB6)===gB5){
    const e5=grow(g5,div(g4+1),g4,gB5);
    for(const eB6 of bit)if(div(e5+eB6)===eB5){
     const b5=flat(e5,div(e4),eB6);
     for(const bB6 of bit)if(div(b5+bB6)===bB5){
      const d5=flat(b5,div(b4),bB6);
      if(d5<=9)out.push({gB4,gB5,gB6,e4,eB4,eB5,eB6,b4,bB4,bB5,bB6,d3,d4,e5,b5,d5});
     }
    }
   }
  }
  terminal.set(key,out);return out;
 }
 const ancestors=[[9,6,12,0,1,0],[9,15,17,1,0,1],[10,7,13,0,0,0],[10,16,17,1,1,1],[11,8,13,0,1,0],[11,17,18,1,0,1]];
 const summary={},witnesses={},stateCounts={};let upperCount=0,localCount=0,finalCount=0;
 for(const [u4,q4,s4,qB4,sB5,qL5]of ancestors)for(const uB5 of bit){
  if(div(u4+uB5)!==1)continue;
  const v4=2*u4+1+uB5-20;
  if(v4<0)continue;
  for(const vB5 of bit){
   if(div(v4+vB5)!==0)continue;
   const r4=2*v4+vB5;
   for(const rB5 of bit){
    if(div(r4+rB5)!==0)continue;
    const rL5=div(r4+1),g4=2*r4+1+rB5-10*rL5;upperCount++;
    for(const previousBit of bit)for(const bB4 of bit){
     if(previousBit===0&&bB4!==0)continue;
     const b3=9+9*previousBit,b4=s4-9+9*bB4;
     if(b4>18||grow(b4,previousBit,b3,bB4)!==s4)continue;
     for(let b5=0;b5<=18;b5++)for(const bB6 of bit){
      const bB5=div(b5+bB6);
      if(div(b4+bB5)!==bB4)continue;
      const s5=grow(b5,bB4,b4,bB5);
      for(const sB6 of bit){
       if(div(s5+sB6)!==sB5)continue;
       const q5=flat(s5,1,sB6);
       for(const qB6 of bit){
        const qB5=div(q5+qB6);
        if(div(q4+qB5)!==qB4)continue;
        const u5=grow(q5,qL5,q4,qB5);
        for(const uB6 of bit){
         if(div(u5+uB6)!==uB5)continue;
         const v5=flat(u5,1,uB6);
         for(const vB6 of bit){
          if(div(v5+vB6)!==vB5)continue;
          const r5=flat(v5,0,vB6);
          for(const rB6 of bit){
           if(div(r5+rB6)!==rB5)continue;
           const g5=flat(r5,rL5,rB6);localCount++;
           const ts=terminalOptions(g4,g5);
           if(!ts.length)continue;
           finalCount+=ts.length;
           const key=[u4,q4,s4,g4].join(",");
           if(!summary[key])summary[key]={columns4:[u4,q4,s4,g4],columns5:{s:new Set(),q:new Set(),u:new Set(),v:new Set(),r:new Set(),g:new Set()},terminalPatterns:new Set()};
           const ss=summary[key];for(const [k,val]of Object.entries({s:s5,q:q5,u:u5,v:v5,r:r5,g:g5}))ss.columns5[k].add(val);
           for(const t of ts)ss.terminalPatterns.add([t.e4,t.b4,t.d3,t.d4,t.e5,t.b5,t.d5].join(","));
           if(!witnesses[key])witnesses[key]={upper:{u4,v4,r4,g4,uB5,vB5,rB5,rL5},ancestors:{q4,s4,previousBit,b4,b5,bB4,bB5,bB6,s5,sB5,sB6,q5,qB4,qB5,qB6,qL5},next:{u5,v5,r5,g5,uB6,vB6,rB6},terminal:ts[0]};
          }
         }
        }
       }
      }
     }
    }
   }
  }
 }
 return {status:"EXPLORATORY_LOCAL_FINITE_ARITHMETIC_NOT_LEAN_VERIFIED",upperCount,localCount,finalCount,
   rows:Object.values(summary).map(s=>({columns4:s.columns4,columns5:Object.fromEntries(Object.entries(s.columns5).map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])),terminalPatternCount:s.terminalPatterns.size})).sort((a,b)=>a.columns4.join(",").localeCompare(b.columns4.join(","))),
   witnesses,terminalMemoSize:terminal.size,limitation:"Necessary adjacent-column equations only; no symmetry, global extension, canonical actual196 membership or Lean acceptance is asserted."};
};
export const runAdjacentWindowDP = function(){
 const bit=[0,1], d=a=>Math.floor(a/10),m=a=>a%10,f=(a,l,r)=>m(a+l)+m(a+r),g=(a,l,p,b)=>m(a+l)+m(p+b);
 const ancestors=[[9,6,12,0,1,0],[9,15,17,1,0,1],[10,7,13,0,0,0],[10,16,17,1,1,1],[11,8,13,0,1,0],[11,17,18,1,0,1]];
 const modes=[1,0,1,0,0,0,1,0,0], all=new Map();
 function key(s){return s.tag+"|"+s.c.join(",")+"|"+s.l.join("")+"|"+s.b.join("");}
 for(const [u4,q4,s4,qB4,sB5,qL5]of ancestors)for(const uB5 of bit){
  if(d(u4+uB5)!==1)continue;const v4=2*u4+1+uB5-20;if(v4<0)continue;
  for(const vB5 of bit){if(d(v4+vB5)!==0)continue;const r4=2*v4+vB5;
   for(const rB5 of bit){if(d(r4+rB5)!==0)continue;const g4=f(r4,1,rB5);
    for(const p of bit)for(const bB4 of bit){const b3=9+9*p,b4=s4-9+9*bB4;
     if(b4>18||d(b3+bB4)!==p||g(b4,p,b3,bB4)!==s4)continue;
     for(const bB5 of bit)for(const qB5 of bit){
      if(d(b4+bB5)!==bB4||d(s4+sB5)!==1||d(q4+qB5)!==qB4)continue;
      if(f(s4,1,sB5)!==q4||g(q4,0,3,qB4)!==u4)continue;
      for(const gB5 of bit)for(const eB5 of bit)for(const fB5 of bit){
       const gB4=d(g4+gB5),e4=g(g4,1,10,gB4),eB4=d(e4+eB5),f4=f(e4,0,eB5),fB4=d(f4+fB5),d4=f(f4,0,fB5);
       if(d4>9||4+2*eB4+fB4>9)continue;
       const c=[b4,s4,q4,u4,v4,r4,g4,e4,f4,d4],l4=[p,1,0,1,0,1,1,0,0,0];
       const s={tag:[u4,q4,s4,g4].join(","),c,l:c.map((x,i)=>d(x+l4[i])),b:[bB5,sB5,qB5,uB5,vB5,rB5,gB5,eB5,fB5,0]};
       if(s.l[2]!==qL5)throw Error("lowQ mismatch");
       all.set(key(s),s);
      }
     }
    }
   }
  }
 }
 const stages=[];let current=all;
 function summary(current,column){const tags={};for(const s of current.values()){if(!tags[s.tag])tags[s.tag]={count:0,values:Array.from({length:10},()=>new Set())};const t=tags[s.tag];t.count++;s.c.forEach((v,i)=>t.values[i].add(v));}return {column,states:current.size,rows:Object.entries(tags).sort().map(([tag,t])=>({tag,count:t.count,values:t.values.map(x=>[...x].sort((a,b)=>a-b))}))};}
 stages.push(summary(current,4));
 for(let col=5;col<=7;col++){
  const next=new Map();
  for(const prev of current.values()){
   const c=[],b=[];
   function extend(i,a){
    if(a<0||a>18)return;
    c[i]=a;
    if(i===9){if(a>9)return;b[i]=0;const s={tag:prev.tag,c:[...c],l:c.map((x,j)=>d(x+prev.l[j])),b:[...b]};next.set(key(s),s);return;}
    for(const r of bit)if(d(a+r)===prev.b[i]){
     b[i]=r;
     const out=modes[i]?g(a,prev.l[i],prev.c[i],prev.b[i]):f(a,prev.l[i],r);
     extend(i+1,out);
    }
   }
   for(let a=0;a<=18;a++)extend(0,a);
  }
  current=next;stages.push(summary(current,col));if(current.size>150000)break;
 }
 return {schema:"P196_G10_ADJACENT_WINDOW_EXPLORATORY_V1",status:"FINITE_ARITHMETIC_NOT_LEAN_VERIFIED",modes,rows:["olderB","S","Q","U","V","R","G","E","terminalB","D"],stages,finalStates:[...current.values()],limitation:"Only necessary adjacent equations and low terminal D; no symmetry, global extension, actual196 occurrence or Lean proof is claimed."};
};
