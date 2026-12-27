function initialThirteen(base,makeNine,p,q) {
 const E=makeNine({states:100000,arcs:1000000,choices:4000000}),growth=E.growth.concat([0,0,p,q]),n=13;
 let states=[{codes:growth.map(h=>h?9:0),weight:"1",inputs:[],history:[growth.map(h=>h?9:0)]}],layers=[];
 for(const y of[11,11,0,0,0,0]){const next=new Map();let arcs=0;
  for(const s of states){const ins=[],cs=[];function visit(j,z){if(j===n){arcs++;const k=cs.join(","),old=next.get(k);if(old)old.weight=(BigInt(old.weight)+BigInt(s.weight)).toString();else next.set(k,{codes:cs.slice(),weight:s.weight,inputs:s.inputs.concat([ins.slice()]),history:s.history.concat([cs.slice()])});return;}for(const[x,c]of E.choices(s.codes[j],growth[j],z)){ins.push(x);cs.push(c);visit(j+1,x);ins.pop();cs.pop();}}visit(0,y);}
  states=[...next.values()];layers.push({y,states:states.length,arcs,weight:states.reduce((a,s)=>a+BigInt(s.weight),0n).toString()});
 }
 const ids=new Map(base.seeds.map(([id])=>[base.states[id].join(","),id])),c12=p?40:4,o12=p?68:64,c13=q?40:4,o13=q?68:64;
 const selected=states.filter(s=>ids.has(s.codes.slice(0,9).join(","))).map(s=>{const v11=16*ids.get(s.codes.slice(0,9).join(","))+4*(s.codes[9]-64)+s.codes[10]-64,v12=c12*v11+s.codes[11]-o12;return{...s,base11:v11,base12:v12,vertex:c13*v12+s.codes[12]-o13};});
 return{growth,p,q,count12:c12,offset12:o12,count13:c13,offset13:o13,layers,selected,allInitialStates:states.length,stats:E.stats,complete:true};
}

function terminalsThirteen(base,neutral,table12,table13,accept11,accept12,terminal) {
 const map11=new Map(accept11.map(e=>[e.vertex,e])),entries=[];let centresChecked=0,centresFailed=0;
 const decode=(c,h)=>({overflow:h,low:Math.floor(c%4/2),high:c%2,delay:Math.floor((c%64)/4)-1});
 const grow=[0,0,0,1,1,0,0,0,1,0,0,table12.h,table13.h];
 for(const e of accept12.entries){const v11=Math.floor(e.vertex/table12.count),c12=e.vertex%table12.count,baseTerm=map11.get(v11);
  for(let c13=0;c13<table13.count;c13++){const paths=[];
   e.paths.forEach((p12,twelvePath)=>{const p11=baseTerm.paths[p12.elevenTerminal],p=terminal.paths[p11.terminalPath],a11=neutral[v11%16][p.firstInputs[8]][p11.firstChoice],b11=neutral[a11.extra][p.secondInputs[8]][p11.secondChoice],a12=table12.table[c12][a11.inputs[1]][p12.firstChoice],b12=table12.table[a12.next][b11.inputs[1]][p12.secondChoice];
    table13.table[c13][a12.input].forEach((a13,firstChoice)=>table13.table[a13.next][b12.input].forEach((b13,secondChoice)=>{
     const s=decode(table13.offset+a13.next,table13.h),t=decode(table13.offset+b13.next,table13.h),q=b13.input;
     if(q%2!==0||Math.floor((q+s.low)/10)!==s.high||t.high!==s.low)return;
     const middle=p.middle.concat([64+Math.floor(a11.extra/4),64+a11.extra%4,table12.offset+a12.next,table13.offset+a13.next]);
     const lastInputs=p.secondInputs.concat(b11.inputs,[b12.input,b13.input]);
     let centre=[q],valid=true;for(let j=12;j>=0;j--){if(centre[0]!==lastInputs[j]){valid=false;break;}const state=decode(middle[j],grow[j]),digits=[];let c=state.low;for(const x of centre){digits.push((x+c)%10);c=Math.floor((x+c)/10);}if(c!==state.high){valid=false;break;}if(state.overflow)digits.push(Math.max(0,state.delay));centre=digits.map((x,i)=>x+digits[digits.length-1-i]);}
     centresChecked++;if(!valid||JSON.stringify(centre)!=="[11,11,0,11,11]"){centresFailed++;return;}
     paths.push({twelvePath,firstChoice,secondChoice,oldestCentre:[q]});
    }));
   });
   if(paths.length)entries.push({vertex:e.vertex*table13.count+c13,paths});
  }
 }
 return{p:table12.h,q:table13.h,entries,paths:entries.reduce((n,e)=>n+e.paths.length,0),centresChecked,centresFailed};
}
function extraThirteenTable(neutral,table12,table13) {
 const count=16*table12.count*table13.count,table=[];
 for(let e=0;e<count;e++){const v12=Math.floor(e/table13.count),c13=e%table13.count,e11=Math.floor(v12/table12.count),c12=v12%table12.count,row=[];
  for(let y=0;y<19;y++){const choices=[];for(const a of neutral[e11][y])for(const b of table12.table[c12][a.inputs[1]])for(const c of table13.table[c13][b.input])choices.push([(a.extra*table12.count+b.next)*table13.count+c.next,...a.inputs,b.input,c.input]);row.push(choices);}
  table.push(row);
 }
 return{p:table12.h,q:table13.h,count,table,arcs:table.reduce((n,row)=>n+row.reduce((s,z)=>s+z.length,0),0)};
}
