function closeThirteen(entry,path,neutral,T12,T13,A11,A12,N9){
 const v12=Math.floor(entry.vertex/T13.count),c13=entry.vertex%T13.count,v11=Math.floor(v12/T12.count),c12=v12%T12.count;
 const e12=A12.get(v12),p12=e12.paths[path.twelvePath],p11=A11.get(v11).paths[p12.elevenTerminal],p=N9.paths[p11.terminalPath];
 const a11=neutral[v11%16][p.firstInputs[8]][p11.firstChoice],b11=neutral[a11.extra][p.secondInputs[8]][p11.secondChoice];
 const a12=T12.table[c12][a11.inputs[1]][p12.firstChoice],b12=T12.table[a12.next][b11.inputs[1]][p12.secondChoice];
 const a13=T13.table[c13][a12.input][path.firstChoice],b13=T13.table[a13.next][b12.input][path.secondChoice];
 return{firstInputs:p.firstInputs.concat(a11.inputs,[a12.input,a13.input]),lastInputs:p.secondInputs.concat(b11.inputs,[b12.input,b13.input]),middle:p.middle.concat([64+Math.floor(a11.extra/4),64+a11.extra%4,T12.offset+a12.next,T13.offset+a13.next]),next:p.next.concat([64+Math.floor(b11.extra/4),64+b11.extra%4,T12.offset+b12.next,T13.offset+b13.next])};
}
function terminalsFourteen(index,neutral,T12,T13,T14,A11raw,A12raw,A13,N9){
 const A11=new Map(A11raw.map(e=>[e.vertex,e])),A12=new Map(A12raw.entries.map(e=>[e.vertex,e])),entries=[];let centresChecked=0,centresFailed=0,unreachable13=0;
 const decode=c=>({low:Math.floor(c%4/2),high:c%2,delay:Math.floor((c%64)/4)-1});
 const growth=[0,0,0,1,1,0,0,0,1,0,0,T12.h,T13.h,T14.h];
 for(const e of A13.entries){const ix=index.index(e.vertex);if(ix<0){unreachable13++;continue;}for(let c=0;c<T14.count;c++){const paths=[];e.paths.forEach((p13,thirteenPath)=>{const cl=closeThirteen(e,p13,neutral,T12,T13,A11,A12,N9);
 T14.table[c][cl.firstInputs[12]].forEach((a,firstChoice)=>T14.table[a.next][cl.lastInputs[12]].forEach((b,secondChoice)=>{
 const r=decode(T14.offset+c),s=decode(T14.offset+a.next),t=decode(T14.offset+b.next),q=b.input;
 if(T14.h===0){if(q%2!==0||Math.floor((q+s.low)/10)!==s.high||t.high!==s.low)return;}else{if(s.low!==s.high||q!==a.input||t.high!==r.low||t.low!==r.high)return;}
 const middle=cl.middle.concat(T14.offset+a.next),lastInputs=cl.lastInputs.concat(q);let centre=T14.h?[]:[q],valid=true;
 for(let j=13;j>=0;j--){if(centre.length&&centre[0]!==lastInputs[j]){valid=false;break;}const state=decode(middle[j]),digits=[];let carry=state.low;for(const x of centre){digits.push((x+carry)%10);carry=Math.floor((x+carry)/10);}if(carry!==state.high){valid=false;break;}if(growth[j])digits.push(Math.max(0,state.delay));centre=digits.map((x,i)=>x+digits[digits.length-1-i]);}
 centresChecked++;if(!valid||JSON.stringify(centre)!=="[11,11,0,11,11]"){centresFailed++;return;}paths.push({thirteenPath,firstChoice,secondChoice,oldestCentre:T14.h?[]:[q]});
 }));});if(paths.length)entries.push({vertex:ix*T14.count+c,base13:e.vertex,paths});}}
 return{p:T12.h,q:T13.h,h:T14.h,entries,paths:entries.reduce((n,e)=>n+e.paths.length,0),centresChecked,centresFailed,unreachable13};
}

