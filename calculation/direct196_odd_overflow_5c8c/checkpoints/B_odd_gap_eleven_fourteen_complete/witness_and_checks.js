function fourteenPrefixTo(base,extra,index,T,initial,progress,m,vertex,readDelta){
 const B=makeTwelveBitTools(),R=thirteenReverseExtra(extra),R14=Array.from({length:19},()=>Array.from({length:T.count},()=>[]));
 for(let c=0;c<T.count;c++)for(let y=0;y<19;y++)T.table[c][y].forEach((z,choice)=>R14[y][z.next].push({before:c,choice}));
 const frontiers={};frontiers[m%2]=reconstructThirteenFrontier(0,m,progress,(_,d)=>readDelta(d));frontiers[(m-1)%2]=reconstructThirteenFrontier(0,m-1,progress,(_,d)=>readDelta(d));
 if(!B.has(frontiers[m%2],vertex))throw Error("target not reached");const rev=[];let current=vertex;
 for(let d=m;d>4;d--){const ix=Math.floor(current/T.count),c=current%T.count,old=index.ids[ix],id9=Math.floor(old/extra.count),e13=old%extra.count;let selected=null;
 outer:for(const a of base.incoming[id9])for(const r of R[a.input][e13]){const beforeIndex=index.index(a.from*extra.count+r.extra);if(beforeIndex<0)continue;const z=extra.table[r.extra][a.input][r.choice];for(const t of R14[z[4]][c]){const v=beforeIndex*T.count+t.before;if(B.has(frontiers[(d-1)%2],v)){selected={from:v,to:current,baseEdge:a.edge,extraChoice:r.choice,lastChoice:t.choice};break outer;}}}
 if(!selected)throw Error("missing predecessor "+d);rev.push(selected);current=selected.from;applyStoredDelta(B,frontiers[d%2],JSON.parse(readDelta(d)));}
 const seed=initial.selected.find(s=>s.vertex===current);if(!seed)throw Error("missing initial");return{m,vertex,seed,zeroSteps:rev.reverse()};
}
function realizeFourteen(base,extra,index,skeleton,neutral,T12,T13,T14,A11raw,A12raw,A13,A14,N9){
 const growth=[0,0,0,1,1,0,0,0,1,0,0,T12.h,T13.h,T14.h],codes=v=>{const old=index.ids[Math.floor(v/T14.count)],id9=Math.floor(old/extra.count),ex=old%extra.count,c13=ex%T13.count,e12=Math.floor(ex/T13.count),c12=e12%T12.count,e11=Math.floor(e12/T12.count);return base.states[id9].concat([64+Math.floor(e11/4),64+e11%4,T12.offset+c12,T13.offset+c13,T14.offset+v%T14.count]);};
 const states=skeleton.seed.history.map(a=>a.slice()),inputs=skeleton.seed.inputs.map(a=>a.slice()),outputs=[11,11,0,0,0,0];
 for(const z of skeleton.zeroSteps){const old=index.ids[Math.floor(z.from/T14.count)],id9=Math.floor(old/extra.count),ex=old%extra.count,[to,ins]=base.outgoing[id9][z.baseEdge],a=extra.table[ex][ins[8]][z.extraChoice],b=T14.table[z.from%T14.count][a[4]][z.lastChoice],ix=index.index(to*extra.count+a[0]);if(ix*T14.count+b.next!==z.to)throw Error("edge");inputs.push(ins.concat(a.slice(1),[b.input]));states.push(codes(z.to));outputs.push(0);}
 const e14=A14.entries.find(e=>e.vertex===skeleton.vertex),p14=e14.paths[skeleton.terminalIndex||0],e13=A13.entries.find(e=>e.vertex===e14.base13),p13=e13.paths[p14.thirteenPath],A11=new Map(A11raw.map(e=>[e.vertex,e])),A12=new Map(A12raw.entries.map(e=>[e.vertex,e])),cl=closeThirteen(e13,p13,neutral,T12,T13,A11,A12,N9),a=T14.table[e14.vertex%T14.count][cl.firstInputs[12]][p14.firstChoice],b=T14.table[a.next][cl.lastInputs[12]][p14.secondChoice];
 inputs.push(cl.firstInputs.concat(a.input),cl.lastInputs.concat(b.input));states.push(cl.middle.concat(T14.offset+a.next),cl.next.concat(T14.offset+b.next));outputs.push(11,11);
 const cut=inputs.length-1,cutStates=states[cut],decode=(c,h)=>[h,Math.floor(c%4/2),c%2,Math.floor(c%64/4)-1,c>=64],rows=[],centres=[p14.oldestCentre];let centre=p14.oldestCentre.slice();
 for(let j=13;j>=0;j--){const half=inputs.slice(0,cut).map(a=>a[j]);rows.push(half.concat(centre,half.slice().reverse()));const s=decode(cutStates[j],growth[j]),ds=[];let carry=s[1];for(const x of centre){ds.push((x+carry)%10);carry=Math.floor((x+carry)/10);}if(carry!==s[2])throw Error("centre");if(s[0])ds.push(Math.max(0,s[3]));centre=ds.map((x,i)=>x+ds[ds.length-1-i]);centres.push(centre);}
 const half=outputs.slice(0,cut);rows.push(half.concat(centre,half.slice().reverse()));const oldest=rows[0],digits=new Array(oldest.length).fill(0);for(let i=0;i<Math.floor(oldest.length/2);i++){digits[oldest.length-1-i]=Math.min(9,oldest[i]);digits[i]=oldest[i]-digits[oldest.length-1-i];}if(oldest.length%2)digits[Math.floor(oldest.length/2)]=oldest[Math.floor(oldest.length/2)]/2;
 const seed=digits.slice().reverse().join(""),reverse=s=>s.split("").reverse().join(""),numbers=[seed];let n=BigInt(seed);for(let j=0;j<15;j++){n+=BigInt(reverse(n.toString()));numbers.push(n.toString());}
 let checkedColumns=0;for(let j=0;j<rows.length;j++){const ds=Array.from(numbers[j]).reverse().map(Number),qs=ds.map((d,i)=>d+ds[ds.length-1-i]);if(JSON.stringify(qs)!==JSON.stringify(rows[j]))throw Error("ordinary row "+j);checkedColumns+=qs.length;}
 return{p:T12.h,q:T13.h,h:T14.h,m:skeleton.m,growth,cut,states,inputs,outputs,centres,rows,seed,numbers,firstPalindrome:numbers.findIndex(x=>x===reverse(x)),checkedColumns};
}


function verifyFourteenOrdinary(w,tree){
 const rows=[],prefixes=[],decode=(c,h)=>[h,Math.floor(c%4/2),c%2,Math.floor(c%64/4)-1,c>=64],lookup=k=>{let t=tree,path=[];while(t){path.push(t.key);if(k===t.key)return{rank:t.rank,path};t=k<t.key?t.left:t.right;}return{rank:null,path};};let physicalColumns=0;
 for(let j=0;j<15;j++){const n=w.numbers[j],ds=Array.from(n).reverse().map(Number),q=ds.map((x,i)=>x+ds[ds.length-1-i]);if(JSON.stringify(q)!==JSON.stringify(w.rows[j]))throw Error("row");const word=q.slice(0,3),code=word.reduce((a,x)=>19*a+x,1),hit=lookup(code);if(hit.rank!==0)throw Error("FwdW3");prefixes.push({time:j,word,code,...hit});
 if(j<14){const carry=[0],digits=[];for(let i=0;i<q.length;i++){digits.push((q[i]+carry[i])%10);carry.push(Math.floor((q[i]+carry[i])/10));}const g=carry[q.length];if(g)digits.push(g);if(digits.slice().reverse().join("")!==w.numbers[j+1])throw Error("digit map");const target=digits.map((x,i)=>x+digits[digits.length-1-i]);if(JSON.stringify(target)!==JSON.stringify(w.rows[j+1]))throw Error("full map");const cut=w.cut,actual=[g,carry[cut],carry[q.length-cut],g?digits[q.length-cut]:-1,cut>0],saved=decode(w.states[cut][13-j],w.growth[13-j]);if(JSON.stringify(actual)!==JSON.stringify(saved))throw Error("actual cut");rows.push({time:j,width:q.length,nextWidth:target.length,growth:g,cut,actualState:actual,physicalColumns:q.length});physicalColumns+=q.length;}}
 const expected=[11,11].concat(Array(w.m).fill(0),[11,11,11,0,11,11,11],Array(w.m).fill(0),[11,11]);if(JSON.stringify(expected)!==JSON.stringify(w.rows[14]))throw Error("word");if(w.firstPalindrome!==15)throw Error("first palindrome");
 return{p:w.p,q:w.q,h:w.h,m:w.m,seed:w.seed,canonicalRows:15,decimalSteps:15,physicalColumns,cutStates:14,firstPalindrome:15,rows,prefixes,allPrefixesRank0:true};
}

