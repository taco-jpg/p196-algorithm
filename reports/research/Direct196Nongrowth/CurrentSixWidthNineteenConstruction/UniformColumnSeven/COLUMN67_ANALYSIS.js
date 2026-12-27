function prefixCarries(source,target,clock){
 const low=[0];for(const x of source)low.push(Math.floor((x+low.at(-1))/10));
 const back=[clock];
 if(clock===0){for(let i=0;i<source.length;i++){const z=target[i]+10*(low[i+1]+back[i])-2*source[i]-low[i];if(z!==0&&z!==1)throw Error("NG inconsistent at "+i);back.push(z);}}
 else{if(target[0]!==1+source[0]%10)throw Error("G outer");for(let i=1;i<source.length;i++){const z=target[i]+10*(low[i+1]+back[i-1])-source[i]-low[i]-source[i-1];if(z!==0&&z!==1)throw Error("G inconsistent at "+i);back.push(z);}}
 return{source,target,clock,low,back};
}
function analyzeGroupThreeColumnSix(){
 const ng=[];
 for(let W6=0;W6<=18;W6++)for(let bW7=0;bW7<=1;bW7++){
   if(Math.floor((W6+bW7)/10)!==0)continue;
   const lW7=Math.floor((W6+1)/10),V6=(W6+1)%10+(W6+bW7)%10;
   for(let bV7=0;bV7<=1;bV7++){
     if(V6>18||Math.floor((V6+bV7)/10)!==0)continue;
     const lV7=Math.floor(V6/10),S6=V6%10+(V6+bV7)%10;
     for(let bS7=0;bS7<=1;bS7++){
       if(S6>18||Math.floor((S6+bS7)/10)!==1)continue;
       const lS7=Math.floor((S6+1)/10),M6=(S6+1)%10+(S6+bS7)%10;
       for(let X6=0;X6<=18;X6++)for(let bX7=0;bX7<=1;bX7++){
         if(Math.floor((X6+bX7)/10)!==1||X6%10!==W6)continue;
         ng.push({X6,W6,V6,S6,M6,low6:{X:0,W:1,V:0,S:1},back6:{X:1,W:0,V:0,S:1},low7:{X:Math.floor(X6/10),W:lW7,V:lV7,S:lS7},back7:{X:bX7,W:bW7,V:bV7,S:bS7}});
       }
     }
   }
 }
 return {schema:"p196-residual-ng-group3-column6-data-v1",rows:ng,values:Object.fromEntries(["X6","W6","V6","S6","M6"].map(k=>[k,[...new Set(ng.map(r=>r[k]))].sort((a,b)=>a-b)])),counterexampleToPreliminaryW6Set:ng.filter(r=>![2,3,4,9].includes(r.W6)),qualification:"Exact local column6 equations only; no full-word completion or actual196 realizability claim."};
}
function analyzeGroupThreeColumnSeven(six){
 const rows=[];
 for(const a of six.rows)for(let X7=0;X7<=18;X7++)for(let bX8=0;bX8<=1;bX8++){
  if(Math.floor((X7+bX8)/10)!==a.back7.X)continue;
  const W7=(X7+a.low7.X)%10+(a.X6+a.back7.X)%10;
  for(let bW8=0;bW8<=1;bW8++){
   if(Math.floor((W7+bW8)/10)!==a.back7.W)continue;
   const V7=(W7+a.low7.W)%10+(W7+bW8)%10;
   for(let bV8=0;bV8<=1;bV8++){
    if(Math.floor((V7+bV8)/10)!==a.back7.V)continue;
    const S7=(V7+a.low7.V)%10+(V7+bV8)%10;
    for(let bS8=0;bS8<=1;bS8++){
     if(Math.floor((S7+bS8)/10)!==a.back7.S)continue;
     const M7=(S7+a.low7.S)%10+(S7+bS8)%10;
     rows.push({six:a,X7,W7,V7,S7,M7,low8:{X:Math.floor((X7+a.low7.X)/10),W:Math.floor((W7+a.low7.W)/10),V:Math.floor((V7+a.low7.V)/10),S:Math.floor((S7+a.low7.S)/10)},back8:{X:bX8,W:bW8,V:bV8,S:bS8}});
    }
   }
  }
 }
 return {schema:"p196-residual-ng-group3-column7-data-v1",rows,qualification:"Exhaustive only for the prescribed next local coefficient/carry constraints; no inverse graph expansion or full-word realization."};
}
return function analyzeResidualGroup3(){const base={"m":[10,11,8,5,15,15],"s":[5,5,14,2,7,17],"v":[2,12,16,10,13,8],"w":[1,6,8,5,6,14],"xs":[[10,5,3,11,4,9],[10,5,12,2,4,9],[10,5,12,11,4,9]]};const initial={edges:[prefixCarries(base.s,base.m,0),prefixCarries(base.v,base.s,0),prefixCarries(base.w,base.v,0)],grow:base.xs.map(x=>prefixCarries(x,base.w,1))};const six=analyzeGroupThreeColumnSix(),seven=analyzeGroupThreeColumnSeven(six);return {schema:'p196-residual-ng-group3-column67-v1',base,initial,column6:six,column7:seven,claims:{M6_ne9:seven.rows.every(x=>x.six.M6!==9),M6_zero_preserved:seven.rows.filter(x=>x.six.M6===0).length,zero_forces_next_zero:seven.rows.filter(x=>x.six.M6===0).every(x=>x.W7===9&&x.V7===9&&x.S7===9&&x.M7===0&&x.X7===7+9*x.six.back7.X),X6_14_forced:seven.rows.filter(x=>x.six.X6===14).every(x=>x.six.M6===18&&x.X7===9&&x.six.back7.X===0&&x.back8.X===0&&x.W7===4)},qualification:'Bounded next-column arithmetic DATA. No full word, canonical196, arbitrary graph closure, native execution or branch elimination is asserted.'};};
