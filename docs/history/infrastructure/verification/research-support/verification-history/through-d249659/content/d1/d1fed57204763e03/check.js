export function run(I){
 const pin=new Function(I.integrity_source+";return pin;")(),checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ca=(a,c)=>Math.floor((a+c)/10),lo=(a,c)=>(a+c)%10;
 for(const[m,r]of Object.entries(I.suppliers))add("complete supplier identity "+m,eq(pin(r.source),r.pin));
 function ng(head){const rows=[];function step(i,l,f,q,ll,ff){if(i===head.length){rows.push({source:q,low:ll,far:ff});return;}for(let a=0;a<=18;a++)for(let z=0;z<2;z++)if(ca(a,z)===f&&lo(a,l)+lo(a,z)===head[i])step(i+1,ca(a,l),z,[...q,a],[...ll,ca(a,l)],[...ff,z]);}step(0,0,0,[],[],[]);return rows;}
 function grow(head){const rows=[];function step(i,prev,l,f,q,ll,ff){if(i===head.length){for(let k=0;k<2;k++)if(ca(prev,k)===f)rows.push({source:q,low:ll,far:[...ff,k]});return;}for(let a=0;a<=18;a++)for(let z=0;z<2;z++)if(ca(prev,z)===f&&lo(a,l)+lo(prev,z)===head[i])step(i+1,a,ca(a,l),z,[...q,a],[...ll,ca(a,l)],[...ff,z]);}for(let a=1;a<=18;a++)if(1+lo(a,0)===head[0])step(1,a,ca(a,0),1,[a],[ca(a,0)],[]);return rows;}
 const profiles=[],ngRows=[],gx=[];
 for(let h=0;h<2;h++){
  const nx=ng([4,14,14,11,1+4*h]);ngRows.push({h,rows:nx});gx.push({h,rows:grow([4,14,14,11,1+4*h])});
  add("unique same NG prefix h"+h,eq(nx,[{source:[2,7,7,5,10+2*h],low:[0,0,0,0,1],far:[0,0,0,1,1]}]));
  for(const row of grow([2,7,7,5,10+2*h])){const[a,b,c,r,k]=row.far;profiles.push({h,a,b,c,r,k,...row});}
  add("G X impossible h"+h,gx[h].rows.length===0);
 }
 add("exact52 terminal profiles",profiles.length===52);
 add("h0 exact32",profiles.filter(x=>x.h===0).length===32);
 add("h1 exact20",profiles.filter(x=>x.h===1).length===20);
 add("all source formulas",profiles.every(x=>eq(x.source,[11,5+9*x.a,2+9*x.b,3+9*x.c,7+2*x.h+9*x.r])));
 add("all physical low cuts",profiles.every(x=>eq(x.low,[1,x.a,x.b,x.c,x.r])));
 add("all far cuts",profiles.every(x=>eq(x.far,[x.a,x.b,x.c,x.r,x.k])));
 add("nil terminal included",profiles.every(x=>ca(x.source[4],x.k)===x.r));
 add("both inequalities",profiles.every(x=>x.c+x.h<=1+x.r&&x.k+x.h<=1+x.r));
 const expected=[];for(let h=0;h<2;h++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let r=0;r<2;r++)for(let k=0;k<2;k++)if(c+h<=1+r&&k+h<=1+r)expected.push([h,a,b,c,r,k].join(","));
 add("conditions characterize all52 profiles",eq(expected.sort(),profiles.map(x=>[x.h,x.a,x.b,x.c,x.r,x.k].join(",")).sort()));

 const corners={};for(let R=5;R<=9;R++){corners[R]=profiles.filter(x=>{for(let i=0;i<5;i++){const j=R-1-i;if(j>=0&&j<5&&x.source[i]!==x.source[j])return false;if(j===i&&x.source[i]%2!==0)return false;}return true;});}
 for(let R=5;R<=8;R++)add("reflection excludes source width"+R,corners[R].length===0);
 add("source width9 parity forces r1",corners[9].every(x=>x.r===1));
 const physicalR9=corners[9].filter(x=>x.k===x.c);
 add("source width9 same-index far5=low4 leaves16 profiles",physicalR9.length===16&&physicalR9.every(x=>x.r===1));
 const nine=I.suppliers["P196.Actual196TwoFourteenPZeroAOneNineNineEleven"].source;
 add("accepted growing supplier own clock2 and width4 guards",/private theorem actual_two_seven_seven_growing_predecessor[\s\S]*?\(ht : 2 ≤ t\) \(hL : 4 ≤ L\)/.test(nine));
 const prev=I.suppliers["P196.Direct196Overflow.ZeroGapASecondActual"].source;
 add("existing previous_columns returns canonical t-1",prev.includes("theorem previous_columns")&&prev.includes("∃ e K, Canonical (orbit 196 (t - 1)) e K"));
 add("native/replay/object zero",I.native_actions===0&&I.accepted_provider_replays===0&&I.object_reads===0);
 return {schema:"p196.010011.bounded-scalar-api-result.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,ngRows,growingX:gx,profiles,corners:{R5:corners[5],R6:corners[6],R7:corners[7],R8:corners[8],R9_after_reflection_parity:corners[9],R9_after_same_index_carry:physicalR9},qualification:"Necessary local raw equations plus admissible reflection/parity only. No candidate-source peer, actual occurrence, global graph or proof execution.",native_actions:0};
}
