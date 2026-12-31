function run(){
 let inputCases=0, satisfying=0; const failed=[], projections=new Set();
 for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c++)for(let j3=0;j3<=1;j3++)for(let h3=0;h3<=1;h3++){
  inputCases++;
  const j2=Math.floor((c+j3)/10),j1=Math.floor((b+j2)/10),j0=Math.floor((a+j1)/10);
  const x=a%10+j0,y=(b+Math.floor(a/10))%10+(a+j1)%10,z=(c+Math.floor((b+Math.floor(a/10))/10))%10+(b+j2)%10;
  const h2=Math.floor((z+h3)/10),h1=Math.floor((y+h2)/10);
  const u=x%10+(x+h1)%10,v=(y+Math.floor(x/10))%10+(y+h2)%10;
  if(Math.max(j0,j1,j2,j3,h1,h2,h3)>1||Math.max(x,y,z)>18||Math.floor((x+h1)/10)!==0||!(u===7||u===16)||!(v===2||v===11))continue;
  satisfying++;projections.add([a,b,x,y,z,u,v,h1,h2].join(","));
  if(!(x===3&&y===11&&u===7&&v===2&&h1===1&&h2===0&&z>=7&&z<=9&&(a===3||a===12)&&(b===8||b===17)))failed.push({a,b,c,j0,j1,j2,j3,x,y,z,h1,h2,h3,u,v});
 }
 let nextCases=0;const nextFailed=[];
 for(let z=7;z<=9;z++)for(let h=0;h<=1;h++)for(let k=0;k<=1;k++)for(let l=0;l<=1;l++){if(Math.floor((z+h)/10)!==0)continue;const w=(z+1)%10+(z+h)%10;if(k!==Math.floor((w+l)/10))continue;nextCases++;const r=w%10+(2+k)%10;if(r<8)nextFailed.push({z,h,k,l,w,r});}
 return {schema:"P196_TWO_GROWTH_ARITHMETIC_BOUNDED_CHECK_V1",inputCases,satisfying,projections:[...projections].sort(),failed,nextCases,nextFailed,qualification:"New bounded Nat-equation sanity check only. Every displayed arithmetic lemma premise is retained; no inverse/orbit computation or Lean execution."};
}
