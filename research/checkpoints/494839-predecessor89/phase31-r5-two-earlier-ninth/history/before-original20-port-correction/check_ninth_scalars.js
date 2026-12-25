function checkNinthScalars() {
  const failures=[];let upper_cases=0;
  for(const B of [4,6])for(const N of [B,B+9])for(let z=0;z<=18;z++)for(let e=0;e<=1;e++)for(let L=0;L<=1;L++){
    const T=(z+Math.floor((N+L)/10))%10+(N+Math.floor((z+e)/10))%10;
    upper_cases++;
    if(T>B+10 || (T===B+10 && !(z===9&&e===1&&Math.floor((z+Math.floor((N+L)/10))/10)===0)))failures.push({B,N,z,e,L,T});
  }
  const branches=[];
  for(const [P,S,H,V,expected] of [[11,3,0,6,["9,1","10,0","11,0","11,1","12,0","12,1"]],[13,7,1,15,["12,0","12,1","14,0"]]]){
    const rows=[];
    for(let X=0;X<=P+3;X++)for(let f=0;f<=1;f++){
      if(Math.floor((X+f)/10)!==1 || (X===P+3&&f!==0))continue;
      const Y=(X+1)%10+(X+f)%10;
      for(let g=0;g<=1;g++){
        const Z=Y%10+(S+Math.floor((Y+g)/10))%10;
        for(let h=0;h<=1;h++){
          if(Math.floor((Z+h)/10)!==H)continue;
          const D=(Z+1)%10+(Z+h)%10;
          for(let k=0;k<=1;k++){
            const U=(D+Math.floor((V+1)/10))%10+(V+Math.floor((D+k)/10))%10;
            if(U<11||U===12)continue;
            if(!expected.includes(X+","+f))failures.push({P,X,f,Y,g,Z,h,D,k,U});
            rows.push({X,f,Y,g,Z,h,D,k,U});
          }
        }
      }
    }
    const observed=[...new Set(rows.map(x=>x.X+","+x.f))].sort();
    if(JSON.stringify(observed)!==JSON.stringify(expected.slice().sort()))failures.push({P,observed,expected});
    branches.push({P,assignments:rows.length,observed_pairs:observed,rows});
  }
  if(failures.length)throw new Error(JSON.stringify(failures));
  return {status:"PASS_SCALAR_FORMULAS_ONLY",upper_cases,branches,counterexamples:0,compiler_executed:false,cap_census_executed:false,physical_existence_claimed:false};
}
if(typeof module!=="undefined")module.exports={checkNinthScalars};
