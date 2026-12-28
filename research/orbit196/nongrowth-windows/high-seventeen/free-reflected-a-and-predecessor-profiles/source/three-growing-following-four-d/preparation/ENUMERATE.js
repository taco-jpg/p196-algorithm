function enumerateThreeGrowingFollowing(input){
const rows=[],groups=new Map();
for(const p of input.phases)for(let F=0;F<=18;F++)for(const fbNext of[0,1])for(const abNext of[0,1])for(const ebNext of[0,1]){
 const fLowNext=Math.floor((F+p.fLow)/10),fBack=Math.floor((F+fbNext)/10);
 const A=F+p.F+p.fLow+fBack-10*(fLowNext+p.fBackPrevious);
 if(A<0||A>18)continue;
 const aLowNext=Math.floor((A+p.aLow)/10),aBack=Math.floor((A+abNext)/10);
 if(p.aBack!==null&&aBack!==p.aBack)continue;
 const E=A+p.A+p.aLow+aBack-10*(aLowNext+input.aBackPrevious);
 if(E<0||E>18)continue;
 const eLowNext=Math.floor((E+p.eLow)/10),eBack=Math.floor((E+ebNext)/10);
 const D=E+p.E+p.eLow+eBack-10*(eLowNext+p.eBackPrevious);
 if(!input.D.includes(D))continue;
 const r={phase:p.F,F,A,E,D,fLow:p.fLow,fLowNext,fBack,fbNext,aLow:p.aLow,aLowNext,aBack,abNext,eLow:p.eLow,eLowNext,eBack,ebNext};
 rows.push(r);const key=JSON.stringify([F,A,E,D,fLowNext,fBack,aLowNext,aBack,eLowNext,eBack]);
 if(!groups.has(key))groups.set(key,{tuple:JSON.parse(key),phases:[],free_ports:[]});
 const g=groups.get(key);if(!g.phases.includes(p.F))g.phases.push(p.F);g.free_ports.push([p.F,fbNext,abNext,ebNext]);
}
return{schema:"p196-three-growing-following-four-D-enumeration-v1",status:"COMPUTATIONAL_SOURCE_PREPARATION_NOT_LEAN_VERIFIED",input,iteration_box:{phases:input.phases.length,F:19,following_bits:8,total:input.phases.length*19*8},accepted_rows:rows.length,group_count:groups.size,groups:[...groups.values()],rows,meaning:"Exhaustive scalar constraints only. Each ordinary/reflected carry is computed from its exact column sum and supplied bit; all actual global admissibility/occurrence questions remain separate.",native:null};
}