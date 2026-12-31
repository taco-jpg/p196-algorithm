function evidence(originalProgram) {
 const predecessor = new Function(originalProgram)();
 const current = [10,12,11,9], exact = predecessor(current);
 const ng = exact.filter(x=>x.mode==="NG"), g=exact.filter(x=>x.mode==="G");
 const legalGrowing=[];for(let A=0;A<=18;A++)for(let b=0;b<2;b++){
  if(Math.floor((A+b)/10)!==1)continue;
  legalGrowing.push({A,b,source0:9,low1:0,far1:1,second:A%10});
 }
 const earlier=predecessor([1,4,5,1]);
 return {schema:"p196.1012119.original-cell-evidence.v1",status:"LOCAL_EQUATIONS_ONLY_NOT_ACTUAL_OCCURRENCE",current,complete_immediate_profiles:exact,ng_count:ng.length,g_count:g.length,legal_growing_first_two:legalGrowing,earlier1451_profiles:earlier,
 retained_k:ng.map(x=>(x.head[3]-9)/5),
 same_reflected_ports:ng.map(x=>x.far),
 growing_second_max:Math.max(...legalGrowing.map(x=>x.second)),
 classification:"Both5659/56514 survive until SAME-row pending exclusions. Earlier1451 still has103119; no wider closure."};
}
return evidence;