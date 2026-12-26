function findOriginal18NonzeroMod3Center(frontier,advance,close,center=12,maxVisits=100000){
 const initial=[10,4,7,4,9,18,9], initialSum=initial.reduce((a,b)=>a+b,0), dead=new Set();let visits=0,terminalChecks=0;
 function dfs(index,key,residue,path){
  if(index===center){terminalChecks++;if(residue===0)return null;const z=close(key);return z?{path,center:z,center_key:key,residue}:null;}
  const cache=index+":"+key+":"+residue;if(dead.has(cache))return null;
  if(++visits>maxVisits)throw Error("explicit search visit limit");
  const r=advance([[key,2]],{maxStates:200000,maxEdges:5000000});
  for(const p of r.parents){const got=dfs(index+1,p.to,(residue+p.values[0])%3,[...path,{index,from:key,to:p.to,values:p.values,x13:p.x13}]);if(got)return got;}
  dead.add(cache);return null;
 }
 for(const s of frontier){if(!(s.origins&2))continue;const got=dfs(8,s.key,(initialSum+s.prevV)%3,[]);if(got)return{schema:"p196-original18-nonzero-mod3-even-center-search-v1",status:"LOCAL_CLOSURE_CANDIDATE_NOT_GLOBAL_OR_LEAN",V:2*center,W:2*center+1,L:2*center+2,initial,start:s,visits,terminalChecks,...got};}
 return{schema:"p196-original18-nonzero-mod3-even-center-search-v1",status:"NO_LOCAL_CANDIDATE_IN_COMPLETE_FINITE_SEARCH",center,visits,terminalChecks,lean_executed:false,global_claim:false};
}